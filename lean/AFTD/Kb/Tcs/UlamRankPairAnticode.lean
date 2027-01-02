import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankPairBias
import AFTD.Kb.Tcs.UlamDistinctSuborders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRankPairSurvival
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_rank_pair_anticode

Topic: combinatorics   Node: 1fa04d866f50

Provenance: original. Related work: OP-4544, IN-4094. Related work arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6 and the weighted test ulam_three_weight_obstruction. The diameter results in the papers do not address the dependence retained by couplings supported on pairs with no common triple. See state/campaigns/ulam_three_anticode/rank-pairs.md.

Let c assign zero-based ranks monotonically to m ordered intervals. Suppose exactly B ordered pairs of labels lie in a common interval in each permutation, counting repeated labels. Use natural numbers k,J,G,r satisfying m>0, 4m ≤ k, 4mJ ≤ k², 2k+2r ≤ n, G+2B ≤ (n−2r)²+J, and real ρ≥0 with n²ρ ≤ G. For any probability law K on ordered pairs of permutations supported on pairs sharing no ordered triple, one can select r ordered pairs of labels with 2r distinct endpoints. Let D be all words placing the two labels of every selected pair in different intervals. Then |D| ≤ (n²−B)^r (n−2r)!. For each fixed set Q of three labels, some list l gives a triple-sharing family F consisting of exactly the members of D whose reading on Q is l, with 6 times the difference between K(F × D) and |F||D|/(n!)² at least ρ^r−|D|²/(n!)².
-/

open Finset UBound UPoint URankPair
open scoped Classical
set_option maxHeartbeats 700000

theorem ulam_rank_pair_anticode {n m k J B G r : ℕ} {ρ : ℝ}
    (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card = B)
    (large : 2*k+2*r ≤ n) (slack : G+2*B ≤ (n-2*r)^2 + J)
    (rp : 0 ≤ ρ) (hr : (n:ℝ)^2 * ρ ≤ G)
    (K : Word n × Word n → ℝ) (nn : ∀ w, 0 ≤ K w) (unit : ∑ w, K w = 1)
    (supp : ∀ w, K w ≠ 0 → ulam_lcs n w.1 w.2 < 3) :
    ∃ T : Finset (Fin n × Fin n), T.card = r ∧ (ends T).card = 2*r ∧
      let D := univ.filter (separated c T)
      D.card ≤ (n^2-B)^r * (n - 2*r).factorial ∧
      ∀ Q : Pool n, Q.card = 3 →
        ∃ l : List (Fin n), let F := D.filter (fun p => UPoint.read p Q = l);
          Anti F (n-3) ∧
          ρ^r - (D.card:ℝ)^2 / (n.factorial:ℝ)^2 ≤
            6 * ((∑ x ∈ F, ∑ y ∈ D, K (x,y)) -
              F.card * (D.card:ℝ) / (n.factorial:ℝ)^2) := by
  classical
  obtain ⟨T,tc,ec,b,h⟩ := ulam_rank_pair_bias c mono mp size cut bound large slack rp hr K nn supp
  let D : Fam n := univ.filter (separated c T)
  refine ⟨T,tc,ec,b,?_⟩
  intro Q sizeQ
  rw [unit,mul_one,← sum_filter] at h
  have eq : (univ.filter fun w : Word n × Word n => separated c T w.1 ∧ separated c T w.2)
      = D ×ˢ D := by
    ext w
    simp [D]
  rw [eq,sum_product] at h
  let key (p : Word n) := UPoint.read p Q
  let H := univ.image key
  have hc : H.card = 6 := by
    change (univ.image fun p : Word n => UPoint.read p Q).card = _
    rw [ulam_distinct_suborders,sizeQ]
    decide
  let W (x : Word n) := (∑ y ∈ D, K (x,y)) - (D.card:ℝ) / (n.factorial:ℝ)^2
  have sub : Set.MapsTo key ↑D ↑H := fun p _ => mem_image_of_mem key (mem_univ _)
  have avg : (∑ _l ∈ H, (ρ^r - (D.card:ℝ)^2 / (n.factorial:ℝ)^2) / 6) ≤
      ∑ l ∈ H, ∑ x ∈ D.filter (fun p => key p = l), W x := by
    rw [sum_fiberwise_of_maps_to sub W,sum_const,hc,nsmul_eq_mul]
    unfold W
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc (D.card:ℝ),← sq]
    norm_num
    linarith only [h]
  obtain ⟨l,_,w⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < H.card)) avg
  refine ⟨l,?_,?_⟩
  · intro x hx y hy
    have same := same_read ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have good : Q.card ≤ ulam_lcs n x y :=
      Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,same⟩)
    omega
  unfold W at w
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc] at w
  rw [mul_comm (6:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp w
