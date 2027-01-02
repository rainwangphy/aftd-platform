import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankPairSurvival
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_pair_bias

Topic: combinatorics   Node: 9007a00d05c9

Provenance: helper lemma. OP-4544, IN-4094. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 concern diameter and extremal families. This is a correlation obstruction for a proposed approach at common length three. The earlier ulam_rank_grid bounds a different event for random marked sets and ulam_three_weight_obstruction treats nonnegative quadratic forms. See state/campaigns/ulam_three_anticode/rank-pairs.md.

Assign zero-based ranks monotonically to m ordered intervals by c. Suppose each permutation has exactly B ordered pairs of labels in a common interval, counting repeated labels. Take natural numbers k,J,G,r with m>0, 4m ≤ k, 4mJ ≤ k², 2k+2r ≤ n, G+2B ≤ (n−2r)²+J, and a real ρ≥0 with n²ρ ≤ G. Give any nonnegative weights on ordered pairs of permutations of n labels supported on pairs sharing no ordered triple. There are r ordered pairs of labels with all 2r labels distinct such that at most (n²−B)^r (n−2r)! permutations place the two labels of every selected pair in different intervals, yet pairs of permutations both doing so have weight at least ρ^r times the total weight.
-/

open Finset UBound
open scoped Classical
set_option maxHeartbeats 720000

namespace URankPair

variable {n m r B : ℕ}

def separated (c : ℕ → Fin m) (T : Finset (Fin n × Fin n)) (p : Word n) : Prop :=
  ∀ z ∈ T, ¬together c p z

lemma fibre (P : Fam n) (A : Pool n)
    (agree : ∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ A, x.symm i = y.symm i) :
    P.card ≤ (n - A.card).factorial := by
  rcases P.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let S := univ \ A
  let f (y : ↥P) : {σ : Word n // ∀ i ∉ S, σ i = i} :=
    ⟨x * y.val.symm,by
      intro i hi
      change x (y.val.symm i) = i
      rw [← agree x hx y.val y.property i (by simpa [S] using hi),x.apply_symm_apply]⟩
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin n => i ∈ S)
  have inj : Function.Injective (fun y => e.symm (f y)) := by
    intro a b h
    have he := congrArg Subtype.val (e.symm.injective h)
    change x * a.val.symm = x * b.val.symm at he
    apply Subtype.ext
    simpa using congrArg Equiv.symm (mul_left_cancel he)
  have q := Fintype.card_le_of_injective _ inj
  have eq : S.card = n - A.card := by
    simp [S,card_sdiff_of_subset]
  rw [Fintype.card_coe,Fintype.card_perm,Fintype.card_coe,eq] at q
  exact q

lemma tally (c : ℕ → Fin m) (T : Finset (Fin n × Fin n))
    (tc : T.card = r) (ec : (ends T).card = 2*r)
    (slots : (univ.filter (together c (1 : Word n))).card = B) :
    (univ.filter (separated c T)).card ≤ (n^2-B)^r * (n - 2*r).factorial := by
  let F : Fam n := univ.filter (separated c T)
  let D : Finset (Fin n × Fin n) := univ \ univ.filter (together c (1 : Word n))
  have dc : D.card = n^2-B := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),slots]
    simp [sq]
  let code (p : ↥F) : ↥T → ↥D := fun z => ⟨(p.val.symm z.val.1,p.val.symm z.val.2),by
    have h := (mem_filter.mp p.property).2 z.val z.property
    exact mem_sdiff.mpr ⟨mem_univ _,fun eq => h (mem_filter.mp eq).2⟩⟩
  have bound (a : ↥T → ↥D) :
      (univ.filter fun p : ↥F => code p = a).card ≤ (n - 2*r).factorial := by
    let U := univ.filter fun p : ↥F => code p = a
    let P := U.image Subtype.val
    have pc : P.card = U.card := card_image_of_injective U Subtype.val_injective
    rw [← ec]
    change U.card ≤ _
    rw [← pc]
    apply fibre
    intro x hx y hy i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have equal := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    have fix (z) (hz : z ∈ T) :
        (u.val.symm z.1,u.val.symm z.2) = (v.val.symm z.1,v.val.symm z.2) :=
      congrArg Subtype.val (congrFun equal ⟨z,hz⟩)
    rcases mem_union.mp hi with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact congrArg Prod.fst (fix z hz)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact congrArg Prod.snd (fix z hz)
  have total := sum_le_sum (s := univ) (fun a _ => bound a)
  rw [sum_card_fiberwise_eq_card_filter univ univ code,filter_true_of_mem (fun _ _ => mem_univ _),
    card_univ,Fintype.card_coe,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_coe,dc,tc] at total
  exact total

end URankPair
open URankPair

theorem ulam_rank_pair_bias {n m k J B G r : ℕ} {ρ : ℝ}
    (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card = B)
    (large : 2*k+2*r ≤ n) (slack : G+2*B ≤ (n-2*r)^2 + J)
    (rp : 0 ≤ ρ) (hr : (n:ℝ)^2 * ρ ≤ G)
    (K : Word n × Word n → ℝ) (nn : ∀ w, 0 ≤ K w)
    (supp : ∀ w, K w ≠ 0 → ulam_lcs n w.1 w.2 < 3) :
    ∃ T : Finset (Fin n × Fin n), T.card = r ∧ (ends T).card = 2*r ∧
      (univ.filter (separated c T)).card ≤ (n^2-B)^r * (n - 2*r).factorial ∧
      ρ^r * (∑ w, K w) ≤
        ∑ w, if separated c T w.1 ∧ separated c T w.2 then K w else 0 := by
  obtain ⟨T,tc,ec,h⟩ := ulam_rank_pair_survival c mono mp size cut (fun p => (bound p).le)
    large slack rp hr K nn supp
  refine ⟨T,tc,ec,tally c T tc ec (bound 1),h.trans (le_of_eq (sum_congr rfl fun w _ => ?_))⟩
  have e : (∀ z ∈ T, pass c z w) ↔ separated c T w.1 ∧ separated c T w.2 :=
    ⟨fun a => ⟨fun z hz => (a z hz).1,fun z hz => (a z hz).2⟩,
      fun a z hz => ⟨a.1 z hz,a.2 z hz⟩⟩
  simp only [e]
