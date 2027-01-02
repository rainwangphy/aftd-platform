import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamThreeWeightObstruction
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_rank_pair_survival

Topic: combinatorics   Node: 5264f39094a2

Provenance: helper lemma. OP-4544, IN-4094. Auxiliary result for ulam_three_anticode on the question in arXiv:2403.02276, Conjecture 1, and arXiv:2612.40620, Section 6. The source papers do not assert this auxiliary claim. See state/campaigns/ulam_three_anticode/rank-pairs.md.

Let c assign ranks, counted from zero, monotonically to m ordered intervals with at most B ordered pairs of labels in a common interval in each permutation, counting repetitions. Suppose m>0, 4m ≤ k, 4mJ ≤ k², 2k+2r ≤ n, G+2B ≤ (n−2r)²+J, and ρ≥0 with n²ρ ≤ G. Here k,J,B,G,r are natural numbers and ρ is real. For any nonnegative real weights on ordered pairs of permutations of n labels supported on pairs sharing no ordered triple, there is a set of r ordered pairs of labels with all 2r endpoints distinct such that at least ρ^r times the total weight is on pairs of permutations each placing the two labels of every chosen pair in different intervals.
-/

open Finset UBound
open scoped Classical
set_option maxHeartbeats 750000

namespace URankPair
variable {n m k J B G : ℕ}

def block (c : ℕ → Fin m) (p : Word n) (i : Fin n) := c (pos p i)

def together (c : ℕ → Fin m) (p : Word n) (z : Fin n × Fin n) :=
  block c p z.1 = block c p z.2

def pass (c : ℕ → Fin m) (z : Fin n × Fin n) (w : Word n × Word n) :=
  ¬together c w.1 z ∧ ¬together c w.2 z

lemma cover (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (I : Pool n) (large : 2*k ≤ I.card)
    (p q : Word n) (bad : ulam_lcs n p q < 3) :
    J ≤ ((I ×ˢ I).filter fun z => together c p z ∧ together c q z).card := by
  obtain ⟨S,red,blue⟩ := UHarm.coloring p q bad
  obtain ⟨L,li,kl,desc⟩ : ∃ L ⊆ I, k ≤ L.card ∧
      ∀ i ∈ L, ∀ j ∈ L, pos p i < pos p j → pos q j < pos q i := by
    by_cases h : k ≤ (I ∩ S).card
    · exact ⟨I ∩ S,inter_subset_left,h,
        fun i hi j hj => red i (mem_inter.mp hi).2 j (mem_inter.mp hj).2⟩
    have hcard := card_sdiff_add_card_inter I S
    refine ⟨I \ S,sdiff_subset,by omega,fun i hi j hj => blue i ?_ j ?_⟩
    · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
  let a := block c p
  let b := fun i => (block c q i).rev
  have step (i) (hi : i ∈ L) (j) (hj : j ∈ L) (e : pos p i < pos p j) :
      a i ≤ a j ∧ b i ≤ b j :=
    ⟨mono e.le,Fin.rev_le_rev.mpr (mono (desc i hi j hj e).le)⟩
  have link (i) (hi : i ∈ L) (j) (hj : j ∈ L) :
      (a i ≤ a j ∧ b i ≤ b j) ∨ (a j ≤ a i ∧ b j ≤ b i) := by
    rcases lt_trichotomy (pos p i) (pos p j) with h|h|h
    · exact Or.inl (step i hi j hj h)
    · have : i = j := pos_inj p h
      subst j
      exact Or.inl ⟨le_rfl,le_rfl⟩
    exact Or.inr (step j hj i hi h)
  have h := UGrid.path mp (by omega : 0 < k) L a b link size kl
  apply le_trans (Nat.le_of_mul_le_mul_left (cut.trans h) (by omega))
  apply card_le_card
  intro z hz
  obtain ⟨mem,_,e,f⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨li (mem_product.mp mem).1,li (mem_product.mp mem).2⟩,
    e,Fin.rev_injective f⟩

lemma count (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card ≤ B)
    (I : Pool n) (large : 2*k ≤ I.card) (slack : G+2*B ≤ I.card^2 + J)
    (w : Word n × Word n) (bad : ulam_lcs n w.1 w.2 < 3) :
    G ≤ ((I ×ˢ I).filter fun z => pass c z w).card := by
  let E := I ×ˢ I
  let A := E.filter (together c w.1)
  let D := E.filter (together c w.2)
  have sub (p : Word n) : (E.filter (together c p)).card ≤ B :=
    (card_le_card (filter_subset_filter _ (subset_univ E))).trans (bound p)
  have both : J ≤ (A ∩ D).card := by
    have eq : A ∩ D = E.filter fun z => together c w.1 z ∧ together c w.2 z := by
      ext z
      simp only [A,D,mem_filter,mem_inter]
      tauto
    rw [eq]
    exact cover c mono mp size cut I large _ _ bad
  have sums := card_union_add_card_inter A D
  have rest := card_sdiff_add_card_eq_card (show A ∪ D ⊆ E from
    union_subset (filter_subset _ _) (filter_subset _ _))
  have ok : (I ×ˢ I).filter (fun z => pass c z w) = E \ (A ∪ D) := by
    ext z
    rw [mem_filter]
    simp only [A,D,mem_sdiff,mem_union,mem_filter,pass]
    tauto
  rw [ok]
  have hE : E.card = I.card^2 := by simp [E,sq]
  have ha : A.card ≤ B := sub w.1
  have hd : D.card ≤ B := sub w.2
  omega

end URankPair

namespace URankPair
variable {n m k J B G : ℕ} {ρ : ℝ}

lemma pick (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card ≤ B)
    (I : Pool n) (large : 2*k ≤ I.card) (slack : G+2*B ≤ I.card^2 + J)
    (rp : 0 ≤ ρ) (hr : (n:ℝ)^2 * ρ ≤ G)
    (K : Word n × Word n → ℝ) (nn : ∀ w, 0 ≤ K w)
    (supp : ∀ w, K w ≠ 0 → ulam_lcs n w.1 w.2 < 3) :
    ∃ z ∈ I ×ˢ I, z.1 ≠ z.2 ∧ ρ * (∑ w, K w) ≤ ∑ w, if pass c z w then K w else 0 := by
  let E := (I ×ˢ I).filter fun z => z.1 ≠ z.2
  have en : E.Nonempty := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < I.card)
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ne⟩⟩
  have enough (w : Word n × Word n) (h : K w ≠ 0) : G ≤ (E.filter fun z => pass c z w).card := by
    apply le_trans (count c mono mp size cut bound I large slack w (supp w h))
    apply card_le_card
    intro z hz
    obtain ⟨mem,hp⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,fun eq => hp.1 ?_⟩,hp⟩
    exact congrArg (block c w.1) eq
  have ec : (E.card : ℝ) * ρ ≤ G := by
    have e : E.card ≤ n^2 := by simpa [sq] using card_le_univ E
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast e : (E.card:ℝ) ≤ (n:ℝ)^2) rp).trans hr
  have avg : (∑ _z ∈ E, ρ * (∑ w, K w)) ≤
      ∑ z ∈ E, ∑ w, if pass c z w then K w else 0 := by
    rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_sum,sum_comm (s:=E)]
    refine sum_le_sum fun w _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    by_cases h : K w = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (ec.trans (by exact_mod_cast enough w h)) (nn w)
  obtain ⟨z,hz,le⟩ := exists_le_of_sum_le en avg
  exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,le⟩

def ends (T : Finset (Fin n × Fin n)) : Pool n := T.image Prod.fst ∪ T.image Prod.snd

lemma build (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card ≤ B)
    (rp : 0 ≤ ρ) (hr : (n:ℝ)^2 * ρ ≤ G)
    (r : ℕ) (I : Pool n) (large : 2*k+2*r ≤ I.card)
    (slack : G+2*B ≤ (I.card - 2*r)^2 + J)
    (K : Word n × Word n → ℝ) (nn : ∀ w, 0 ≤ K w)
    (supp : ∀ w, K w ≠ 0 → ulam_lcs n w.1 w.2 < 3) :
    ∃ T : Finset (Fin n × Fin n), ends T ⊆ I ∧ T.card = r ∧ (ends T).card = 2*r ∧
      ρ^r * (∑ w, K w) ≤ ∑ w, if ∀ z ∈ T, pass c z w then K w else 0 := by
  induction r generalizing I K with
  | zero => exact ⟨∅,by simp [ends],rfl,by simp [ends],by simp⟩
  | succ r ih =>
    have s : G+2*B ≤ I.card^2+J := slack.trans
      (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le _ _) 2) _)
    obtain ⟨z,mem,ne,le⟩ := pick c mono mp size cut bound I (by omega) s rp hr K nn supp
    obtain ⟨u,v⟩ := mem_product.mp mem
    let P := (I.erase z.1).erase z.2
    have pc : P.card = I.card - 2 := by
      unfold P
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,v⟩),card_erase_of_mem u]
      omega
    let W := fun w => if pass c z w then K w else 0
    have wn (w) : 0 ≤ W w := by unfold W; split <;> simp [nn]
    have ws (w) (h : W w ≠ 0) : ulam_lcs n w.1 w.2 < 3 := supp w fun e => h (by simp [W,e])
    have psl : G+2*B ≤ (P.card - 2*r)^2+J := by
      rwa [show P.card - 2*r = I.card - 2*(r+1) by omega]
    obtain ⟨T,sub,tc,ec,recur⟩ := ih P (by omega) psl W wn ws
    have x : z.1 ∉ ends T := fun h => (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl
    have y : z.2 ∉ ends T := fun h => (mem_erase.mp (sub h)).1 rfl
    have newz : z ∉ T := fun h => x (mem_union_left _ (mem_image_of_mem Prod.fst h))
    have eq : ends (insert z T) = insert z.1 (insert z.2 (ends T)) := by
      ext i
      simp only [ends,image_insert,mem_union,mem_insert]
      tauto
    refine ⟨insert z T,?_,by rw [card_insert_of_notMem newz,tc],?_,?_⟩
    · rw [eq]
      exact insert_subset u (insert_subset v
        (sub.trans ((erase_subset _ _).trans (erase_subset _ _))))
    · rw [eq,card_insert_of_notMem (by simp [ne,x]),card_insert_of_notMem y,ec]
      omega
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left le (pow_nonneg rp r)).trans (recur.trans ?_)
    exact le_of_eq (sum_congr rfl fun w _ => by
      by_cases h : pass c z w <;> simp [W,h])

end URankPair

open URankPair

theorem ulam_rank_pair_survival {n m k J B G r : ℕ} {ρ : ℝ}
    (c : ℕ → Fin m) (mono : Monotone c)
    (mp : 0 < m) (size : 4*m ≤ k) (cut : 4*m*J ≤ k^2)
    (bound : ∀ p : Word n, (univ.filter (together c p)).card ≤ B)
    (large : 2*k+2*r ≤ n) (slack : G+2*B ≤ (n-2*r)^2 + J)
    (rp : 0 ≤ ρ) (hr : (n:ℝ)^2 * ρ ≤ G)
    (K : Word n × Word n → ℝ) (nn : ∀ w, 0 ≤ K w)
    (supp : ∀ w, K w ≠ 0 → ulam_lcs n w.1 w.2 < 3) :
    ∃ T : Finset (Fin n × Fin n), T.card = r ∧ (ends T).card = 2*r ∧
      ρ^r * (∑ w, K w) ≤ ∑ w, if ∀ z ∈ T, pass c z w then K w else 0 := by
  obtain ⟨T,_,h⟩ := URankPair.build c mono mp size cut bound rp hr r univ
    (by simpa using large) (by simpa using slack) K nn supp
  exact ⟨T,h⟩
