import AFTD.Prelude
import AFTD.Kb.Tcs.StTightOfCore
import AFTD.Kb.Tcs.StClearPair

/-!
# st_every_merge_required

Topic: graphs   Node: 30ee7d8c3e9f

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiment 104812.

In the ordered two-sided triple problem with at least four rows on at most two extra donors, suppose no row has an interval free of other rows with distinct inward labels. Assume that all failing proper subfamilies of at least two rows with at most two extra donors and arbitrary new flank assignments are noninterlacing, with different inward labels in each successive gap within a row. Then deleting any one row and identifying any two different donors gives a connected permitted exchange.
-/

open STSplice STLeaf
open scoped Classical

theorem st_blocked_gap_count {I A : Type} {N : ℕ} {S T : Finset I} {p : I → Fin 3 → ℕ}
    {a b : I → Fin 3 → A} (sp : Spacing N p) (ne : T.Nonempty) (sub : T ⊆ S)
    (reg : Regular T p a b) (no : ∀ i ∈ T, ¬ Clear S p a b i) :
    T.card + 1 ≤ 3 * (S \ T).card := by
  have sorted (i : I) : ∃ j k l, p i j < p i k ∧ p i k < p i l := by
    have sf : Flat {i} p := by
      intro x hx y hy xy
      exact (xy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    obtain ⟨r,hr,j,k,l,u,v,_⟩ := leaf sp (Finset.singleton_nonempty i) sf
    rw [Finset.mem_singleton.mp hr] at u v
    exact ⟨j,k,l,u,v⟩
  choose j k l s t using sorted
  have cases' (i : I) (q : Fin 3) : q = j i ∨ q = k i ∨ q = l i := by
    have e₁ : j i ≠ k i := fun e => (s i).ne (congrArg (p i) e)
    have e₂ : k i ≠ l i := fun e => (t i).ne (congrArg (p i) e)
    have e₃ : j i ≠ l i := fun e => ((s i).trans (t i)).ne (congrArg (p i) e)
    omega
  let left (i : I) := p i (j i)
  let mid (i : I) := p i (k i)
  let last (i : I) := p i (l i)
  have early (i) (q : Fin 3) : left i ≤ p i q := by
    have := s i
    have u := t i
    unfold left
    rcases cases' i q with e|e|e <;> rw [e] <;> omega
  let X := (T.image left) ∪ (T.image mid)
  let D := ((S \ T) ×ˢ (Finset.univ : Finset (Fin 3))).image (fun z => p z.1 z.2)
  let Y := T.image left ∪ D
  have sep {i r : I} {m n : Fin 3} (eq : p i m = p r n) : i = r ∧ m = n := by
    by_contra h
    have dis : i ≠ r ∨ m ≠ n := by
      by_cases e : i = r
      · exact .inr (fun h' => h ⟨e,h'⟩)
      · exact .inl e
    have := sp.2 i m r n dis
    omega
  have size : X.card = T.card + T.card := by
    have apart : Disjoint (T.image left) (T.image mid) := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hz
      obtain ⟨r,hr,f⟩ := Finset.mem_image.mp h
      have ir := (sep (e.trans f.symm)).1
      subst r
      exact (s i).ne (e.trans f.symm)
    have il : Function.Injective left := fun _ _ e => (sep e).1
    have im : Function.Injective mid := fun _ _ e => (sep e).1
    unfold X
    rw [Finset.card_union_of_disjoint apart,
      Finset.card_image_of_injective _ il, Finset.card_image_of_injective _ im]
  have upper : Y.card ≤ T.card + (S \ T).card * 3 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
    exact Finset.card_image_le.trans (by simp)
  have gap {i : I} (hi : i ∈ T) {m n} (lt : p i m < p i n) (d : b i m ≠ a i n)
      (adj : m = j i ∧ n = k i ∨ m = k i ∧ n = l i) :
      ∃ y ∈ Y, p i m < y ∧ ∀ x ∈ X, p i m < x → y ≤ x := by
    let P (y : ℕ) := p i m < y ∧ ∃ r ∈ S.erase i, ∃ o, y = p r o
    have h : ∃ y, P y ∧ y < p i n := by
      by_contra e
      apply no i hi
      refine ⟨m,n,lt,d,?_⟩
      rintro ⟨r,hr,o,u,v⟩
      exact e ⟨p r o,⟨u,r,hr,o,rfl⟩,v⟩
    let y := Nat.find h
    obtain ⟨⟨u,r,hr,o,f⟩,v⟩ := (show P y ∧ y < p i n from Nat.find_spec h)
    have first (z) (hz : P z) : y ≤ z := by
      by_cases e : z < p i n
      · exact Nat.find_min' h ⟨hz,e⟩
      · omega
    have ir := (Finset.mem_erase.mp hr).1.symm
    have ym : y ∈ Y := by
      by_cases rt : r ∈ T
      · have h₀ := reg.1 i hi r rt ir m n o (by omega) (by omega) (j r)
        have le := first (left r) ⟨h₀.1,r,hr,j r,rfl⟩
        have rv : y = left r := le.antisymm (by rw [f]; exact early _ _)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,rt,rv.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r,o),
          Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hr).2,rt⟩,
            Finset.mem_univ _⟩,f.symm⟩)
    refine ⟨y,ym,u,?_⟩
    intro x xm xx
    obtain ⟨q,hq,w,eq⟩ : ∃ q ∈ T, ∃ w, x = p q w := by
      rcases Finset.mem_union.mp xm with e|e
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp e
        exact ⟨q,hq,j q,rfl⟩
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp e
        exact ⟨q,hq,k q,rfl⟩
    by_cases qi : q = i
    · subst q
      by_contra! sm
      have sm₁ := s i
      have sm₂ := t i
      rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases cases' i w with e|e|e <;> rw [e] at eq <;> omega
    · exact first x ⟨xx,q,Finset.mem_erase.mpr ⟨qi,sub hq⟩,w,eq⟩
  have choice (x : ℕ) (hx : x ∈ X) :
      ∃ y ∈ Y, x < y ∧ ∀ z ∈ X, x < z → y ≤ z := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact gap hi (s i) (reg.2 i hi _ _ _ (s i) (t i)).1 (.inl ⟨rfl,rfl⟩)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact gap hi (t i) (reg.2 i hi _ _ _ (s i) (t i)).2 (.inr ⟨rfl,rfl⟩)
  choose! F mem lt bound using choice
  obtain ⟨i,hi,minimal⟩ := Finset.exists_min_image T left ne
  have im : Set.MapsTo F (↑X : Set ℕ) ↑(Y.erase (left i)) := by
    intro x hx
    have le : left i ≤ x := by
      rcases Finset.mem_union.mp hx with e|e
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp e
        exact minimal _ hr
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp e
        exact (minimal r hr).trans (s r).le
    exact Finset.mem_erase.mpr ⟨(le.trans_lt (lt x hx)).ne',mem x hx⟩
  have inj : Set.InjOn F X := by
    intro x hx z hz e
    rcases lt_trichotomy x z with d|d|d
    · have := bound x hx z hz d
      have := lt z hz
      omega
    · exact d
    · have := bound z hz x hx d
      have := lt x hx
      omega
  have small := Finset.card_le_card_of_injOn F im inj
  have ms : left i ∈ Y := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  rw [Finset.card_erase_of_mem ms] at small
  have nonzero := Finset.card_pos.mpr ne
  omega

open STSplice STLeaf
open scoped Classical

theorem st_every_merge_required {I A : Type} {N : ℕ} {S : Finset I} {T : Finset A}
    {p : I → Fin 3 → ℕ} {a b : I → Fin 3 → A} (sp : Spacing N p)
    (many : 4 ≤ S.card) (cnt : T.card ≤ S.card + 2) (cov : Covers S T a b)
    (no : ∀ i ∈ S, ¬ Clear S p a b i)
    (ih : ∀ (U : Finset I) (W : Finset A) (a' b' : I → Fin 3 → A),
      U ⊂ S → 2 ≤ U.card → W.card ≤ U.card+2 → Covers U W a' b' →
      ¬ Wins N U p a' b' → Regular U p a' b')
    {i : I} (hi : i ∈ S) {x y : A} (hx : x ∈ T) (hy : y ∈ T) (dif : x ≠ y) :
    Wins N (S.erase i) p (fun r s => merge x y (a r s)) (fun r s => merge x y (b r s)) := by
  by_contra bad
  have c₁ := Finset.card_erase_of_mem hi
  have c₂ := Finset.card_erase_of_mem hx
  have sub := Finset.erase_subset i S
  have mem {z} (hz : z ∈ T) : merge x y z ∈ T.erase x := by
    apply Finset.mem_erase.mpr
    unfold merge
    split
    · exact ⟨dif.symm,hy⟩
    · exact ⟨by assumption,hz⟩
  have cover : Covers (S.erase i) (T.erase x) (fun u t => merge x y (a u t))
      (fun u t => merge x y (b u t)) := by
    intro u hu t
    exact ⟨mem (cov u (sub hu) t).1,mem (cov u (sub hu) t).2⟩
  have reg := ih _ _ _ _ (Finset.erase_ssubset hi) (by omega)
    (by omega : (T.erase x).card ≤ (S.erase i).card + 2) cover bad
  have orig : Regular (S.erase i) p a b := by
    refine ⟨reg.1,?_⟩
    intro z hz u v w uv vw
    have z' := reg.2 z hz u v w uv vw
    exact ⟨fun e => z'.1 (congrArg (merge x y) e),fun e => z'.2 (congrArg (merge x y) e)⟩
  have size := st_blocked_gap_count sp (Finset.card_pos.mp (by omega)) sub orig
    (fun r hr => no r (sub hr))
  rw [Finset.card_sdiff_of_subset sub] at size
  omega
