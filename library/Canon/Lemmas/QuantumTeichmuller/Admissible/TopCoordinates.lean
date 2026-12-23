import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Order.Field

/-!
# The largest coordinates of a point of a simplex

A set of coordinates is on top at a point if they are positive and larger than all others.  There is
at most one such set with a given number of elements, and the points at which it is on top form the
open star of its barycentre in the barycentric subdivision.  Where sets of several sizes are on top,
the mean of their barycentres has them on top too, and so has every point on the way there.

## Main definitions

* `QuantumTeichmuller.IsOnTop x A`: the coordinates in `A` are on top at `x`.
* `QuantumTeichmuller.HasTopSet k x`: some `k + 1` coordinates are on top.
* `QuantumTeichmuller.centre S x`: the mean of the barycentres of the top sets of sizes in `S`.
-/

noncomputable section

open Finset

namespace QuantumTeichmuller

variable {ι : Type*} {x y : ι → ℝ} {A B : Finset ι}

/-- The coordinates in `A` are positive and larger than all others. -/
def IsOnTop (x : ι → ℝ) (A : Finset ι) : Prop :=
  ∀ a ∈ A, 0 < x a ∧ ∀ b ∉ A, x b < x a

/-- The sets that are on top form a chain. -/
theorem IsOnTop.subset (hA : IsOnTop x A) (hB : IsOnTop x B) (h : A.card ≤ B.card) : A ⊆ B := by
  by_contra hAB
  have hBA : ¬ B ⊆ A := fun h' => hAB (eq_of_subset_of_card_le h' h).ge
  obtain ⟨a, ha, ha'⟩ := not_subset.1 hAB
  obtain ⟨b, hb, hb'⟩ := not_subset.1 hBA
  exact lt_asymm ((hA a ha).2 b hb') ((hB b hb).2 a ha')

/-- Sets of one size that are on top agree. -/
theorem IsOnTop.eq_of_card_eq (hA : IsOnTop x A) (hB : IsOnTop x B) (h : A.card = B.card) : A = B :=
  eq_of_subset_of_card_le (hA.subset hB h.le) h.ge

/-- The points at which a set is on top are convex. -/
theorem IsOnTop.add_smul (hx : IsOnTop x A) (hy : IsOnTop y A) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    IsOnTop ((1 - r) • x + r • y) A := by
  have key : ∀ {a b c d : ℝ}, a < b → c < d → (1 - r) * a + r * c < (1 - r) * b + r * d := by
    intro a b c d hab hcd
    rcases h₀.eq_or_lt with rfl | h
    · simpa using hab
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 h₁))
        (mul_lt_mul_of_pos_left hcd h)
  intro a ha
  refine ⟨?_, fun b hb => key ((hx a ha).2 b hb) ((hy a ha).2 b hb)⟩
  have h := key (hx a ha).1 (hy a ha).1
  rwa [mul_zero, mul_zero, add_zero] at h

/-- Some `k + 1` coordinates are on top. -/
def HasTopSet (k : ℕ) (x : ι → ℝ) : Prop :=
  ∃ A : Finset ι, A.card = k + 1 ∧ IsOnTop x A

open Classical in
/-- The `k + 1` coordinates that are on top. -/
def topSet (k : ℕ) (x : ι → ℝ) : Finset ι :=
  if h : HasTopSet k x then h.choose else ∅

theorem HasTopSet.card_topSet {k : ℕ} (h : HasTopSet k x) : (topSet k x).card = k + 1 := by
  rw [topSet, dif_pos h]
  exact h.choose_spec.1

theorem HasTopSet.isOnTop_topSet {k : ℕ} (h : HasTopSet k x) : IsOnTop x (topSet k x) := by
  rw [topSet, dif_pos h]
  exact h.choose_spec.2

theorem IsOnTop.topSet_eq {k : ℕ} (h : IsOnTop x A) (hk : A.card = k + 1) : topSet k x = A :=
  have hx : HasTopSet k x := ⟨A, hk, h⟩
  hx.isOnTop_topSet.eq_of_card_eq h (hx.card_topSet.trans hk.symm)

/-- At a vertex only one coordinate is on top. -/
theorem HasTopSet.eq_zero [Fintype ι] {k : ℕ} (h : HasTopSet k x) (hx : x ∈ stdSimplex ℝ ι) {i : ι}
    (hi : x i = 1) : k = 0 := by
  classical
  obtain ⟨A, hA, h⟩ := h
  have hsum : ∑ j ∈ univ.erase i, x j = 0 := by
    have := add_sum_erase univ x (mem_univ i)
    rw [hx.2, hi] at this
    linarith
  have hle : A ⊆ {i} := fun a ha => by
    by_contra hne
    exact (h a ha).1.ne' ((sum_eq_zero_iff_of_nonneg fun j _ => hx.1 j).1 hsum a
      (mem_erase.2 ⟨fun e => hne (mem_singleton.2 e), mem_univ a⟩))
  have := card_le_card hle
  rw [card_singleton] at this
  omega

/-- The positive coordinates are on top, and there are several of them off the vertices. -/
theorem exists_hasTopSet [Fintype ι] (hx : x ∈ stdSimplex ℝ ι) (h : ∀ i, x i ≠ 1) :
    ∃ k, k ≠ 0 ∧ k < Fintype.card ι ∧ HasTopSet k x := by
  classical
  let A := univ.filter fun a => 0 < x a
  have hA : IsOnTop x A := fun a ha => ⟨(mem_filter.1 ha).2, fun b hb =>
    lt_of_le_of_lt (not_lt.1 fun h' => hb (mem_filter.2 ⟨mem_univ b, h'⟩)) (mem_filter.1 ha).2⟩
  have hsum : ∑ a ∈ A, x a = 1 := by
    rw [← hx.2]
    exact sum_subset (filter_subset _ _) fun a _ ha => le_antisymm
      (not_lt.1 fun h' => ha (mem_filter.2 ⟨mem_univ a, h'⟩)) (hx.1 a)
  have h₀ : A.card ≠ 0 := fun h₀ => by simp [card_eq_zero.1 h₀] at hsum
  have h₁ : A.card ≠ 1 := fun h₁ => by
    obtain ⟨i, hi⟩ := card_eq_one.1 h₁
    rw [hi, sum_singleton] at hsum
    exact h i hsum
  have h₂ := card_le_univ A
  exact ⟨A.card - 1, by omega, by omega, A, by omega, hA⟩

/-- The points at which a set is on top form an open set. -/
theorem isOpen_isOnTop [Finite ι] (A : Finset ι) : IsOpen {x : ι → ℝ | IsOnTop x A} := by
  simp only [IsOnTop, Set.ofPred_forall, Set.ofPred_and]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply b) (continuous_apply a))

variable [DecidableEq ι]

/-- The barycentre of some coordinates. -/
def barycentre (A : Finset ι) (a : ι) : ℝ :=
  if a ∈ A then (A.card : ℝ)⁻¹ else 0

theorem barycentre_nonneg (A : Finset ι) (a : ι) : 0 ≤ barycentre A a := by
  unfold barycentre
  split_ifs <;> positivity

theorem sum_barycentre [Fintype ι] (h : A.Nonempty) : ∑ a, barycentre A a = 1 := by
  simp only [barycentre, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 h.card_pos.ne')

/-- The mean of the barycentres of the top sets with one more element than the numbers in `S`. -/
def starCentre (S : Finset ℕ) (x : ι → ℝ) (a : ι) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ k ∈ S, barycentre (topSet k x) a

variable {S : Finset ℕ}

theorem starCentre_congr (h : ∀ k ∈ S, topSet k x = topSet k y) :
    starCentre S x = starCentre S y := by
  refine funext fun a => ?_
  unfold starCentre
  rw [sum_congr rfl fun k hk => by rw [h k hk]]

theorem starCentre_mem_stdSimplex [Fintype ι] (hS : S.Nonempty) (h : ∀ k ∈ S, HasTopSet k x) :
    starCentre S x ∈ stdSimplex ℝ ι := by
  refine ⟨fun a => mul_nonneg (by positivity) (sum_nonneg fun k _ => barycentre_nonneg _ a), ?_⟩
  simp only [starCentre]
  rw [← mul_sum, sum_comm, sum_congr rfl fun k hk =>
    sum_barycentre (card_pos.1 ((h k hk).card_topSet ▸ k.succ_pos)), sum_const, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hS.card_pos.ne')

/-- The top sets stay on top at the centre. -/
theorem isOnTop_starCentre (h : ∀ k ∈ S, HasTopSet k x) {k : ℕ} (hk : k ∈ S) :
    IsOnTop (starCentre S x) (topSet k x) := by
  have hS : (0 : ℝ) < (S.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (card_pos.2 ⟨k, hk⟩))
  have hpos : ∀ a ∈ topSet k x, 0 < barycentre (topSet k x) a := fun a ha => by
    rw [barycentre, if_pos ha, (h k hk).card_topSet]
    positivity
  intro a ha
  refine ⟨mul_pos hS (sum_pos' (fun l _ => barycentre_nonneg _ a) ⟨k, hk, hpos a ha⟩),
    fun b hb => ?_⟩
  refine mul_lt_mul_of_pos_left (sum_lt_sum (fun l hl => ?_) ⟨k, hk, ?_⟩) hS
  · unfold barycentre
    split_ifs with hb' ha' <;> try positivity
    · exact le_rfl
    · exact absurd (((h l hl).isOnTop_topSet b hb').2 a ha')
        (((h k hk).isOnTop_topSet a ha).2 b hb).not_gt
  · rw [show barycentre (topSet k x) b = 0 from if_neg hb]
    exact hpos a ha

/-- The centre determines the top sets. -/
theorem starCentre_eq_iff (hx : ∀ k ∈ S, HasTopSet k x) (hy : ∀ k ∈ S, HasTopSet k y) :
    starCentre S x = starCentre S y ↔ ∀ k ∈ S, topSet k x = topSet k y := by
  refine ⟨fun h k hk => ?_, starCentre_congr⟩
  rw [← (isOnTop_starCentre hx hk).topSet_eq (hx k hk).card_topSet, h,
    (isOnTop_starCentre hy hk).topSet_eq (hy k hk).card_topSet]

/-- Near a point its top sets, and so its centre, do not change. -/
theorem eventually_starCentre_eq [Finite ι] (h : ∀ k ∈ S, HasTopSet k x) :
    ∀ᶠ y in nhds x, (∀ k ∈ S, HasTopSet k y) ∧ starCentre S y = starCentre S x := by
  have key : ∀ᶠ y in nhds x, ∀ k ∈ S, IsOnTop y (topSet k x) :=
    (Filter.eventually_all_finset S).2 fun k hk =>
      (isOpen_isOnTop _).mem_nhds (h k hk).isOnTop_topSet
  filter_upwards [key] with y hy
  exact ⟨fun k hk => ⟨_, (h k hk).card_topSet, hy k hk⟩, starCentre_congr fun k hk =>
    (hy k hk).topSet_eq (h k hk).card_topSet⟩

/-- Moving a point towards its centre changes no top set. -/
theorem isOnTop_add_smul (h : ∀ k ∈ S, HasTopSet k x) {k : ℕ} (hk : k ∈ S) {r : ℝ} (h₀ : 0 ≤ r)
    (h₁ : r ≤ 1) : IsOnTop ((1 - r) • x + r • starCentre S x) (topSet k x) :=
  (h k hk).isOnTop_topSet.add_smul (isOnTop_starCentre h hk) h₀ h₁

/-- Moving a point towards its centre changes no centre of fewer top sets. -/
theorem starCentre_add_smul (h : ∀ k ∈ S, HasTopSet k x) {S' : Finset ℕ} (hS' : S' ⊆ S) {r : ℝ}
    (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    starCentre S' ((1 - r) • x + r • starCentre S x) = starCentre S' x :=
  starCentre_congr fun k hk =>
    (isOnTop_add_smul h (hS' hk) h₀ h₁).topSet_eq (h k (hS' hk)).card_topSet

section Glued

variable {n : ℕ} {i i' : Fin (n + 1)} {x x' y y' : Fin (n + 1) → ℝ}

/-- Two points of simplices are glued along the sides opposite to the vertices `i` and `i'` by the
map that keeps the order of the vertices. -/
structure IsGlued (i i' : Fin (n + 1)) (x x' : Fin (n + 1) → ℝ) : Prop where
  left_eq_zero : x i = 0
  right_eq_zero : x' i' = 0
  eq : ∀ k : Fin n, x' (i'.succAbove k) = x (i.succAbove k)

theorem IsGlued.symm (h : IsGlued i i' x x') : IsGlued i' i x' x :=
  ⟨h.right_eq_zero, h.left_eq_zero, fun k => (h.eq k).symm⟩

theorem IsGlued.add_smul (h : IsGlued i i' x x') (h' : IsGlued i i' y y') (r : ℝ) :
    IsGlued i i' ((1 - r) • x + r • y) ((1 - r) • x' + r • y') where
  left_eq_zero := by simp [h.left_eq_zero, h'.left_eq_zero]
  right_eq_zero := by simp [h.right_eq_zero, h'.right_eq_zero]
  eq k := by simp [h.eq, h'.eq]

/-- The sets on top at glued points correspond. -/
theorem IsGlued.exists_isOnTop (h : IsGlued i i' x x') {A : Finset (Fin (n + 1))}
    (hA : IsOnTop x A) : ∃ B : Finset (Fin n), B.map i.succAboveEmb = A ∧
      IsOnTop x' (B.map i'.succAboveEmb) := by
  have hi : i ∉ A := fun hi => (hA i hi).1.ne' h.left_eq_zero
  refine ⟨univ.filter fun k => i.succAbove k ∈ A, ?_, ?_⟩
  · ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
    refine ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun ha => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (y := i) (ne_of_mem_of_not_mem ha hi)
    exact ⟨k, ha, rfl⟩
  · intro a ha
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [h.eq]
    refine ⟨(hA _ hk).1, fun b hb => ?_⟩
    rcases eq_or_ne b i' with rfl | hne
    · rw [h.right_eq_zero]
      exact (hA _ hk).1
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [h.eq]
      refine (hA _ hk).2 _ fun hl => hb ?_
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
      exact ⟨l, hl, rfl⟩

theorem IsGlued.hasTopSet_iff (h : IsGlued i i' x x') {k : ℕ} : HasTopSet k x ↔ HasTopSet k x' := by
  have key : ∀ {i i' : Fin (n + 1)} {x x' : Fin (n + 1) → ℝ}, IsGlued i i' x x' → HasTopSet k x →
      HasTopSet k x' := by
    rintro i i' x x' h ⟨A, hk, hA⟩
    obtain ⟨B, rfl, hB⟩ := h.exists_isOnTop hA
    exact ⟨_, by rw [card_map] at hk ⊢; exact hk, hB⟩
  exact ⟨key h, key h.symm⟩

theorem isGlued_barycentre (B : Finset (Fin n)) :
    IsGlued i i' (barycentre (B.map i.succAboveEmb)) (barycentre (B.map i'.succAboveEmb)) where
  left_eq_zero := if_neg (by simp [Fin.succAbove_ne])
  right_eq_zero := if_neg (by simp [Fin.succAbove_ne])
  eq k := by simp [barycentre]

/-- Centres are glued if the top sets correspond. -/
theorem isGlued_starCentre {S : Finset ℕ} (h : ∀ k ∈ S, ∃ B : Finset (Fin n),
    topSet k x = B.map i.succAboveEmb ∧ topSet k x' = B.map i'.succAboveEmb) :
    IsGlued i i' (starCentre S x) (starCentre S x') := by
  have key : ∀ k ∈ S, IsGlued i i' (barycentre (topSet k x)) (barycentre (topSet k x')) := by
    intro k hk
    obtain ⟨B, hB, hB'⟩ := h k hk
    rw [hB, hB']
    exact isGlued_barycentre B
  refine ⟨?_, ?_, fun l => ?_⟩ <;> unfold starCentre
  · rw [sum_eq_zero fun k hk => (key k hk).left_eq_zero, mul_zero]
  · rw [sum_eq_zero fun k hk => (key k hk).right_eq_zero, mul_zero]
  · rw [sum_congr rfl fun k hk => (key k hk).eq l]

/-- The centres of glued points are glued. -/
theorem IsGlued.starCentre (h : IsGlued i i' x x') {S : Finset ℕ} (hS : ∀ k ∈ S, HasTopSet k x) :
    IsGlued i i' (starCentre S x) (starCentre S x') :=
  isGlued_starCentre fun k hk => by
    obtain ⟨B, hB, hB'⟩ := h.exists_isOnTop (hS k hk).isOnTop_topSet
    exact ⟨B, hB.symm, hB'.topSet_eq (by rw [card_map, ← (hS k hk).card_topSet, ← hB, card_map])⟩

end Glued

end QuantumTeichmuller

end
