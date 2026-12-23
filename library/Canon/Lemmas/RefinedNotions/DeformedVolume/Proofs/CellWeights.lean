/-
Weights of tuples of cells that cancel on the faces.
-/
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Weight

/-!
# Smearing a simplex over labelled cells

Let a group act on a set of labels, each naming a cell of hyperbolic space, so that the cells are
moved by isometries.  A tuple of labels has as its weight the measure of the isometries that carry
the vertices of a simplex into the cells, minus that for the mirror image of the simplex.  No
discrete group of isometries is needed: the cells may overlap, and only nearby ones have to tile.

Route: three vertices are carried to their mirror images by an isometry, and the Haar measure is
invariant under it, so the weights cancel on each face around which the cells tile.

## Main definitions

* `RefinedNotions.IsCellFamily`: cells moved by isometries.
* `RefinedNotions.cellWeight`: the weight of a tuple of labels.

## Main results

* `RefinedNotions.IsCellFamily.sum_cellWeight_mul_boundary`: the weights make a cycle.
-/

noncomputable section

open MeasureTheory Measure Set
open scoped MatrixGroups

namespace RefinedNotions

open Canon Canon.UpperHalfSpace3 Manifold3.GromovThurston

attribute [local instance] borelSpecialLinear

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {A : V → Set UpperHalfSpace3} {k : ℕ}

/-- Cells of finite volume that a group moves by isometries. -/
structure IsCellFamily (Γ : Type*) {V : Type*} [Group Γ] [MulAction Γ V]
    (A : V → Set UpperHalfSpace3) : Prop where
  measurableSet : ∀ v, MeasurableSet (A v)
  measure_ne_top : ∀ v, hyperbolicMeasure (A v) ≠ ⊤
  exists_smul_mem_iff : ∀ γ : Γ, ∃ a : SL(2, ℂ), ∀ v p, a • p ∈ A (γ • v) ↔ p ∈ A v

/-- The measure of the isometries that carry the points of a configuration into the cells with the
given labels. -/
def cellWeight (A : V → Set UpperHalfSpace3) (x : Fin k → UpperHalfSpace3) (κ : Fin k → V) : ℝ :=
  (haar : Measure SL(2, ℂ)).real {g | ∀ j, g • x j ∈ A (κ j)}

/-- The isometries carrying a point into a cell form a measurable set. -/
theorem IsCellFamily.measurableSet_setOf (hA : IsCellFamily Γ A) (x : Fin k → UpperHalfSpace3)
    (κ : Fin k → V) : MeasurableSet {g : SL(2, ℂ) | ∀ j, g • x j ∈ A (κ j)} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (hA.measurableSet (κ j)).preimage (continuous_orbitMap (x j)).measurable

/-- The isometries carrying the points of a configuration into cells have finite measure. -/
theorem IsCellFamily.haar_ne_top (hA : IsCellFamily Γ A) (x : Fin (k + 1) → UpperHalfSpace3)
    (κ : Fin (k + 1) → V) :
    (haar : Measure SL(2, ℂ)) {g | ∀ j, g • x j ∈ A (κ j)} ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ hg => hg 0)
    (haar_orbit_preimage_ne_top (x 0) (hA.measurableSet _) (hA.measure_ne_top _))

/-- Weights are invariant under the group. -/
theorem IsCellFamily.cellWeight_smul (hA : IsCellFamily Γ A) (x : Fin k → UpperHalfSpace3)
    (γ : Γ) (κ : Fin k → V) : cellWeight A x (γ • κ) = cellWeight A x κ := by
  obtain ⟨a, ha⟩ := hA.exists_smul_mem_iff γ
  have h : {g : SL(2, ℂ) | ∀ j, g • x j ∈ A (κ j)} =
      (a * ·) ⁻¹' {g | ∀ j, g • x j ∈ A ((γ • κ) j)} := by
    ext g
    simp [mul_smul, ha]
  rw [cellWeight, cellWeight, h, measureReal_def, measureReal_def, measure_preimage_mul]

/-- Weights do not change when the configuration is moved by an isometry. -/
theorem cellWeight_comp_smul (A : V → Set UpperHalfSpace3) (a : SL(2, ℂ))
    (x : Fin k → UpperHalfSpace3) (κ : Fin k → V) :
    cellWeight A (fun j => a • x j) κ = cellWeight A x κ := by
  have h : {g : SL(2, ℂ) | ∀ j, g • a • x j ∈ A (κ j)} =
      (· * a) ⁻¹' {g | ∀ j, g • x j ∈ A (κ j)} := by
    ext g
    simp [mul_smul]
  rw [cellWeight, h, measureReal_def, measure_preimage_mul_right]
  rfl

/-- The weights over the labels of one vertex add up to the weight of the face, when the cells
near the face tile. -/
theorem IsCellFamily.sum_cellWeight (hA : IsCellFamily Γ A) {y : Fin 4 → UpperHalfSpace3}
    {i : Fin 4} {τ : Fin 3 → V} {s : Finset (Fin 4 → V)}
    (hs : ∀ κ ∈ s, κ ∘ i.succAbove = τ)
    (hcell : ∀ g : SL(2, ℂ), (∀ l, g • y (i.succAbove l) ∈ A (τ l)) →
      ∃! κ, κ ∈ s ∧ g • y i ∈ A (κ i)) :
    ∑ κ ∈ s, cellWeight A y κ = cellWeight A (y ∘ i.succAbove) τ := by
  have hmem : ∀ κ ∈ s, ∀ g : SL(2, ℂ), (∀ j, g • y j ∈ A (κ j)) ↔
      (∀ l, g • y (i.succAbove l) ∈ A (τ l)) ∧ g • y i ∈ A (κ i) := fun κ hκ g => by
    rw [Fin.forall_iff_succAbove i, and_comm, ← hs κ hκ]
    rfl
  have hU : {g : SL(2, ℂ) | ∀ l, g • (y ∘ i.succAbove) l ∈ A (τ l)} =
      ⋃ κ ∈ s, {g | ∀ j, g • y j ∈ A (κ j)} := by
    ext g
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hg
      obtain ⟨κ, ⟨hκ, hgκ⟩, -⟩ := hcell g hg
      exact ⟨κ, hκ, (hmem κ hκ g).2 ⟨hg, hgκ⟩⟩
    · rintro ⟨κ, hκ, hg⟩
      exact ((hmem κ hκ g).1 hg).1
  simp only [cellWeight]
  rw [hU, measureReal_biUnion_finset (fun κ hκ κ' hκ' hne => ?_)
    (fun κ _ => hA.measurableSet_setOf y κ) fun κ _ => hA.haar_ne_top y κ]
  refine disjoint_left.2 fun g hg hg' => hne ?_
  have h := (hmem κ hκ g).1 hg
  exact (hcell g h.1).unique ⟨hκ, h.2⟩ ⟨hκ', ((hmem κ' hκ' g).1 hg').2⟩

/-- Sums of invariant functions over representatives do not depend on which entry is chosen in the
fundamental set. -/
theorem exists_sum_eq_sum {F : Set V} (hF : ∀ v, ∃! γ : Γ, γ • v ∈ F) {P : (Fin 4 → V) → Prop}
    (hP : ∀ (γ : Γ) κ, P κ → P (γ • κ)) {T : Finset (Fin 4 → V)}
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ P κ) (b : Fin 4) :
    ∃ T' : Finset (Fin 4 → V), (∀ κ, κ ∈ T' ↔ κ b ∈ F ∧ P κ) ∧
      ∀ H : (Fin 4 → V) → ℝ, (∀ (γ : Γ) κ, H (γ • κ) = H κ) → ∑ κ ∈ T, H κ = ∑ κ ∈ T', H κ := by
  classical
  choose r hr using fun v => (hF v).exists
  have huniq : ∀ v (γ : Γ), γ • v ∈ F → γ = r v := fun v γ h => (hF v).unique h (hr v)
  have hone : ∀ v ∈ F, r v = 1 := fun v hv => (huniq v 1 (by rwa [one_smul])).symm
  have hback : ∀ (a b : Fin 4) (κ : Fin 4 → V), κ a ∈ F →
      r ((r (κ b) • κ) a) • r (κ b) • κ = κ := by
    intro a b κ ha
    have h : r ((r (κ b) • κ) a) * r (κ b) = 1 := by
      rw [← hone _ ha]
      refine huniq _ _ ?_
      rw [mul_smul]
      exact hr _
    rw [← mul_smul, h, one_smul]
  refine ⟨T.image fun κ => r (κ b) • κ, fun κ => ?_, fun H hH => ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨κ, hκ, rfl⟩
      exact ⟨hr _, hP _ _ ((hT κ).1 hκ).2⟩
    · rintro ⟨hb, hPκ⟩
      exact ⟨r (κ 0) • κ, (hT _).2 ⟨hr _, hP _ _ hPκ⟩, hback b 0 κ hb⟩
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun κ _ => (hH _ _).symm
    · intro κ hκ κ' hκ' h
      rw [← hback 0 b κ ((hT κ).1 hκ).1, ← hback 0 b κ' ((hT κ').1 hκ').1]
      simp only at h
      rw [h]

/-- **The weights make a cycle.**  An invariant function of three labels has on the faces of the
weighted tuples the sum zero, when the cells near each triple where it does not vanish tile. -/
theorem IsCellFamily.sum_cellWeight_mul_boundary (hA : IsCellFamily Γ A) {F : Set V}
    (hF : ∀ v, ∃! γ : Γ, γ • v ∈ F) {P : (Fin 4 → V) → Prop}
    (hP : ∀ (γ : Γ) κ, P κ → P (γ • κ)) {T : Finset (Fin 4 → V)}
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ P κ) {x : Fin 4 → UpperHalfSpace3} {β : (Fin 3 → V) → ℝ}
    (hβ : ∀ (γ : Γ) τ, β (γ • τ) = β τ)
    (hcell : ∀ (i : Fin 4) (κ : Fin 4 → V), P κ → β (κ ∘ i.succAbove) ≠ 0 →
      ∀ y ∈ ({x, mirror x} : Set (Fin 4 → UpperHalfSpace3)), ∀ g : SL(2, ℂ),
        (∀ l, g • y (i.succAbove l) ∈ A (κ (i.succAbove l))) →
          ∃! κ', (P κ' ∧ κ' ∘ i.succAbove = κ ∘ i.succAbove) ∧ g • y i ∈ A (κ' i)) :
    ∑ κ ∈ T, (cellWeight A x κ - cellWeight A (mirror x) κ) *
      ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (κ ∘ i.succAbove) = 0 := by
  classical
  simp only [Finset.mul_sum, mul_left_comm _ ((-1 : ℝ) ^ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum]
  obtain ⟨T', hT', hsum⟩ := exists_sum_eq_sum hF hP hT (i.succAbove 0)
  rw [hsum _ fun γ κ => ?_, ← Finset.sum_fiberwise_of_maps_to
    (g := fun κ : Fin 4 → V => κ ∘ i.succAbove) (t := T'.image fun κ => κ ∘ i.succAbove)
    fun κ hκ => Finset.mem_image_of_mem _ hκ, Finset.sum_eq_zero, mul_zero]
  · intro τ hτ
    obtain ⟨κ₀, hκ₀, rfl⟩ := Finset.mem_image.1 hτ
    by_cases h0 : β (κ₀ ∘ i.succAbove) = 0
    · exact Finset.sum_eq_zero fun κ hκ => by rw [(Finset.mem_filter.1 hκ).2, h0, mul_zero]
    set s := T'.filter fun κ => κ ∘ i.succAbove = κ₀ ∘ i.succAbove with hs
    have hmem : ∀ κ, κ ∈ s ↔ P κ ∧ κ ∘ i.succAbove = κ₀ ∘ i.succAbove := fun κ => by
      rw [hs, Finset.mem_filter, hT', and_assoc, and_iff_right_iff_imp]
      intro h
      have := congrFun h.2 0
      simp only [Function.comp_apply] at this
      rw [this]
      exact ((hT' κ₀).1 hκ₀).1
    have hw : ∀ y ∈ ({x, mirror x} : Set (Fin 4 → UpperHalfSpace3)),
        ∑ κ ∈ s, cellWeight A y κ = cellWeight A (y ∘ i.succAbove) (κ₀ ∘ i.succAbove) :=
      fun y hy => hA.sum_cellWeight (fun κ hκ => ((hmem κ).1 hκ).2) fun g hg => by
        simpa only [hmem] using hcell i κ₀ ((hT' κ₀).1 hκ₀).2 h0 y hy g hg
    obtain ⟨a, ha⟩ := exists_smul_eq_mirror (x ∘ i.succAbove)
    have hmir : mirror x ∘ i.succAbove = fun l => a • (x ∘ i.succAbove) l :=
      funext fun l => (ha l).symm
    rw [Finset.sum_congr rfl fun κ hκ => by rw [((hmem κ).1 hκ).2], ← Finset.sum_mul,
      Finset.sum_sub_distrib, hw x (Or.inl rfl), hw _ (Or.inr rfl), hmir,
      cellWeight_comp_smul, sub_self, zero_mul]
  · rw [hA.cellWeight_smul, hA.cellWeight_smul]
    exact congrArg _ (hβ γ (κ ∘ i.succAbove))

end RefinedNotions
