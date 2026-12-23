/-
Charts of a manifold followed by a linear change of coordinates of the model space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A chart followed by a linear change of coordinates

A chart of the maximal atlas of a manifold modelled on a normed space `E`, followed by a
continuous linear equivalence of `E`, is again a chart of the maximal atlas.  No smoothness of the
atlas is needed for this: the maximal atlas is stable under composition with the transformations
of the structure groupoid.  Hence a subset that some chart of the maximal atlas carries onto a
model set `T` near a point is also carried onto the image of `T` under any linear equivalence by
some chart.

For the model `ℝ³` this applies to the reflection `y₁ ↦ -y₁`, which exchanges the half-planes
`y₀ = 0, y₁ ≥ 0` and `y₀ = 0, y₁ ≤ 0`: it makes no difference which of the two is used to say
that a set is a surface with an edge (`Manifold.exists_chart_halfPlane_ge_iff`).

## Main results

* `Manifold.trans_continuousLinearEquiv_mem_maximalAtlas`
* `Manifold.exists_chart_image_eq_of_continuousLinearEquiv`,
  `Manifold.exists_chart_image_eq_and_of_continuousLinearEquiv`
* `Manifold.flipOne`, `Manifold.exists_chart_halfPlane_ge_iff`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {n : WithTop ℕ∞}

/-- A continuous linear equivalence of the model space belongs to the groupoid of `C^n`
transformations. -/
theorem continuousLinearEquiv_mem_contDiffGroupoid (R : E ≃L[ℝ] E) :
    R.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid n 𝓘(ℝ, E) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid] using R.contDiff.contDiffOn
  · simpa [contDiffPregroupoid] using R.symm.contDiff.contDiffOn

/-- A chart of the maximal atlas followed by a continuous linear equivalence of the model space
belongs to the maximal atlas. -/
theorem trans_continuousLinearEquiv_mem_maximalAtlas {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (R : E ≃L[ℝ] E) :
    φ.trans R.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
  have hR := continuousLinearEquiv_mem_contDiffGroupoid (n := n) R
  intro e he
  obtain ⟨h1, h2⟩ := hφ e he
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℝ, E)).trans ((contDiffGroupoid n 𝓘(ℝ, E)).symm hR) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℝ, E)).trans h2 hR

omit [ChartedSpace E M] in
/-- The image under a chart followed by a linear equivalence `R`, of the part of a set in the
domain, is the image under `R` of what the chart makes of it; the range is the image under `R`
of the range of the chart. -/
theorem trans_continuousLinearEquiv_image (φ : OpenPartialHomeomorph M E) (R : E ≃L[ℝ] E)
    (F : Set M) {T : Set E} (h : φ '' (φ.source ∩ F) = φ.target ∩ T) :
    (φ.trans R.toHomeomorph.toOpenPartialHomeomorph) ''
        ((φ.trans R.toHomeomorph.toOpenPartialHomeomorph).source ∩ F) =
      (φ.trans R.toHomeomorph.toOpenPartialHomeomorph).target ∩ R '' T := by
  have hsrc : (φ.trans R.toHomeomorph.toOpenPartialHomeomorph).source = φ.source := by
    simp
  have htgt : (φ.trans R.toHomeomorph.toOpenPartialHomeomorph).target = R '' φ.target := by
    ext y
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, mem_preimage, mem_image]
    constructor
    · intro hy
      exact ⟨_, hy, R.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [hsrc, htgt, ← image_inter R.injective, ← h, image_image]
  rfl

/-- If some chart of the maximal atlas, defined at `p`, carries the part of `F` in its domain
onto the part of `T` in its range, then for every linear equivalence `R` of the model space some
chart of the maximal atlas, defined at `p`, carries the part of `F` in its domain onto the part
of `R '' T` in its range. -/
theorem exists_chart_image_eq_of_continuousLinearEquiv (R : E ≃L[ℝ] E) {F : Set M} {p : M}
    {T : Set E}
    (h : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ R '' T := by
  obtain ⟨φ, hφ, hp, hF⟩ := h
  exact ⟨_, trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simpa using hp,
    trans_continuousLinearEquiv_image φ R F hF⟩

/-- The version of `exists_chart_image_eq_of_continuousLinearEquiv` for two sets carried onto two
model sets by the same chart. -/
theorem exists_chart_image_eq_and_of_continuousLinearEquiv (R : E ≃L[ℝ] E) {F C : Set M} {p : M}
    {T S : Set E}
    (h : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ T ∧ φ '' (φ.source ∩ C) = φ.target ∩ S) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ R '' T ∧ φ '' (φ.source ∩ C) = φ.target ∩ R '' S := by
  obtain ⟨φ, hφ, hp, hF, hC⟩ := h
  exact ⟨_, trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simpa using hp,
    trans_continuousLinearEquiv_image φ R F hF, trans_continuousLinearEquiv_image φ R C hC⟩

end General

/-- The reflection `(y₀, y₁, y₂) ↦ (y₀, -y₁, y₂)` of `ℝ³`. -/
def flipOne : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![y 0, -y 1, y 2]
      invFun := fun y => WithLp.toLp 2 ![y 0, -y 1, y 2]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [add_comm]
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp
      left_inv := by
        intro y; ext i; fin_cases i <;> simp
      right_inv := by
        intro y; ext i; fin_cases i <;> simp }

/-- The reflection `flipOne` keeps the coordinate `y₀`. -/
@[simp] theorem flipOne_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : flipOne y 0 = y 0 := rfl

/-- The reflection `flipOne` changes the sign of the coordinate `y₁`. -/
@[simp] theorem flipOne_apply_one (y : EuclideanSpace ℝ (Fin 3)) : flipOne y 1 = -y 1 := rfl

/-- The reflection `flipOne` keeps the coordinate `y₂`. -/
@[simp] theorem flipOne_apply_two (y : EuclideanSpace ℝ (Fin 3)) : flipOne y 2 = y 2 := rfl

/-- The reflection `flipOne` is an involution. -/
@[simp] theorem flipOne_flipOne (y : EuclideanSpace ℝ (Fin 3)) : flipOne (flipOne y) = y := by
  ext i; fin_cases i <;> simp

/-- The reflection `flipOne` exchanges the half-planes `y₀ = 0, y₁ ≤ 0` and `y₀ = 0, y₁ ≥ 0`. -/
theorem flipOne_image_halfPlane_ge :
    flipOne '' {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≥ y 1} =
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by simpa using hx0, by simpa using hx1⟩
  · rintro ⟨hy0, hy1⟩
    exact ⟨flipOne y, ⟨by simpa using hy0, by simpa using hy1⟩, flipOne_flipOne y⟩

/-- The reflection `flipOne` exchanges the half-planes `y₀ = 0, y₁ ≥ 0` and `y₀ = 0, y₁ ≤ 0`. -/
theorem flipOne_image_halfPlane_le :
    flipOne '' {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} =
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≥ y 1} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by simpa using hx0, by simpa using hx1⟩
  · rintro ⟨hy0, hy1⟩
    exact ⟨flipOne y, ⟨by simpa using hy0, by simpa using hy1⟩, flipOne_flipOne y⟩

/-- The reflection `flipOne` keeps the line `y₀ = y₁ = 0`. -/
theorem flipOne_image_line :
    flipOne '' {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} =
      {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by simpa using hx0, by simpa using hx1⟩
  · rintro ⟨hy0, hy1⟩
    exact ⟨flipOne y, ⟨by simpa using hy0, by simpa using hy1⟩, flipOne_flipOne y⟩

/-- **The two half-planes give the same notion of surface with edge.**  Near a point `p` of a
manifold `M` modelled on `ℝ³`, some chart of the maximal atlas carries `F` onto the half-plane
`y₀ = 0, y₁ ≤ 0` and `C` onto its edge if and only if some chart of the maximal atlas carries `F`
onto the half-plane `y₀ = 0, y₁ ≥ 0` and `C` onto its edge. -/
theorem exists_chart_halfPlane_ge_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F C : Set M} {p : M} :
    (∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≥ y 1} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}) ↔
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
  constructor
  · intro h
    have h' := exists_chart_image_eq_and_of_continuousLinearEquiv flipOne h
    rwa [flipOne_image_halfPlane_ge, flipOne_image_line] at h'
  · intro h
    have h' := exists_chart_image_eq_and_of_continuousLinearEquiv flipOne h
    rwa [flipOne_image_halfPlane_le, flipOne_image_line] at h'

end Manifold
