/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/GroupLieAlgebra.lean
  Copyright (c) 2024 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
/-
The tangent bundle of the circle is a trivial line bundle.
-/
import Canon.Lemmas.RelativeCohomology.SpanningSection
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tangent bundle of the circle is trivial

On a Lie group, the left translates of a tangent vector at the identity that is not zero form a
vector field without zeros.  On the circle such a field spans every tangent line, so it
identifies the tangent bundle with the trivial line bundle.

* `mulInvariantVectorField_ne_zero`: an invariant vector field of a Lie group that is not zero at
  the identity has no zero.
* `Circle.tangentTrivialization`: the homeomorphism from the total space of the trivial line
  bundle over the circle onto the tangent bundle, over the identity of the circle and linear on
  the fibres (`Circle.tangentTrivialization_proj`,
  `Circle.tangentTrivialization_snd_eq_zero_iff`).
-/

open scoped Manifold
open Bundle

section LieGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness 𝕜 3) G]

/-- An invariant vector field of a Lie group that is not zero at the identity has no zero: the
derivative of a left translation is injective. -/
theorem mulInvariantVectorField_ne_zero {v : GroupLieAlgebra I G} (hv : v ≠ 0) (g : G) :
    mulInvariantVectorField v g ≠ 0 := by
  intro h
  have M : minSmoothness 𝕜 3 ≠ 0 := lt_of_lt_of_le (by simp) le_minSmoothness |>.ne'
  have A : mfderiv I I ((fun x : G => g⁻¹ * x) ∘ fun x : G => g * x) 1 =
      ContinuousLinearMap.id _ _ := by
    have : ((fun x : G => g⁻¹ * x) ∘ fun x : G => g * x) = id := by ext x; simp
    rw [this, id_eq, mfderiv_id]
  rw [mfderiv_comp (I' := I) _ (contMDiff_mul_left.contMDiffAt.mdifferentiableAt M)
    (contMDiff_mul_left.contMDiffAt.mdifferentiableAt M)] at A
  have hA := congrArg (fun L => L v) A
  simp only [ContinuousLinearMap.comp_apply] at hA
  have h' : mfderiv I I (fun x : G => g * x) 1 v = 0 := h
  rw [h', map_zero] at hA
  exact hv hA.symm

end LieGroup

namespace Circle

/-- The invariant vector field of the circle with the value `1` at the identity. -/
noncomputable def unitVectorField (g : Circle) : TangentSpace (𝓡 1) g :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) g

/-- The invariant vector field of the circle is a continuous section of the tangent bundle. -/
theorem continuous_unitVectorField :
    Continuous fun g : Circle =>
      (⟨g, unitVectorField g⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1) : Circle → Type)) :=
  (contMDiff_mulInvariantVectorField (I := 𝓡 1) (G := Circle)
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous

/-- The invariant vector field of the circle has no zero. -/
theorem unitVectorField_ne_zero (g : Circle) : unitVectorField g ≠ 0 := by
  have hv : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have h1 := congrArg norm h
    rw [PiLp.norm_single, norm_zero] at h1
    exact one_ne_zero (norm_eq_zero.1 h1)
  exact mulInvariantVectorField_ne_zero (I := 𝓡 1) (G := Circle) hv g

/-- The invariant vector field of the circle spans every tangent line. -/
theorem exists_smul_unitVectorField (g : Circle) (w : TangentSpace (𝓡 1) g) :
    ∃ t : ℝ, t • unitVectorField g = w :=
  exists_smul_eq_of_finrank_eq_one
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 from finrank_euclideanSpace_fin)
    (unitVectorField_ne_zero g) w

/-- **The tangent bundle of the circle is a trivial line bundle**: the homeomorphism
`(g, v) ↦ v • X g` from the total space of the trivial line bundle over the circle onto the
tangent bundle, for the invariant vector field `X`. -/
noncomputable def tangentTrivialization :
    TotalSpace (Fin 1 → ℝ) (Trivial Circle (Fin 1 → ℝ)) ≃ₜ
      TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1) : Circle → Type) :=
  trivialLineHomeomorph unitVectorField continuous_unitVectorField unitVectorField_ne_zero
    exists_smul_unitVectorField

/-- The trivialisation of the tangent bundle of the circle covers the identity of the circle. -/
theorem tangentTrivialization_proj (x : TotalSpace (Fin 1 → ℝ) (Trivial Circle (Fin 1 → ℝ))) :
    (tangentTrivialization x).proj = x.proj :=
  trivialLineHomeomorph_proj unitVectorField continuous_unitVectorField unitVectorField_ne_zero
    exists_smul_unitVectorField x

/-- The trivialisation of the tangent bundle of the circle sends the vectors that are not zero,
and only those, to tangent vectors that are not zero. -/
theorem tangentTrivialization_snd_eq_zero_iff
    (x : TotalSpace (Fin 1 → ℝ) (Trivial Circle (Fin 1 → ℝ))) :
    (tangentTrivialization x).2 = 0 ↔ x.2 = 0 :=
  trivialLineHomeomorph_snd_eq_zero_iff unitVectorField continuous_unitVectorField
    unitVectorField_ne_zero exists_smul_unitVectorField x

end Circle
