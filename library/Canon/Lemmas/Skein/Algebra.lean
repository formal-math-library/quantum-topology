/-
Basic rules of the stacking product of the skein algebra of a surface.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.ModuleLift

/-!
# Rules of the skein algebra of a surface

The product of the classes of two framed links of the thickened surface is the class of their
stack, and the unit is the class of the empty link, both for isotopy classes and in the skein
algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

section LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The product of the classes of two framed links is the class of their stack. -/
theorem LinkClass.mk_mul_mk [IsManifold I ∞ F] [T2Space F]
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    @HMul.hMul (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) instHMul
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₁)
        (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) L₂) =
      Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₁.stack L₂) :=
  rfl

end LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinAlgebra

/-- The product of the ring structure is the stacking product. -/
theorem mul_apply [T2Space F] (x y : SkeinAlgebra o R A) : mul o R A x y = x * y :=
  rfl

/-- The product of the classes of two framed links is the class of the first stacked above the
second. -/
theorem mk_mul_mk [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinModule.mk (thickenedOrientation o) R A L₁ * SkeinModule.mk (thickenedOrientation o) R A L₂ =
      SkeinModule.mk (thickenedOrientation o) R A (L₁.stack L₂) := by
  refine (RelatorAlgebra.mul_mk_single (skeinSubmodule (thickenedOrientation o) R A)
    (mapDomain_mul_left_mem o R A) (mapDomain_mul_right_mem o R A)
    (Quotient.mk _ L₁) (Quotient.mk _ L₂) 1 1).trans ?_
  rw [mul_one]
  rfl

/-- The unit of the skein algebra is the class of the empty link. -/
theorem one_def [T2Space F] : (1 : SkeinAlgebra o R A) = SkeinModule.mk (thickenedOrientation o) R A
    ∅ :=
  rfl

/-- The structure map of the skein algebra sends a scalar to the corresponding multiple of the
class of the empty link. -/
theorem algebraMap_apply [T2Space F] (r : R) :
    algebraMap R (SkeinAlgebra o R A) r = r • SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

end SkeinAlgebra

end Skein
