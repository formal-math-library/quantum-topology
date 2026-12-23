/-
Homomorphisms of algebras out of the skein algebra of a surface, from linear maps.
-/
import Canon.Lemmas.Skein.Algebra

/-!
# Homomorphisms of algebras out of a skein algebra

The skein algebra of a surface is spanned by the classes of framed links, the product of two
classes is the class of the stack, and the unit is the class of the empty link.  A linear map to
an algebra which sends the class of the empty link to `1` and the class of every stack to the
product of the images of the two classes is therefore a homomorphism of algebras.

## Main definitions and results

* `Skein.SkeinAlgebra.map_mul_of_forall_mk_mul`: a linear map which is multiplicative on the
  classes of framed links is multiplicative.
* `Skein.SkeinAlgebra.algHomOfLinear`: the homomorphism of algebras given by such a linear
  map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {R : Type*} [CommRing R] {A : Rˣ} {B : Type*} [Ring B]
  [Algebra R B]

/-- A linear map from the skein algebra of a surface to an algebra which is multiplicative on
the classes of framed links is multiplicative. -/
theorem map_mul_of_forall_mk_mul [T2Space F] (φ : SkeinAlgebra o R A →ₗ[R] B)
    (h : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      φ (SkeinModule.mk (thickenedOrientation o) R A L₁ *
          SkeinModule.mk (thickenedOrientation o) R A L₂) =
        φ (SkeinModule.mk (thickenedOrientation o) R A L₁) *
          φ (SkeinModule.mk (thickenedOrientation o) R A L₂))
    (x y : SkeinAlgebra o R A) : φ (x * y) = φ x * φ y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ => exact h L₁ L₂
    | hadd y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | hadd x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- The homomorphism of algebras out of the skein algebra of a surface given by a linear map
which sends the class of the empty link to `1` and the class of a stack of two framed links to
the product of the images of their classes. -/
def algHomOfLinear [T2Space F] (φ : SkeinAlgebra o R A →ₗ[R] B)
    (h1 : φ (SkeinModule.mk (thickenedOrientation o) R A ∅) = 1)
    (hmul : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      φ (SkeinModule.mk (thickenedOrientation o) R A (L₁.stack L₂)) =
        φ (SkeinModule.mk (thickenedOrientation o) R A L₁) *
          φ (SkeinModule.mk (thickenedOrientation o) R A L₂)) :
    SkeinAlgebra o R A →ₐ[R] B :=
  AlgHom.ofLinearMap φ h1
    (map_mul_of_forall_mk_mul φ fun L₁ L₂ => by rw [mk_mul_mk, hmul])

end SkeinAlgebra

end Skein
