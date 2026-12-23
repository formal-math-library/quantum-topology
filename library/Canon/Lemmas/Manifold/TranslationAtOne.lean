import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Derivatives of the translations by the identity of a group

In a group with a manifold structure the left and the right translation by the identity are the
identity map, so their derivatives at the identity fix every tangent vector; in a commutative
group the left and the right translation by an element have the same derivative.
-/

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The derivative at the identity of the right translation by the identity fixes every tangent
vector. -/
theorem mfderiv_mul_one_apply (x : GroupLieAlgebra I G) :
    (mfderiv I I (fun a : G => a * 1) (1 : G) x : E) = x := by
  have h1 : HasMFDerivAt I I (fun a : G => a * 1) (1 : G)
      (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    (hasMFDerivAt_id (1 : G)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => mul_one a)
  rw [h1.mfderiv]
  rfl

/-- The derivative at the identity of the left translation by the identity fixes every tangent
vector. -/
theorem mfderiv_one_mul_apply (x : GroupLieAlgebra I G) :
    (mfderiv I I (fun a : G => 1 * a) (1 : G) x : E) = x := by
  have h1 : HasMFDerivAt I I (fun a : G => 1 * a) (1 : G)
      (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    (hasMFDerivAt_id (1 : G)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => one_mul a)
  rw [h1.mfderiv]
  rfl

/-- In a commutative group the right and the left translation by an element have the same
derivative at the identity. -/
theorem mfderiv_mul_comm_apply {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G]
    (g : G) (x : GroupLieAlgebra I G) :
    (mfderiv I I (fun a : G => a * g) (1 : G) x : E) = mfderiv I I (fun a : G => g * a) (1 : G) x :=
  congrArg (fun f : G → G => (mfderiv I I f 1 x : E))
    (funext fun a => mul_comm a g : (fun a : G => a * g) = fun a : G => g * a)
