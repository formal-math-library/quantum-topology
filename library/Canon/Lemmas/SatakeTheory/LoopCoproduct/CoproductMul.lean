/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.PrimitiveClass.CohomologyRing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Primitive
import Canon.Lemmas.SatakeTheory.PinningPart2.ClassesInput

/-!
# Coproducts of products of classes

On the cohomology of a convolution the cup product of two classes acts as one class after the other.
So the coproduct of classes on the affine Grassmannian, where it exists, is a map of rings.

## Main results

* `SatakeTheory.isCoproduct_one`, `SatakeTheory.IsCoproduct.mul`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement FurtherNotions.PrimitiveClass
open scoped DirectSum TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- The graded semiring `H*(Gr)`, found without unfolding the groups of classes. -/
instance gsemiring : DirectSum.GSemiring fun a => grassmannianCohomology ρ γ a :=
  gring.toGSemiring

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ

/-- The cup product of two classes acts as one after the other. -/
theorem action_mul {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))
    (y z : TotalCohomology ρ γ) : act (y * z) = act z ≫ act y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => rw [add_mul, map_add, hy, hy', map_add, Preadditive.comp_add]
  | of a x =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [mul_add, map_add, hz, hz', map_add, Preadditive.add_comp]
    | of b z =>
      rw [DirectSum.of_mul_of]
      exact ((isActionOf_iff P).1 (hact _ _)).unique hγ
        ((isActionOf_iff P).1 (isActionOf_cup (hact a x) (hact b z)))

/-- The unit acts as the identity. -/
theorem action_one {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x))) : act 1 = 𝟙 _ :=
  ((isActionOf_iff P).1 (hact 0 (unit ρ γ))).unique hγ
    ((isActionOf_iff P).1 (isActionOf_unitFamily γ P))

variable [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]

/-- **The coproduct of the unit** is `1 ⊗ 1`. -/
theorem isCoproduct_one (hconv : ρ.IsConvolutionProduct P fun A B => A ⊗ B)
    {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x))) :
    IsCoproduct ρ γ P 1 (1 ⊗ₜ[k] 1) := by
  refine ⟨hconv, act, hact, fun A B u v => ?_⟩
  have h (C : ρ.SatakeCategory P) (w : (ρ.cohomology P γ).obj C) : cupWith act w 1 = w :=
    congrArg (fun η => (η.app C).hom w) (action_one hγ hact)
  rw [TensorProduct.map_tmul, h, h]
  exact h (A ⊗ B) _

/-- **The coproduct of a cup product** is the product of the coproducts. -/
theorem IsCoproduct.mul {y z : TotalCohomology ρ γ}
    {s t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ} (hy : IsCoproduct ρ γ P y s)
    (hz : IsCoproduct ρ γ P z t) : IsCoproduct ρ γ P (y * z) (s * t) := by
  obtain ⟨hconv, act, hact, hy⟩ := hy
  obtain ⟨-, act', hact', hz⟩ := hz
  obtain rfl : act' = act := DirectSum.linearMap_ext k fun a => LinearMap.ext fun x =>
    ((isActionOf_iff P).1 (hact' a x)).unique hγ ((isActionOf_iff P).1 (hact a x))
  refine ⟨hconv, act', hact, fun A B u v => ?_⟩
  rw [action_mul hγ hact]
  refine (congrArg ((act' y).app (A ⊗ B)).hom (hz A B u v)).trans ?_
  clear hz
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
  | tmul x x' =>
    refine (hy A B _ _).trans (congrArg _ ?_)
    clear hy
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [map_add, add_mul, hs, hs']
    | tmul w w' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
      · exact (congrArg (fun η => (η.app A).hom u) (action_mul hγ hact w x)).symm
      · exact (congrArg (fun η => (η.app B).hom v) (action_mul hγ hact w' x')).symm

end SatakeTheory

end
