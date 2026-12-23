import Canon.Lemmas.MainEquivalence.VacuumCharacter.RootCoordinate

/-!
# The coordinate of a simple root at points of the Borel subgroup

The functions of a simple root on the Borel subgroup, its character and its coordinate, at products
of points given by maps of schemes.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.symm_mul_coordinate`: the coordinate at a product.
* `LanglandsStatement.IsSimpleRootCoordinate.character_eq`: the character comes from the torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped MonObj TensorProduct

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {α : Λ} {ξ a : H ⧸ P.borel}
  (h : IsSimpleRootCoordinate P α ξ a) {A : Type u} [CommRing A] [Algebra k A]
  (b b' : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P.borelGroup)

include h

/-- The character at a product. -/
theorem symm_mul_character : algHomEquivSpec.symm (b * b') ξ =
    algHomEquivSpec.symm b ξ * algHomEquivSpec.symm b' ξ := by
  obtain ⟨b, rfl⟩ := algHomEquivSpec.surjective b
  obtain ⟨b', rfl⟩ := algHomEquivSpec.surjective b'
  rw [← algHomEquivSpec_mul (WithConv.toConv b) (WithConv.toConv b')]
  simp only [Equiv.symm_apply_apply]
  refine (AlgHom.convMul_apply (WithConv.toConv b) (WithConv.toConv b') ξ).trans ?_
  rw [h.comul_character, Algebra.TensorProduct.lift_tmul]

/-- The coordinate at a product. -/
theorem symm_mul_coordinate : algHomEquivSpec.symm (b * b') a =
    algHomEquivSpec.symm b ξ * algHomEquivSpec.symm b' a + algHomEquivSpec.symm b a := by
  obtain ⟨b, rfl⟩ := algHomEquivSpec.surjective b
  obtain ⟨b', rfl⟩ := algHomEquivSpec.surjective b'
  rw [← algHomEquivSpec_mul (WithConv.toConv b) (WithConv.toConv b')]
  simp only [Equiv.symm_apply_apply]
  refine (AlgHom.convMul_apply (WithConv.toConv b) (WithConv.toConv b') a).trans ?_
  rw [h.comul_coordinate, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The character of a simple root comes from the torus. -/
theorem character_eq (hH : IsReductive k H) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ξ = r (.single α 1) := by
  have h₁ : P.torusRestriction ξ = AddMonoidAlgebra.single α 1 := h.character_torus
  refine hinj (Eq.trans ?_ (hr _).symm)
  have h₂ := congrArg (Algebra.TensorProduct.map
    (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ)
    (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)) h.comul_character
  refine h₂.trans ?_
  rw [Algebra.TensorProduct.map_tmul]
  exact congrArg₂ (· ⊗ₜ[k] ·) h₁ (h.radicalRestriction_eq_one hH)

end LanglandsStatement.IsSimpleRootCoordinate
