/-
Fusion multiplicities are numbers of simple summands.
-/
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.TensorCat.Simples

/-!
# Fusion multiplicities count simple summands

## Main result

* `TensorCat.fusionCoeff_eq_card`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Module

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasKernels C]

open scoped Classical in
/-- **The multiplicity of `Z` in `X ⊗ Y` is a number of summands**: if `X ⊗ Y` is a direct sum of
simple objects and the endomorphisms of the simple object `Z` are the scalars, then `fusionCoeff`
counts the summands that are isomorphic to `Z`. -/
theorem fusionCoeff_eq_card {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)]
    {X Y : C} (e : X ⊗ Y ≅ ⨁ S) (Z : C) [Simple Z] (hZ : finrank k (Z ⟶ Z) = 1) :
    fusionCoeff k X Y Z = (Finset.univ.filter fun i => Nonempty (Z ≅ S i)).card := by
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  exact finrank_hom_biproduct_of_finrank_end S Z hZ

end TensorCat
