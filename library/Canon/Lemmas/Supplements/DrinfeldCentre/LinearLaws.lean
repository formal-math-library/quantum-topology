/-
The laws of the Drinfeld centre of a monoidal bicategory with linear 2-morphisms.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.RegularCommutant
import Canon.Lemmas.Supplements.DrinfeldCentre.UnitTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorLaws

/-!
# The laws of the centre of a linear monoidal bicategory

A monoidal bicategory whose 2-morphisms form vector spaces, with bilinear tensor product, is
equivalent to the endofunctors of a module 2-category.  Those obey the laws of the Drinfeld centre.

* `Supplements.unitLaws_oppEnd`: the laws of the unit for endofunctors.
* `Supplements.centreLaws_of_linear`, `Supplements.unitLaws_of_linear`: the laws.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions

noncomputable section

namespace Supplements

/-- The endofunctors of a module 2-category obey the laws of the unit of the Drinfeld centre. -/
theorem unitLaws_oppEnd {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
    {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
    (A : ModuleTwoCategory MC M) : UnitLaws (OppEnd.monoidal k A) where
  natural := unitMonoidality_natural k A
  cocycle := unitMonoidality_cocycle k A
  left g := leftUnitorCell_cellMonoidal k A g.monoidality
  right g := rightUnitorCell_cellMonoidal k A g.monoidality
  mu h g := mu_cellCompatible_oppEnd k A h.app g.app

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] (MC : MonoidalBicategory C)
  [(ModuleTwoCategory.regular MC).IsLinear k]

include k in
/-- **A monoidal bicategory with linear 2-morphisms obeys the laws of the Drinfeld centre.** -/
theorem centreLaws_of_linear : CentreLaws MC :=
  centreLaws_of_isBiequivalence (commHomomorphism k (ModuleTwoCategory.regular MC))
    (isEquivalence_commHomomorphism_regular k MC).isBiequivalence (centreLaws_oppEnd k _)

include k in
/-- **A monoidal bicategory with linear 2-morphisms obeys the laws of the unit of the Drinfeld
centre.** -/
theorem unitLaws_of_linear : UnitLaws MC :=
  unitLaws_of_isBiequivalence (commHomomorphism k (ModuleTwoCategory.regular MC))
    (isEquivalence_commHomomorphism_regular k MC).isBiequivalence (unitLaws_oppEnd k _)

end Supplements

end
