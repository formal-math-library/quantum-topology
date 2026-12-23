import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingCategory
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Tilting
import Canon.TensorCat.PivotalFunctor

/-!
# The tilting modules of quantum `sl₂` with their duals

The proofs on the `sl₂` theory use the category of tilting modules of Lusztig's quantum `sl₂` at any
value of the parameter, with the duals of modules and the pivotal structure of the element `K`.
Reading representations as modules, on the same spaces, is an equivalence from the official category
of tilting modules which respects the duals and the pivotal structures.

## Main results

* `Published3.Links.RankOneTilting.isEquivalence_toRankOne`
* `Published3.Links.RankOneTilting.exists_rightDual_iso`
* `Published3.Links.RankOneTilting.isPivotalFunctor_toRankOne`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open QuantumGroup QuantumGroup.CartanDatum Canon.LusztigSpecialisation

namespace Published3.Links.RankOneTilting

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- Representations of the restricted quantum group of `sl₂`, read as modules of the proofs on the
same spaces. -/
abbrev toModules : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (typeA 1)) k ζ) ⥤
    Canon.FinDimModule k (Canon.LusztigSpecialisation (Canon.CartanDatum.typeA 1) ζ) :=
  RestrictedUq.otherFunctor (typeA 1) ζ

instance : (toModules ζ).Monoidal :=
  inferInstanceAs (RestrictedUq.otherFunctor (typeA 1) ζ).Monoidal

/-- Official tilting modules of quantum `sl₂`, read as modules of the proofs on the same spaces. -/
abbrev toRankOne : (Tilting.isTilting (typeA 1) ζ).FullSubcategory ⥤ RankOneTilting ζ :=
  TensorCat.restrictSubcategory (toModules ζ) (Tilting.isTilting_iff_otherFunctor (typeA 1) ζ)

/-- **The tilting modules** of the proofs are the official ones: the reading is an equivalence. -/
theorem isEquivalence_toRankOne : (toRankOne ζ).IsEquivalence :=
  TiltingCategory.isEquivalence_tilting ζ (typeA 1)

instance : (toRankOne ζ).Monoidal :=
  TensorCat.restrictSubcategoryMonoidal _ _

attribute [local instance] rankOneRightRigid

local instance : Fact (typeA 1).IsFiniteType :=
  ⟨isFiniteType_typeA 1⟩

/-- The inverse of the isomorphism of the two algebras commutes with the antipodes. -/
theorem symm_antipode (u : Canon.LusztigSpecialisation (Canon.CartanDatum.typeA 1) ζ) :
    (RestrictedUq.otherBialgEquiv (typeA 1) k ζ).symm (HopfAlgebra.antipode k u) =
      HopfAlgebra.antipode k ((RestrictedUq.otherBialgEquiv (typeA 1) k ζ).symm u) :=
  Hopf.bialgHom_antipode (RestrictedUq.otherBialgEquiv (typeA 1) k ζ).symm.toBialgHom u

/-- The isomorphism of the two algebras carries `K_{2ρ}` to the pivotal element of the proofs. -/
theorem symm_pivotalElement : (RestrictedUq.otherBialgEquiv (typeA 1) k ζ).symm
    (pivotalElement (Canon.CartanDatum.typeA 1) ζ) =
      RestrictedUq.K (RootDatum.rootLattice (typeA 1)) k ζ (typeA 1).twoRho := by
  rw [← (typeA 1).twoRho_toOther (isFiniteType_typeA 1)]
  exact (RestrictedUq.otherEquiv (typeA 1) k ζ).symm_apply_eq.2
    (RestrictedUq.otherEquiv_K (typeA 1) k ζ _).symm

/-- The identity of the dual space, from the official dual of a tilting module to its dual in the
proofs. -/
def dualIso (X : (Tilting.isTilting (typeA 1) ζ).FullSubcategory) :
    (toRankOne ζ).obj Xᘁ ≅ ((toRankOne ζ).obj X)ᘁ :=
  ObjectProperty.isoMk _ (Canon.FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso (LinearEquiv.refl k (Module.Dual k X.obj.V))) fun u =>
      LinearMap.ext fun φ => LinearMap.ext fun x => congrArg
        (fun w => (show Module.Dual k X.obj.V from φ) (X.obj.ρ w x)) (symm_antipode ζ u).symm)

/-- **The duals.**  The reading carries the official right dual of a tilting module to the right
dual of the proofs: there is an isomorphism, the identity of the dual space, which carries the
evaluation and the coevaluation of the one to those of the other. -/
theorem exists_rightDual_iso (X : (Tilting.isTilting (typeA 1) ζ).FullSubcategory) :
    ∃ φ : (toRankOne ζ).obj Xᘁ ≅ ((toRankOne ζ).obj X)ᘁ,
      φ.hom ▷ (toRankOne ζ).obj X ≫ ε_ ((toRankOne ζ).obj X) ((toRankOne ζ).obj X)ᘁ =
          μ (toRankOne ζ) Xᘁ X ≫ (toRankOne ζ).map (ε_ X Xᘁ) ≫
            Functor.OplaxMonoidal.η (toRankOne ζ) ∧
        η_ ((toRankOne ζ).obj X) ((toRankOne ζ).obj X)ᘁ =
          Functor.LaxMonoidal.ε (toRankOne ζ) ≫ (toRankOne ζ).map (η_ X Xᘁ) ≫
            Functor.OplaxMonoidal.δ (toRankOne ζ) X Xᘁ ≫ (toRankOne ζ).obj X ◁ φ.hom :=
  ⟨dualIso ζ X, ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' fun _ _ => rfl), ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext <|
      FGModuleCat.hom_ext <| LinearMap.ext_ring
        (LinearMap.congr_fun (LinearMap.lTensor_id X.obj.V (Module.Dual k X.obj.V))
          (coevaluation k X.obj.V 1)).symm)⟩

/-- **The pivotal structure.**  The reading is a pivotal functor from the official category of
tilting modules, with the pivotal structure of `K_{2ρ}`, to that of the proofs. -/
theorem isPivotalFunctor_toRankOne :
    letI := (SharedLemmasB.Spherical.pivotalEquiv (RankOneTilting ζ)).symm rankOnePivotal
    TensorCat.IsPivotalFunctor (toRankOne ζ) := fun X =>
  ⟨(dualIso ζ X).hom, ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' fun _ _ => rfl), ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext <|
      FGModuleCat.hom_ext <| TensorProduct.ext' fun x φ => congrArg
        (fun w => (show Module.Dual k X.obj.V from φ) (X.obj.ρ w x)) (symm_pivotalElement ζ))⟩

end Published3.Links.RankOneTilting

end
