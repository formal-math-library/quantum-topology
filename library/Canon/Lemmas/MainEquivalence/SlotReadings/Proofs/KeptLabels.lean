import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemLabels

/-!
# Readings at the same labels

Let modules with labels be read as tuples of sheaves.  Along the identity of labels, the readings of
maps to modules do not change.

## Main results

* `SatakeTheory.MainEquivalence.obj_systemRelabel_id`: the sheaves are the same.
* `SatakeTheory.MainEquivalence.SystemOp.map_ofHom_id`: the readings are the same.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P O} {P₁ : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (T : SystemReading R P₁ c Z) {n : ℕ}

/-- The pullback of a sheaf along the identity of labels is the sheaf. -/
theorem obj_systemRelabel_id (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))) :
    (systemRelabel (id : Fin n → Fin n)).obj A = A :=
  congrArg (fun S => (colourFunctor (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) S).obj A) (OperatorMap.ext' (R' := OperatorMap.id _)
      ((congrArg Cat.Hom.toFunctor (congrArg SSet.hoFunctor.map
        ((congrArg Prestack.pullback (tupleChange_id X W)).trans (pullback_id _)))).trans
          (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))))

/-- Modules at the same labels. -/
theorem SystemOp.map_ofHom_id {x : BaseChange (CommonSlots.forget.{u + 1} (Fin n)) P₁}
    {A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (f : x ⟶ (relabelModules P₁ id).obj ((T.point n).obj A)) :
    (ofHom T id f).map (eqToHom (obj_systemRelabel_id A)) = ofModule T f :=
  (OpTo.map_eqToHom _ _).trans ((Category.assoc _ _ _).trans
    (congrArg ((T.slots n).map f ≫ ·) (eqToHom_trans _ _)))

end SatakeTheory.MainEquivalence
