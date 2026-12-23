import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Natural universal arrows of pushes

Let pullback of sheaves along a morphism have a left adjoint, the push.  The tensor product of two
families of sheaves has an arrow to the pullback of its push, which is natural in both families, and
universal.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_natTrans`: natural universal arrows between
  isomorphic functors.
* `SatakeTheory.exists_unitArrow`: natural universal arrows of pushes.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry InfinityCat CartesianMonoidalCategory SSet
  LanglandsSpectral InfinityCat.Operators

noncomputable section

/-- Natural universal arrows after a change of the functors by isomorphisms. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_natTrans {D C E : Type*} [Category* D]
    [Category* C] [Category* E] {G : E ⥤ C} {P P' : D ⥤ C} {Q Q' : D ⥤ E} (i : P' ≅ P)
    (j : Q ≅ Q') {η : P ⟶ Q ⋙ G} (hη : ∀ x, G.IsUniversalArrowTo (η.app x)) :
    ∃ θ : P' ⟶ Q' ⋙ G, ∀ x, G.IsUniversalArrowTo (θ.app x) :=
  ⟨i.hom ≫ η ≫ Functor.whiskerRight j.hom G, fun x => (precomp_iff (i.hom.app x) _).2
    ((postcomp_iff (j.hom.app x) _).2 (hη x))⟩

namespace SatakeTheory

/-- **The unit of a push after tensor products of two families** is natural and universal. -/
theorem exists_unitArrow {k : Type u} [Field k] [CharZero k] {Y V : Prestack k} {φ : Y ⟶ V}
    {T : (Prestack.QCoh Y : SSet.{u + 1}) ⊗ (Prestack.QCoh Y : SSet.{u + 1}) ⟶
      (Prestack.QCoh Y : SSet.{u + 1})} (hT : (LanglandsSpectral.sheafTensor Y).IsTensorProduct T)
    {L : Prestack.qcohHo.obj (.op Y) ⥤ Prestack.qcohHo.obj (.op V)}
    (adj : L ⊣ Prestack.sheafPullback φ) {D : SSet.{u + 1}}
    (P Q : D ⟶ (Prestack.QCoh Y : SSet.{u + 1})) :
    ∃ η : ((hoFunctor.map P).toFunctor ⋙ toSheafColours Y) ⊗
          ((hoFunctor.map Q).toFunctor ⋙ toSheafColours Y) ⟶
        (((hoFunctor.map (lift P Q ≫ T)).toFunctor ⋙ L) ⋙ toSheafColours V) ⋙ colourPullback φ,
      ∀ x, (colourPullback φ).IsUniversalArrowTo (η.app x) := by
  obtain ⟨j⟩ := nonempty_tensor_families_iso hT P Q
  let R := (hoFunctor.map (lift P Q ≫ T)).toFunctor
  let I := (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm
  refine ⟨j.hom ≫ Functor.whiskerLeft R (Functor.whiskerRight adj.unit
    (toSheafColours Y) ≫ Functor.whiskerLeft L I.hom), fun x => ?_⟩
  have h := (isUniversalArrowTo_colourPullback_iff φ (adj.unit.app (R.obj x))).2
    (adj.isUniversalArrowTo_unit _)
  exact (Functor.IsUniversalArrowTo.precomp_iff (G := colourPullback φ) (j.app x).hom _).2 h

end SatakeTheory
