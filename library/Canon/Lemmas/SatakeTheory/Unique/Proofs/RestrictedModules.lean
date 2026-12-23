import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.TransformationFamilies
import Canon.Lemmas.SatakeTheory.Unique.RestrictedTorsors

/-!
# The family of modules of a restricted representation

A tuple of complexes of representations of an affine group scheme has a family of modules over the
resolutions of its trivial torsors.  Along a homomorphism of groups the family of the restriction is
the pullback of the family.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_torsorModules`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.TrivialTorsors

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H']

/-- The resolved modules of a tuple at the trivial torsors. -/
abbrev torsorTuples (X : ComoduleTuple k H) : TrivialTorsors k H ⥤ SemifreeTuples k :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj X) ⋙ resolvedBaseChange k H

/-- The family of modules of a tuple over the resolutions of the trivial torsors. -/
def torsorModules (X : ComoduleTuple k H) : nerve (TrivialTorsors k H) ⟶ moduleFamily k :=
  nerveMap (torsorTuples X) ≫ SemifreeTuples.toFamily k

/-- An isomorphism of functors of two variables, at a fixed second variable. -/
private def isoAtSecond {A B D D' E E' : Type*} [Category A] [Category B] [Category D]
    [Category D'] [Category E] [Category E'] {T : A ⥤ B} {S : D ⥤ D'} {R : B × D ⥤ E}
    {R' : A × D' ⥤ E} (e : T.prod (𝟭 D) ⋙ R ≅ (𝟭 A).prod S ⋙ R') (Q : E ⥤ E') (X : D) :
    T ⋙ Functor.prod' (𝟭 B) ((Functor.const B).obj X) ⋙ R ⋙ Q ≅
      Functor.prod' (𝟭 A) ((Functor.const A).obj (S.obj X)) ⋙ R' ⋙ Q :=
  NatIso.ofComponents (fun a => Q.mapIso (e.app (a, X))) fun {a b} f => by
    have h := congrArg Q.map (e.hom.naturality (X := (a, X)) (Y := (b, X)) (Prod.mkHom f (𝟙 X)))
    simpa using h

/-- The resolved modules of a restriction. -/
def restrictTorsorTuples (π : H →ₐc[k] H') (X : ComoduleTuple k H) :
    torsorsAlong π ⋙ torsorTuples X ≅ torsorTuples ((restrict π).obj X) :=
  isoAtSecond (restrictExtensions π) (ModuleTuple.toSemifreeTuples k) X

/-- **The family of modules of a restriction** is the pullback of the family. -/
theorem areNaturallyEquivalentOver_torsorModules (π : H →ₐc[k] H') (X : ComoduleTuple k H) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (nerveMap (torsorsAlong π) ≫ torsorModules X)
      (torsorModules ((restrict π).obj X)) := by
  refine SemifreeTuples.areNaturallyEquivalentOver_toFamily
    (F := torsorsAlong π ⋙ torsorTuples X) (restrictTorsorTuples π X).hom (fun c => ⟨rfl, ?_⟩)
    (fun c => ⟨rfl, rfl⟩) fun c => ?_
  · exact (TrivialTorsors.resolutions k H').map_id c
  · have := quasicategory_moduleFamily k
    exact (isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_edgeMk_of_isIso ((restrictTorsorTuples π X).hom.app c)).map
        (SemifreeTuples.toFamily k))

end SatakeTheory

end
