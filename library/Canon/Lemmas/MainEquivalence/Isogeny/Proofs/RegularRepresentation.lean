import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# The sheaf of the trivial torsor

The direct image of the structure sheaf along the map from a point to the classifying stack of an
affine group is its regular representation.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPointSheaf_regular`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors SatakeTheory.CoarseFunctor
  _root_.MainEquivalence DerivedGeometry.ComoduleTuple

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The sheaf of the trivial torsor** is that of the regular representation. -/
theorem exists_isPointSheaf_regular (hη : IsClassifyingStack k H η) :
    ∃ x : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      IsPointSheaf Z (η.left.app _ (trivialTorsor k H)) (hoObj x) ∧ IsRepresentationClass η
        (inDegreeZero ((Comod.cofree k H).obj (ModuleCat.of k k))) (sheafClass x) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let R := (Comod.cofree k H).obj (ModuleCat.of k k)
  let f := pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated (k := k)) η
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm f (pointSlice.leftFibrations_points Z _)
    (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs.1 hs.areNaturallyEquivalent hG hGe hGR adj
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hm
    (pointSlice Z (η.left.app _ (trivialTorsor k H)))
  obtain ⟨r⟩ := nonempty_representationPoint_iso R
  let e := (toColours hm Z).asEquivalence
  let e' := (toColours hm (pointSlice Z (η.left.app _ (trivialTorsor k H)))).asEquivalence
  let F := toSectionsHo k H ⋙ (hoFunctor.map (InfinityCat.underlyingMap G hG.1)).toFunctor ⋙
    toColours hm Z
  let b : e.functor.obj (hoObj (complexSheaf hG.1 (inDegreeZero R))) ≅ S.obj (𝟙_ _) :=
    eqToIso (congrArg (fun x => (toColours hm Z).obj (Truncated.HomotopyCategory.mk
      ((InfinityCat.underlyingMap G hG.1).app _ x))) (toSectionsUnderlying_app_point _)).symm ≪≫
        F.mapIso r.symm ≪≫ i
  refine ⟨_, ⟨e'.functor ⋙ S ⋙ e.inverse, ((e.toAdjunction.comp adj).comp
    e'.symm.toAdjunction).ofNatIsoLeft (Functor.isoWhiskerRight (toColoursPull hm f).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e'.unitIso.symm ≪≫
        Functor.rightUnitor _), ⟨e.unitIso.app _ ≪≫ e.inverse.mapIso (b ≪≫ S.mapIso j.symm)⟩⟩,
    isRepresentationClass_complexSheaf hs hG.1 hGR _⟩

end SatakeTheory.MainEquivalence

end
