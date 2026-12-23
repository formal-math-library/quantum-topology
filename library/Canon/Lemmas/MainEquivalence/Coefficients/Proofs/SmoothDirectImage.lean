import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.SmoothUnits

/-!
# Direct images along smooth maps preserve coproducts

Pushforward of crystals along a smooth map of affine schemes preserves colimits. Crystals on smooth
affine schemes are complexes of modules over the operators, so direct images of these along smooth
maps preserve coproducts.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_adjunction_algHomPullback`: pushforward of crystals.
* `SatakeTheory.CoarseFunctor.Joint.preservesCoproducts_directImage`: direct images of modules.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack Limits Opposite SSet InfinityCat
  InfinityCat.FamilySheaves InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor.Frame (leftFibrations_points_functorDeRham)

/-- If a left adjoint corresponds under equivalences to one whose right adjoint preserves colimits,
so does its right adjoint. -/
theorem CategoryTheory.Adjunction.preservesColimitsOfShape_of_square {A A' B B' J : Type*}
    [Category* A] [Category* A'] [Category* B] [Category* B'] [Category* J] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R') {E : A ⥤ A'} [E.IsEquivalence]
    {F : B ⥤ B'} [F.IsEquivalence] (e : L ⋙ F ≅ E ⋙ L') [PreservesColimitsOfShape J R'] :
    PreservesColimitsOfShape J R :=
  let i : E.asEquivalence.functor ⋙ L' ⋙ F.asEquivalence.inverse ≅ L :=
    Functor.isoWhiskerRight e.symm F.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft L F.asEquivalence.unitIso.symm
  preservesColimitsOfShape_of_natIso (((E.asEquivalence.toAdjunction.comp
    (adj'.comp F.asEquivalence.symm.toAdjunction)).ofNatIsoLeft i).rightAdjointUniq adj)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {A B : Type u} [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (hf : f.toRingHom.Smooth)

include hf

/-- **Pushforward of crystals** along a smooth map of affine schemes preserves coproducts. -/
theorem exists_adjunction_algHomPullback :
    ∃ (G : AlgSheaves (deRhamSpec k) B ⥤ AlgSheaves (deRhamSpec k) A)
      (_ : algHomPullback (deRhamSpec k) f ⊣ G),
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G := by
  have := quasicategory_dgAlgebra k
  let φ := (deRhamSpec k).map (CommAlgCat.ofHom f).op
  have hp := isModuleFamily_moduleFamilyProj k
  have hv := leftFibrations_dgPointsAlgebra ((deRhamSpec k).obj (op (CommAlgCat.of k A)))
  have := DerivedGeometry.quasicategory_of_leftFibrations hv
  have hz : leftFibrations (dgPointsMap φ) :=
    leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham _)
  have key := (Vanishing.hasCompactUnits_of_smooth (CommAlgCat.ofHom f) hf).exists_pushforward
    (fun _ _ v _ hc _ he => isCompactGenerator_unit_moduleFamily k v hc he)
    (hasPushouts_dgAlgebra k) hv hz
  have gen : ∀ w (hw : dgPointsMap φ ≫ dgPoints.algebra _ = w),
      ∃ (G : underlyingQCat (sheaves hp.family w) ⟶
          underlyingQCat (sheaves hp.family (dgPoints.algebra _)))
        (_ : InfinityCat.Adjunction (pullbackFunctor hp.family (dgPointsMap φ) hw) G),
        SSet.PreservesSmallColimits.{u} G.hom := by
    rintro _ rfl
    obtain ⟨-, G, adj, hG, -⟩ := key
    exact ⟨G, adj, hG⟩
  obtain ⟨G, adj, hG⟩ := gen _ (dgPointsMap_algebra φ)
  have (C : SSet.QCat.{u + 1}) : Quasicategory C.obj := C.property
  exact ⟨(hoFunctor.map G.hom).toFunctor, adj.homotopyCategoryAdjunction, fun J =>
    DiscreteDiagram.preservesCoproducts.{u, u + 1} G.hom (isCocomplete_qcoh _)
      (fun _ _ => (preservesSmallColimits_iff G.hom).1 hG _ fun _ => ‹Small.{u} _›) J⟩

/-- **Direct images along smooth maps** preserve coproducts. -/
theorem preservesCoproducts_directImage [Algebra.Smooth k A] [Algebra.Smooth k B]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (directImage f) := by
  obtain ⟨G, adj, hG⟩ := exists_adjunction_algHomPullback f hf
  exact (directImageAdjunction f).preservesColimitsOfShape_of_square adj
    (derivedPullbackCompCrystal f)

end SatakeTheory.CoarseFunctor.Joint

end
