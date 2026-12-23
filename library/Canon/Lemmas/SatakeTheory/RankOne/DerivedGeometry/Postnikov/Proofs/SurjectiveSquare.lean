import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.Proofs.LoopsLifts

/-!
# Affine prestacks are local along pullbacks along surjections

Over a field of characteristic zero, let a commutative square of connective dg algebras be a
pullback of sets with one leg of its cospan surjective.  Mapping spaces out of a semifree algebra
take it to a pullback along a Kan fibration, so affine prestacks, and all left fibrations with a
strongly initial point, are local along its resolved cone.

## Main results

* `DerivedGeometry.isPullback_mapsPostcomp_of_existsUnique`: the pullback of mapping spaces.
* `DerivedGeometry.isWeakEquivalence_precomp_surjectiveSquare`: dg algebras.
* `DerivedGeometry.Prestack.isLocalAlong_surjectiveSquare_spec`: affine prestacks.
* `DerivedGeometry.isLocalAlong_surjectiveSquare_of_isStronglyInitial`: corepresented left
  fibrations.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory InfinityCat HomotopicalAlgebra
  InfinityCat.LeftLocalization
open CommDGAlgCat (fibreProduct fibreFst fibreSnd fibreLift)
open SSet.modelCategoryQuillen

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] {A B C D : CommDGAlgCat.{u} k} {a : A ⟶ B} {b : A ⟶ C}
  {f : B ⟶ D} {g : C ⟶ D} (w : a ≫ f = b ≫ g)
  (hpb : ∀ x y, f.hom.toAlgHom x = g.hom.toAlgHom y →
    ∃! z, a.hom.toAlgHom z = x ∧ b.hom.toAlgHom z = y)

include w hpb in
/-- **Mapping spaces take pullback squares of algebras to pullbacks.** -/
theorem isPullback_mapsPostcomp_of_existsUnique (R : CommDGAlgCat.{u} k) :
    IsPullback (mapsPostcomp R a) (mapsPostcomp R b) (mapsPostcomp R f) (mapsPostcomp R g) := by
  let F := CommDGAlgCat.fibreLift (f := f) (g := g) a b w
  have hF : Function.Bijective F.hom.toAlgHom := by
    refine ⟨fun z z' e => ?_, fun p => ?_⟩
    · obtain ⟨z₀, -, hu⟩ := hpb (a.hom.toAlgHom z) (b.hom.toAlgHom z)
        (congrArg (fun h : A ⟶ D => h.hom.toAlgHom z) w)
      exact (hu z ⟨rfl, rfl⟩).trans (hu z' ⟨(congrArg (fibreFst f g).hom.toAlgHom e).symm,
        (congrArg (fibreSnd f g).hom.toAlgHom e).symm⟩).symm
    · obtain ⟨z, ⟨h₁, h₂⟩, -⟩ := hpb _ _ p.2
      exact ⟨z, CommDGAlgCat.fibre_ext h₁ h₂⟩
  have := isIso_of_bijective_toAlgHom F hF
  refine (isPullback_mapsPostcomp_fibre f g (R := R)).of_iso ((mapsFunctor R).mapIso (asIso F)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · refine (Category.comp_id _).trans (((Iso.eq_inv_comp _).2 ?_))
    exact (mapsPostcomp_comp F (fibreFst f g)).symm.trans (congrArg (mapsPostcomp R)
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))))
  · refine (Category.comp_id _).trans (((Iso.eq_inv_comp _).2 ?_))
    exact (mapsPostcomp_comp F (fibreSnd f g)).symm.trans (congrArg (mapsPostcomp R)
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))))

variable [CharZero k] (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥)
  (hC : ∀ i < 0, C.obj.deg i = ⊥) (hD : ∀ i < 0, D.obj.deg i = ⊥)
  (hsurj : Function.Surjective f.hom.toAlgHom)

include hpb hA hB hC hD hsurj in
/-- Restriction from the resolved square to its cospan is a weak equivalence of maps into the
arrows out of a semifree algebra. -/
theorem isWeakEquivalence_precomp_surjectiveSquare (R : (semifreeAlgebras k).Obj)
    (q : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ DGAlgebra k)
    (hq : nerveMap (shapeIncl.{u} WalkingCospan) ≫
      CoherentNerve.liftedDiagram.{u, u + 1}
        (resolvedFunctor (coneFunctor (PullbackCone.mk a b w))) = q) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (nerveMap (shapeIncl.{u} WalkingCospan)) hq
      (sliceEnd (algebraVertex R))) := by
  have := isThin_withInitial (J := WalkingCospan)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : Fibration (mapsPostcomp R.1 f) := fibration_mapsPostcomp f R.2 hsurj
  have := kanComplex_mapsUnderForms B R.2
  have := kanComplex_mapsUnderForms C R.2
  have := kanComplex_mapsUnderForms D R.2
  let p : ∀ B : CommDGAlgCat.{u} k, (semifreeResolution B) ⟶ B := resolutionProj
  exact CoherentNerve.isWeakEquivalence_cospan_precomp
    (resolvedFunctor (coneFunctor (PullbackCone.mk a b w))) (algebraVertex R) WithInitial.incl
    WithInitial.starInitial (isPullback_mapsPostcomp_of_existsUnique w hpb R.1)
    (α := mapsPostcomp R.1 (p B)) (β := mapsPostcomp R.1 (p C))
    (γ := mapsPostcomp R.1 (p D)) (ω := mapsPostcomp R.1 (p A))
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hB)
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hC)
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hD)
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hA)
    (eHomWhiskerLeft_resolutionMap_proj R f) (eHomWhiskerLeft_resolutionMap_proj R g)
    (by
      rw [WithInitial.starInitial.hom_ext
        (WithInitial.starInitial.to (WithInitial.incl.obj WalkingCospan.left))
        (WithInitial.homTo WalkingCospan.left)]
      exact (eHomWhiskerLeft_resolutionMap_proj R a).symm)
    (by
      rw [WithInitial.starInitial.hom_ext
        (WithInitial.starInitial.to (WithInitial.incl.obj WalkingCospan.right))
        (WithInitial.homTo WalkingCospan.right)]
      exact (eHomWhiskerLeft_resolutionMap_proj R b).symm)
    q hq

include hpb hA hB hC hD hsurj in
/-- **Affine prestacks are local along pullback squares along surjections.** -/
theorem Prestack.isLocalAlong_surjectiveSquare_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (P : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsLocalAlong (coneInclusion (PullbackCone.mk a b w)) (Prestack.Spec P).1 := by
  have := quasicategory_dgAlgebra k
  exact Prestack.isLocalAlong_spec_of_dg hT P (nerveMap (shapeIncl.{u} WalkingCospan))
    (CoherentNerve.liftedDiagram.{u, u + 1}
      (resolvedFunctor (coneFunctor (PullbackCone.mk a b w))))
    (fun R => isWeakEquivalence_precomp_surjectiveSquare w hpb hA hB hC hD hsurj R _ rfl) _ rfl

include hpb hA hB hC hD hsurj in
/-- **Corepresented left fibrations are local along pullback squares along surjections.** -/
theorem isLocalAlong_surjectiveSquare_of_isStronglyInitial
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    {v : W.left _⦋0⦌} (hv : IsStronglyInitial v) :
    SSet.IsLocalAlong (coneInclusion (PullbackCone.mk a b w)) W := by
  have := animatedAlgebras.quasicategory k
  exact SSet.IsLocalAlong.of_isStronglyInitial hW (Prestack.Spec _).2 hv
    (HomInitial.isStronglyInitial_identity _) (Prestack.Spec.proj_identityPoint (W.hom.app _ v))
    (Prestack.isLocalAlong_surjectiveSquare_spec w hpb hA hB hC hD hsurj hT _)

end SatakeTheory.RankOne.DerivedGeometry

end
