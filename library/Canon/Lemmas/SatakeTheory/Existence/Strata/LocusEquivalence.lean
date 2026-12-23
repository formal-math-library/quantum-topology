import Canon.Lemmas.SatakeTheory.DisjointAction.SubprestackTransport
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci

/-!
# Equivalences onto the part of a de Rham prestack over a locus

Let a set of points of a prestack in groupoids contain the targets of maps out of it.  The de Rham
prestack of the sub-prestack on these points is the part of the de Rham prestack over them, so a
morphism that is an equivalence onto the sub-prestack gives one of de Rham prestacks onto this part.

## Main results

* `SatakeTheory.exists_iso_deRham_restrictPoints`: the de Rham prestack of a sub-prestack.
* `SatakeTheory.exists_isPointwiseEquivalence_subprestack`: the equivalences.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry

noncomputable section

namespace SatakeTheory

open DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open DerivedGeometry.Prestack hiding deRhamMap evaluation

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {S : Set W.obj}
  (hP : ∀ {a b : W.obj}, (a ⟶ b) → a ∈ S → b ∈ S)
  (hS : ∀ a b, SSet.Edge a b → a ∈ deRhamSet W S → b ∈ deRhamSet W S)

/-- **The de Rham prestack of a sub-prestack** is the part of the de Rham prestack over its
points. -/
theorem exists_iso_deRham_restrictPoints :
    ∃ e : deRham (restrictPoints W (· ∈ S) hP) ≅ subprestack (deRham W) hS,
      e.hom ≫ subprestackMap _ hS = deRhamMap (restrictPointsι W (· ∈ S) hP) := by
  let ι := restrictPointsι W (· ∈ S) hP
  have sq := isPullback_deRhamPoints ι
  have : Mono (Hom.points (deRhamMap ι)) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) sq
      (mono_pointsMap_restrictPointsι (X := W) (P := (· ∈ S)) (hP := hP))
  obtain ⟨e, he⟩ := DisjointAction.exists_iso_of_range_eq (Hom.points (deRhamMap ι))
    (InfinityCat.fullSubcomplex (deRham W).points (deRhamSet W S)).ι (by
      refine Eq.trans ?_ (Subfunctor.range_ι (InfinityCat.fullSubcomplex _ (deRhamSet W S))).symm
      refine le_antisymm (InfinityCat.range_le_fullSubcomplex _ fun z =>
        (nerveEquiv ((deRhamPoints _).app _ z)).property) fun n x hx => ?_
      obtain ⟨w, hw⟩ : (deRhamPoints W).app n x ∈ (Subcomplex.range (pointsMap ι)).obj n := by
        refine (range_pointsMap_restrictPointsι (X := W) (P := (· ∈ S)) (hP := hP)).ge n fun v => ?_
        rw [← NatTrans.naturality_apply (deRhamPoints W) v.op x]
        exact hx v
      obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj n)) w x hw
      exact ⟨z, hz⟩)
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk e ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext he)⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (deRham W).proj) he).trans
    (Hom.points_proj (deRhamMap ι)))

variable {hP} {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hG : ∀ z, G.obj z ∈ S) (hE : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (restrictPointsLift (hP := hP) G hG) R)).IsEquivalence)
  {U V : Prestack k} (s : V ≅ deRham Z) (t : U ≅ deRham W)

include hE in
/-- **Equivalences onto a sub-prestack** are equivalences onto the part over its points. -/
theorem exists_isPointwiseEquivalence_subprestack :
    ∃ w : V ⟶ subprestack U (subprestack.preimage_closed hS t.hom), IsPointwiseEquivalence w ∧
      w ≫ subprestackMap U (subprestack.preimage_closed hS t.hom) =
        s.hom ≫ deRhamMap G ≫ t.inv := by
  have hiso : ∀ {A B : Prestack k} (e : A ≅ B),
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points e.hom) := fun {A B} e =>
    have : IsIso (Hom.points e.hom) := ((ObjectProperty.ι _ ⋙ Over.forget _).mapIso e).isIso_hom
    MorphismProperty.rlp_of_isIso _ _
  obtain ⟨e, he⟩ := exists_iso_deRham_restrictPoints hP hS
  let T := restrictPointsLift (hP := hP) G hG
  have hw : (s.hom ≫ deRhamMap T ≫ e.hom) ≫ subprestackMap _ hS =
      (s.hom ≫ deRhamMap G ≫ t.inv) ≫ t.hom := by
    have h : deRhamMap T ≫ deRhamMap (restrictPointsι W (· ∈ S) hP) = deRhamMap G :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
    simp only [Category.assoc, he, h, Iso.inv_hom_id, Category.comp_id]
  have sq := subprestack.isPullback_map hS t.hom
  let w : V ⟶ subprestack U (subprestack.preimage_closed hS t.hom) :=
    ObjectProperty.homMk (Over.homMk (sq.lift _ _ (fibreProduct.left_congr hw)) (by
      refine Eq.trans ?_ (Over.w (s.hom ≫ deRhamMap G ≫ t.inv).hom)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.proj) (sq.lift_snd _ _ _))))
  refine ⟨w, ?_, ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ _))⟩
  refine (isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isPullback sq.flip (hiso t))).of_comp_right ?_
  rw [show w ≫ subprestack.map hS t.hom _ _ = s.hom ≫ deRhamMap T ≫ e.hom from
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ _))]
  exact (isPointwiseEquivalence_of_rlp (hiso s)).comp
    (IsPointwiseEquivalence.comp (isWeakEquivalence_fibre_deRhamMap T hE)
      (isPointwiseEquivalence_of_rlp (hiso e)))

end SatakeTheory

end
