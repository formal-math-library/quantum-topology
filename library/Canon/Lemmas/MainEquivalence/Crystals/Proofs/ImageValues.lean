import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorFactors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues

/-!
# Values of crystals at images of points

A crystal on a prestack has a value at each point, a crystal on the affine scheme of the point.  The
values of an inverse image are those at the images, and a crystal whose inverse image comes from a
scheme has the values of the crystal there.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_chartRestriction_map_iso`: values along maps of points.
* `SatakeTheory.MainEquivalence.nonempty_chartRestriction_comp_iso`: values of inverse images.
* `SatakeTheory.MainEquivalence.nonempty_schemeValue_iso`: crystals that come from a scheme.
* `SatakeTheory.MainEquivalence.isZero_chartRestriction_of_zeroOver`: zero values.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W X Y : ClassicalPrestack k}

/-- The map of affine schemes of a map of points. -/
abbrev pointSpecMap {b c : X.obj} (f : b ⟶ c) : pointSpec c ⟶ pointSpec b :=
  (algSpec (CommRingCat.of k)).map (X.p.map f).op

/-- **Values along a map of points** are inverse images. -/
theorem nonempty_chartRestriction_map_iso {b c : X.obj} (f : b ⟶ c) :
    Nonempty (chartRestriction b ⋙ schemeInverse (pointSpecMap f) ≅ chartRestriction c) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh _) (Frame.areNaturallyEquivalent_pointFunctor f
      (𝟙 (pointSpec b)) (𝟙 (pointSpec c)) (pointSpecMap f)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).symm ≪≫ i⟩

/-- **Values of an inverse image** are those at the image. -/
theorem nonempty_chartRestriction_comp_iso (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (a : X.obj) : Nonempty (hoPull (deRhamMap F) ⋙ chartRestriction a ≅
      chartRestriction (X := Y) (F.obj a) ⋙
        schemeInverse ((algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj a)).op)) := by
  have := fun Z : Prestack k => (isStableCategory_qcoh Z).quasicategory
  let r : pointSpec a ⟶ pointSpec (X := Y) (F.obj a) :=
    (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj a)).op
  have hr : IsIso r := inferInstance
  let e : pointSpec (X := Y) (F.obj a) ⟶ pointSpec a := @inv _ _ _ _ r hr
  have h₁ := Frame.areNaturallyEquivalent_pointFunctor_comp F (𝟙 (pointSpec a)) e
    (@IsIso.hom_inv_id _ _ _ _ r hr)
  have h₂ := Frame.areNaturallyEquivalent_pointFunctor (𝟙 (F.obj a))
    (𝟙 (pointSpec (X := Y) (F.obj a))) e r ((@IsIso.inv_hom_id _ _ _ _ r hr).trans
      (by rw [Y.p.map_id]; exact ((algSpec (CommRingCat.of k)).map_id _).symm))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh _) (h₁.trans h₂.symm)
  exact ⟨eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _).symm ≪≫ i ≪≫
    eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)⟩

/-- Crystals with the same inverse image have the same values at the images of a point. -/
theorem nonempty_values_iso (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (w : W.obj)
    {J : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {K : StableHomotopy (isStableCategory_qcoh Y.deRham)}
    (i : (hoPull (deRhamMap F)).obj J ≅ (hoPull (deRhamMap G)).obj K)
    (e : pointSpec (X := X) (F.obj w) ⟶ pointSpec (X := Y) (G.obj w))
    (he : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj w)).op ≫ e =
      (algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj w)).op) :
    Nonempty ((chartRestriction (X := X) (F.obj w)).obj J ≅
      (schemeInverse e).obj ((chartRestriction (X := Y) (G.obj w)).obj K)) := by
  obtain ⟨a⟩ := nonempty_chartRestriction_comp_iso F w
  obtain ⟨b⟩ := nonempty_chartRestriction_comp_iso G w
  let r := schemeInverse ((algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj w)).op)
  have : r.IsEquivalence := Joint.isEquivalence_inverse _
  refine ⟨r.preimageIso ((a.app J).symm ≪≫ (chartRestriction w).mapIso i ≪≫ b.app K ≪≫
    eqToIso ?_)⟩
  exact (congrArg (fun q => (schemeInverse q).obj _) he.symm).trans
    (Functor.congr_obj (schemeInverse_comp _ _) _)

/-- The inverse image of the value at a point of a scheme. -/
theorem schemeInverse_chartRestriction {S S' S'' : Over (Spec (CommRingCat.of k))}
    {C : CommAlgCat.{u} k} (e : S'' ⟶ (algSpec (CommRingCat.of k)).obj (op C))
    (o : (algSpec (CommRingCat.of k)).obj (op C) ⟶ S) (f : S ⟶ S') (K : SchemeCrystals S') :
    (schemeInverse e).obj ((chartRestriction (Frame.schemePoint o)).obj ((schemeInverse f).obj K)) =
      (schemeInverse (e ≫ o ≫ f)).obj K :=
  have h : chartRestriction (Frame.schemePoint o) = schemeInverse o :=
    congrArg (StableHomotopy.map _ _) (Frame.pointRestriction_schemePoint o)
  (congrArg (schemeInverse e).obj ((Functor.congr_obj h _).trans
    (Functor.congr_obj (schemeInverse_comp o f) K).symm)).trans
      (Functor.congr_obj (schemeInverse_comp e (o ≫ f)) K).symm

/-- **A crystal whose inverse image comes from a crystal on a scheme** has the values of the
latter. -/
theorem nonempty_schemeValue_iso {S S' : Over (Spec (CommRingCat.of k))}
    (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ (ofFunctor ((Scheme.schemePoints (.of k)).obj S)).toBasedCategory)
    (f : S ⟶ S') (w : W.obj) {J : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {K : SchemeCrystals S'}
    (i : (hoPull (deRhamMap F)).obj J ≅ (hoPull (deRhamMap G)).obj ((schemeInverse f).obj K))
    (e : pointSpec (X := X) (F.obj w) ⟶
      pointSpec (X := ofFunctor ((Scheme.schemePoints (.of k)).obj S)) (G.obj w))
    (he : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj w)).op ≫ e =
      (algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj w)).op)
    {g : pointSpec (X := X) (F.obj w) ⟶ S'} (hg : e ≫ (G.obj w).2 ≫ f = g) :
    Nonempty ((chartRestriction (X := X) (F.obj w)).obj J ≅ (schemeInverse g).obj K) := by
  obtain ⟨j⟩ := nonempty_values_iso F G w i e he
  subst hg
  exact ⟨j ≪≫ eqToIso (schemeInverse_chartRestriction e (G.obj w).2 f K)⟩

/-- A crystal with zero values at the points under a point is zero there. -/
theorem isZero_chartRestriction_of_zeroOver {S : Set X.obj} {M : OneLabel.Crystals X}
    (h : OneLabel.ZeroOver S M) {a : X.obj} (ha : ∀ b, (a ⟶ b) → b ∈ S) :
    IsZero ((chartRestriction a).obj M) := by
  refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n =>
    (OneLabel.homologyVanishes_crystalPullback_iff (X.pointFunctor (𝟙 (pointSpec a))) M y n).2
      (h _ ?_ n)
  exact Set.mem_of_eq_of_mem
    (LanglandsTheory.classicalPointAt_dgPointsMap (X.pointFunctor (𝟙 (pointSpec a))) y)
    (ha _ ((X.sliceSection (𝟙 (pointSpec a))).obj (classicalPointAt y)).2.down)

end SatakeTheory.MainEquivalence

end
