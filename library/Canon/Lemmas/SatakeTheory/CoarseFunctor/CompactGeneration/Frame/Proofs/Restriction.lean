import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.LanglandsSpectral.CF.Proofs.JointlyConservative
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekLevels

/-!
# Restriction of crystals to the points of a prestack

A crystal on a prestack in groupoids has a restriction to the affine scheme of each point.  Along a
map of points the restrictions are inverse images of each other, and a crystal is zero if its
restrictions to points that reach every reduced point smooth locally are.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Frame.pointRestriction`: restriction to a point;
* `SatakeTheory.CoarseFunctor.Frame.areNaturallyEquivalent_pointRestriction`: maps of points;
* `SatakeTheory.CoarseFunctor.Frame.isZeroVertex_of_pointRestriction`: zero crystals.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat
open LanglandsStatement (schemeDeRham)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)
open DerivedGeometry.Prestack (QCoh underlyingPullback)

namespace SatakeTheory.CoarseFunctor.Frame

section Points

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {b c : X.obj} (m : b ⟶ c)
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj b)) ⟶ Y)
  (e' : (algSpec (CommRingCat.of k)).obj (op (X.p.obj c)) ⟶ Y') (f : Y' ⟶ Y)
  (hf : e' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map m).op ≫ e)

/-- The map of algebras of an identification of elements. -/
theorem val_eqToHom {C : Type*} [Category* C] {F : C ⥤ Type*} {p q : F.Elements} (h : p = q) :
    (eqToHom h : p ⟶ q).val = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

include hf

/-- Precomposition with a map of points, over the points of the schemes. -/
theorem mapElements_comp_sliceToScheme :
    NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1}) ⋙
        sliceToScheme X e =
      sliceToScheme X e' ⋙
        CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f) := by
  refine CategoryTheory.Functor.ext (fun z => Sigma.ext rfl (heq_of_eq ?_)) fun z w χ => ?_
  · change (algSpec _).map (X.p.map (m ≫ z.2.down)).op ≫ e =
      ((algSpec _).map (X.p.map (Y := z.1) z.2.down).op ≫ e') ≫ f
    rw [X.p.map_comp, op_comp, Functor.map_comp, Category.assoc, Category.assoc, hf]
  · refine CategoryOfElements.ext _ _ _ ?_
    refine Eq.trans ?_ (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) (val_eqToHom _)
      (CategoryOfElements.comp_val.trans (congrArg₂ (· ≫ ·) rfl (val_eqToHom _))))).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [IsIso e] [IsIso e']

/-- The maps out of a point over a point of its scheme, pulled back along a map of points. -/
theorem map_comp_sliceSection_comp :
    (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f) ⋙
        sliceSection X e) ⋙ sliceToScheme X e =
      (sliceSection X e' ⋙ NatTrans.mapElements
        (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})) ⋙
          sliceToScheme X e := by
  rw [Functor.assoc, sliceSection_comp, Functor.assoc, mapElements_comp_sliceToScheme m e e' f hf,
    ← Functor.assoc, sliceSection_comp, Functor.comp_id, Functor.id_comp]

/-- **Restriction to points along a map of points is inverse image**, for schemes identified with
those of the points. -/
theorem areNaturallyEquivalent_pointFunctor [CharZero k] :
    AreNaturallyEquivalent
      (underlyingPullback (deRhamMap (pointFunctor X e)) ≫
        underlyingPullback (schemeDeRhamPrestackMap f))
      (underlyingPullback (deRhamMap (pointFunctor X e'))) := by
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme X e
  let α := Functor.fullyFaithfulCancelRight (sliceToScheme X e)
    (eqToIso (map_comp_sliceSection_comp m e e' f hf))
  have hα (z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y').Elements) :
      (sliceToScheme X e).map (α.hom.app z) =
        eqToHom (Functor.congr_obj (map_comp_sliceSection_comp m e e' f hf) z) :=
    (Functor.map_preimage _ _).trans (eqToHom_app _ _)
  let F := BasedFunctor.comp (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f))
    (pointFunctor X e)
  have hF : deRhamMap F = schemeDeRhamPrestackMap f ≫ deRhamMap (pointFunctor X e) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext d x; rfl))
  refine ((congrArg underlyingPullback hF).trans (Prestack.underlyingPullback_comp _ _)) ▸
    LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced (F := F)
    (G := pointFunctor X e') (fun z _ => (CategoryOfElements.π (X.mapsFrom b)).map (α.hom.app z))
    (fun z _ => (congrArg Subtype.val (hα z)).trans (val_eqToHom _)) fun _ _ f => ?_
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (CategoryOfElements.π (X.mapsFrom b)).map
    (α.hom.naturality f)).trans (Functor.map_comp _ _ _))

end Points

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- Restriction of crystals to a point. -/
abbrev pointRestriction (b : X.obj) :
    (QCoh X.deRham : SSet.{u + 1}) ⟶ QCoh (schemeDeRham (pointSpec b)) :=
  underlyingPullback (deRhamMap (pointFunctor X (𝟙 (pointSpec b))))

variable {X} {b c : X.obj} (m : b ⟶ c)

/-- **Restriction along a map of points is inverse image.** -/
theorem areNaturallyEquivalent_pointRestriction :
    AreNaturallyEquivalent (pointRestriction X b ≫ underlyingPullback (pointMap m))
      (pointRestriction X c) :=
  areNaturallyEquivalent_pointFunctor m _ _ _ ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The restrictions of a crystal along a map of points. -/
theorem nonempty_iso_pointRestriction (K : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (hoObj ((underlyingPullback (pointMap m)).app _ ((pointRestriction X b).app _ K)) ≅
      hoObj ((pointRestriction X c).app _ K)) := by
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  obtain ⟨α⟩ := (areNaturallyEquivalent_pointRestriction m).nonempty_iso_hoFunctor
  exact ⟨α.app (hoObj K)⟩

/-- **A crystal is zero if its restrictions to points that reach every reduced point smooth locally
are.** -/
theorem isZeroVertex_of_pointRestriction {ι : Type (u + 1)} (a : ι → X.obj)
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {K : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : ∀ i, IsZeroVertex (QCoh (schemeDeRham (pointSpec (a i))) : SSet.{u + 1})
      ((pointRestriction X (a i)).app _ K)) :
    IsZeroVertex (QCoh X.deRham : SSet.{u + 1}) K := by
  have hS := fun W : Prestack k => Prestack.isStableCategory_qcoh W
  have := fun W : Prestack k => (hS W).quasicategory
  obtain ⟨z, hz⟩ := (hS X.deRham).exists_zero
  obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq ((isZero_hoObj hz).to_ (hoObj K))
  have he : InfinityCat.IsInvertibleEdge e := by
    refine LanglandsSpectral.isInvertibleEdge_of_forall_dmodPullback
      (fun i => pointFunctor X (𝟙 (pointSpec (a i)))) (fun x hx p => ?_) e fun i => ?_
    · obtain ⟨i, b, m, ⟨g⟩, hm, hp⟩ := ha x hx p
      obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec (a i)))
      let w : (X.mapsFrom (a i)).Elements := ⟨b, ULift.up g⟩
      let φ : (sliceSection X (𝟙 (pointSpec (a i)))).obj
          ((sliceToScheme X (𝟙 (pointSpec (a i)))).obj w) ⟶ w :=
        (sliceToScheme X (𝟙 (pointSpec (a i)))).preimage
          (eqToHom (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec (a i)))) _))
      exact ⟨i, (sliceToScheme X (𝟙 (pointSpec (a i)))).obj w, b, m,
        ⟨(CategoryOfElements.π (X.mapsFrom (a i))).map φ⟩, hm, hp⟩
    · have h₀ := isZero_hoObj (isZeroVertex_app_of_preservesSmallColimits
        (Prestack.preservesSmallColimits_underlyingPullback_field
          (deRhamMap (pointFunctor X (𝟙 (pointSpec (a i)))))) (hS _).exists_zero hz)
      have h₁ := isZero_hoObj (hK i)
      exact (isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_isIso_homMk _).2
        ⟨h₁.to_ _, h₀.eq_of_src _ _, h₁.eq_of_src _ _⟩)
  exact isZeroVertex_of_iso (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated)
    ((isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1 he))) hz

end SatakeTheory.CoarseFunctor.Frame

end
