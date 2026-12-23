import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SpectrumPoints
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals

/-!
# Values of crystals on the points of an algebra

A point of a prestack gives a map from the points of its algebra, and one from the points of the
spectrum.  The pullbacks of a crystal along both maps agree.

## Main definition and results

* `SatakeTheory.MainEquivalence.toSpec`: the points of an algebra are points of its spectrum.
* `SatakeTheory.MainEquivalence.nonempty_pointsTo_comp_natTrans`: maps from the points of an algebra.
* `SatakeTheory.MainEquivalence.nonempty_colourPullback_pointsTo_iso`: the two pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap pointSpec)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)
open SatakeTheory.OneLabel (Crystals)

namespace SatakeTheory.MainEquivalence

/-- **Maps from the points of the algebra of a point** `a` depend only on their values at the
identity: a map with the value `q a` there is the map of `a`, followed by `q`. -/
theorem nonempty_pointsTo_comp_natTrans {k : Type u} [CommRing k] {Z T : ClassicalPrestack k}
    (q : Z.toBasedCategory ⥤ᵇ T.toBasedCategory) {a : Z.obj}
    (F : (ofFunctor (coyoneda.obj (op (Z.p.obj a)))).toBasedCategory ⥤ᵇ T.toBasedCategory)
    {m : q.obj a ⟶ F.obj ⟨Z.p.obj a, 𝟙 _⟩} (hm : T.p.IsHomLift (𝟙 (Z.p.obj a)) m) :
    Nonempty ((pointsTo a).comp q ⟶ F) := by
  let e : (coyoneda.obj (op (Z.p.obj a))).Elements := ⟨_, 𝟙 _⟩
  have ha : Z.p.IsHomLift (𝟙 (Z.p.obj a)) (pointLiftHom a e) :=
    (Z.exists_lift a e.2).choose_spec.choose_spec
  have ha' : T.p.IsHomLift (𝟙 (Z.p.obj a)) (q.map (pointLiftHom a e)) := (q.isHomLift_iff _ _).2 ha
  have := T.isStronglyCocartesian_of_isHomLift (𝟙 (Z.p.obj a)) (q.map (pointLiftHom a e))
  let α := Functor.IsCocartesian.map T.p (𝟙 (Z.p.obj a)) (q.map (pointLiftHom a e)) m
  have hα : T.p.IsHomLift (𝟙 (Z.p.obj a)) α :=
    Functor.IsCocartesian.map_isHomLift T.p (𝟙 (Z.p.obj a)) _ _
  let α' : ((pointsTo a).comp q).obj e ⟶ F.obj e := α
  have : T.p.IsHomLift (𝟙 ((ofFunctor (coyoneda.obj (op (Z.p.obj a)))).p.obj e)) α' := hα
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (Z.p.obj a)))) _ F α'

variable {k : Type u} [Field k]

/-- The points of an algebra, as points of its spectrum. -/
abbrev toSpec (A : CommAlgCat.{u} k) : (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ
    (ofFunctor ((Scheme.schemePoints (.of k)).obj
      ((algSpec (.of k)).obj (op A)))).toBasedCategory :=
  ofFunctorMap (toSpectrumPoints A)

private theorem exists_eq_eqToHom {R S : CommAlgCat.{u} k} {f : R ⟶ S}
    (h : (⟨S, (algSpec (.of k)).map f.op ≫ 𝟙 _⟩ :
      ((Scheme.schemePoints (.of k)).obj ((algSpec (.of k)).obj (op R))).Elements) =
        ⟨R, 𝟙 ((algSpec (.of k)).obj (op R))⟩) : ∃ e : S = R, f = eqToHom e.symm := by
  obtain ⟨e, h⟩ := Sigma.mk.inj h
  subst e
  exact ⟨rfl, Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
    ((Category.comp_id _).symm.trans ((eq_of_heq h).trans
      ((algSpec (CommRingCat.of k)).map_id _).symm)))⟩

variable [CharZero k] {X : ClassicalPrestack k} (c : X.obj)

/-- **The value of a crystal at a point**, as a sheaf on the points of its algebra. -/
theorem nonempty_colourPullback_pointsTo_iso (J : Crystals X) :
    Nonempty ((colourPullback (deRhamMap (pointsTo c))).obj ((toSheafColours _).obj J) ≅
      (toSheafColours _).obj ((OneLabel.crystalPullback (toSpec (X.p.obj c))).obj
        ((chartRestriction c).obj J))) := by
  let s := (X.sliceSection (𝟙 (pointSpec c))).obj ((toSpec (X.p.obj c)).obj ⟨_, 𝟙 _⟩)
  obtain ⟨e, he⟩ := exists_eq_eqToHom ((CategoryTheory.Functor.congr_obj
    (X.sliceSection_comp (𝟙 (pointSpec c))) _).trans (congrArg (Sigma.mk _)
      ((coyonedaEquiv (F := (Scheme.schemePoints (.of k)).obj (pointSpec c))).apply_symm_apply _)))
  obtain ⟨α⟩ := nonempty_pointsTo_comp_natTrans (BasedFunctor.id X.toBasedCategory)
    ((toSpec (X.p.obj c)).comp (X.pointFunctor (𝟙 (pointSpec c))))
      (isHomLift_id_of_map_eq (y := s.1) s.2.down rfl e he)
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  exact ⟨i.app _ ≪≫ ((toSheafColoursIso (deRhamMap ((toSpec (X.p.obj c)).comp
    (X.pointFunctor (𝟙 (pointSpec c)))))).app J).symm ≪≫ (toSheafColours _).mapIso
      (eqToIso (Functor.congr_obj (OneLabel.crystalPullback_comp _ _) J))⟩

end SatakeTheory.MainEquivalence

end
