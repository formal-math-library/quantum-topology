import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.SatakeTheory.PointFibre.Functions

/-!
# The charts of the discs around a constant rational point

A uniformiser at a rational point gives, for punctured disc data with all points equal to the
constant point and none punctured, the charts `Spec R⟦T⟧` of the disc and `Spec R((T))` of the
disc punctured at the point.  They commute with the inclusions and with changes of parameters.

## Main definitions

* `SatakeTheory.PointFibre.discChart`, `SatakeTheory.PointFibre.puncturedChart`: the charts.

## Main results

* `SatakeTheory.PointFibre.puncturedChart_puncture`: the charts commute with the inclusions.
* `SatakeTheory.PointFibre.discChart_naturality`, `SatakeTheory.PointFibre.puncturedChart_naturality`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X} [Unique {p // p ∈ D.points}]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (hx : pointTuple D default = constantPoint x D.algebra) (hD : D.punctured = ∅)

/-- The functions on the disc as power series in the uniformiser. -/
def functionsEquiv : functionsFunctor.obj D ≃ₐ[k] (D.algebra : Type u)⟦X⟧ :=
  (exists_functionsEquiv D ht hx hD).choose

/-- The ideal of the point goes to that of the variable. -/
theorem map_discKer_functionsEquiv :
    (discKer (pointTuple D) 0).map
        ((functionsEquiv ht hx hD).toAlgHom.comp (restrictFunctions D)) =
      Ideal.span {PowerSeries.X} := by
  have h := (exists_functionsEquiv D ht hx hD).choose_spec.2.2 default
  rwa [pointDiscIdeal_eq_discKer_of_unique] at h

/-- The functions on the punctured disc as Laurent series in the uniformiser. -/
def puncturedFunctionsEquiv :
    functionsFunctor.obj (allPunctured D) ≃ₐ[k] (D.algebra : Type u)⸨X⸩ :=
  (exists_puncturedFunctionsEquiv hD (functionsEquiv ht hx hD)
    (map_discKer_functionsEquiv ht hx hD)).choose

/-- Restriction to the punctured disc is the inclusion of the power series. -/
theorem puncturedFunctionsEquiv_comp_puncture :
    (puncturedFunctionsEquiv ht hx hD).toAlgHom.comp (functionsFunctor.map (puncture D)).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k D.algebra).comp
        (functionsEquiv ht hx hD).toAlgHom :=
  AlgHom.ext (exists_puncturedFunctionsEquiv hD (functionsEquiv ht hx hD)
    (map_discKer_functionsEquiv ht hx hD)).choose_spec

/-- The chart of the disc. -/
def discChart : discOver k D.algebra ⟶ testScheme (functionsFunctor.obj D) :=
  algHomEquivSpec (functionsEquiv ht hx hD).toAlgHom

/-- The chart of the punctured disc. -/
def puncturedChart :
    puncturedDiscOver k D.algebra ⟶ testScheme (functionsFunctor.obj (allPunctured D)) :=
  algHomEquivSpec (puncturedFunctionsEquiv ht hx hD).toAlgHom

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The map of spectra of an isomorphism of algebras is an isomorphism. -/
theorem isIso_algHomEquivSpec {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (e : A ≃ₐ[k] B) : IsIso (algHomEquivSpec e.toAlgHom) :=
  ⟨algHomEquivSpec e.symm.toAlgHom,
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext fun a => e.apply_symm_apply a)).trans algHomEquivSpec_id),
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext fun a => e.symm_apply_apply a)).trans algHomEquivSpec_id)⟩

instance : IsIso (discChart ht hx hD) :=
  isIso_algHomEquivSpec (functionsEquiv ht hx hD)

instance : IsIso (puncturedChart ht hx hD) :=
  isIso_algHomEquivSpec (puncturedFunctionsEquiv ht hx hD)

/-- The chart lies over the product by the expansion in the uniformiser. -/
theorem discChart_toDisc :
    discChart ht hx hD ≫ toDisc (isDiscInclusion_discInclusion (pointTuple D)) ≫
      discTupleOverι (discInclusion (pointTuple D)) = discMapOver ht D.algebra :=
  (exists_functionsEquiv D ht hx hD).choose_spec.1

/-- The charts commute with the inclusions of the punctured discs. -/
theorem puncturedChart_puncture :
    puncturedChart ht hx hD ≫ testHom (functionsFunctor.map (puncture D)) =
      puncturedDiscInclusion k D.algebra ≫ discChart ht hx hD :=
  (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (puncturedFunctionsEquiv_comp_puncture ht hx hD)).trans
      (algHomEquivSpec_comp _ _))

variable {E : PuncturedDiscData X} [Unique {p // p ∈ E.points}]
  (hx' : pointTuple E default = constantPoint x E.algebra) (hE : E.punctured = ∅)

/-- Change of parameters of the disc changes the coefficients. -/
theorem functionsEquiv_comp (f : D ⟶ E) :
    (functionsEquiv ht hx' hE).toAlgHom.comp (functionsFunctor.map f).hom =
      (PowerSeries.mapAlgHom f.map.hom).comp (functionsEquiv ht hx hD).toAlgHom :=
  functionsEquiv_naturality ht hx hD f _ _ (discChart_toDisc ht hx hD)
    (map_discKer_functionsEquiv ht hx hD) (discChart_toDisc ht hx' hE)

/-- The charts of discs are natural in the parameters. -/
theorem discChart_naturality (f : D ⟶ E) :
    discChart ht hx' hE ≫ testHom (functionsFunctor.map f) =
      discOverMap f.map ≫ discChart ht hx hD :=
  (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (functionsEquiv_comp ht hx hD hx' hE f)).trans
      (algHomEquivSpec_comp _ _))

/-- The charts of punctured discs are natural in the parameters. -/
theorem puncturedChart_naturality (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E)
    (hf : f'.map = f.map) :
    puncturedChart ht hx' hE ≫ testHom (functionsFunctor.map f') =
      puncturedDiscOverMap f.map ≫ puncturedChart ht hx hD := by
  refine (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec ?_).trans (algHomEquivSpec_comp _ _))
  let e := puncturedFunctionsEquiv ht hx hD
  suffices h : ((puncturedFunctionsEquiv ht hx' hE).toAlgHom.comp
      (functionsFunctor.map f').hom).comp e.symm.toAlgHom =
        LaurentSeries.mapCoeffAlgHom f.map.hom by
    exact AlgHom.ext fun a => (congrArg _ (e.symm_apply_apply a).symm).trans
      (DFunLike.congr_fun h (e a))
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (PowerSeries.X : (D.algebra : Type u)⟦X⟧)) (RingHom.ext fun s => ?_))
  obtain ⟨a, rfl⟩ := (functionsEquiv ht hx hD).surjective s
  have h1 := DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture ht hx hD) a
  have h2 := DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture ht hx' hE)
    ((functionsFunctor.map f).hom a)
  have h3 := DFunLike.congr_fun (functionsEquiv_comp ht hx hD hx' hE f) a
  have h4 := DFunLike.congr_fun (ofPowerSeriesAlgHom_mapAlgHom k f.map)
    (functionsEquiv ht hx hD a)
  have hsq : puncture D ≫ f' = f ≫ puncture E :=
    PuncturedDiscData.Hom.ext ((congrArg (_ ≫ ·) hf).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have h5 : (functionsFunctor.map f').hom ((functionsFunctor.map (puncture D)).hom a) =
      (functionsFunctor.map (puncture E)).hom ((functionsFunctor.map f).hom a) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((functionsFunctor.map_comp _ _).symm.trans
      ((congrArg functionsFunctor.map hsq).trans (functionsFunctor.map_comp _ _)))) a
  show puncturedFunctionsEquiv ht hx' hE ((functionsFunctor.map f').hom (e.symm
      (LaurentSeries.ofPowerSeriesAlgHom k D.algebra (functionsEquiv ht hx hD a)))) =
    LaurentSeries.mapCoeffAlgHom f.map.hom
      (LaurentSeries.ofPowerSeriesAlgHom k D.algebra (functionsEquiv ht hx hD a))
  refine (congrArg (fun b => puncturedFunctionsEquiv ht hx' hE ((functionsFunctor.map f').hom b))
    ((congrArg e.symm h1.symm).trans (e.symm_apply_apply _))).trans ?_
  refine ((congrArg _ h5).trans (h2.trans ?_)).trans h4.symm
  exact congrArg (LaurentSeries.ofPowerSeriesAlgHom k E.algebra) h3

end SatakeTheory.PointFibre

end
