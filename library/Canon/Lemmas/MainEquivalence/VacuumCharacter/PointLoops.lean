import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.Lemmas.MainEquivalence.Uniformisation.TransitionLoop
import Canon.Lemmas.MainEquivalence.VacuumCharacter.PointCharts

/-!
# Transition functions and loops at a point

A bundle on a curve times an affine scheme with sections on two charts, of which only the second
contains a rational point, has a section on the disc at this point. A group-valued function on the
second chart off the point changes the transition of the bundle, and gives a loop at the point. The
new bundle is the old one changed by the loop.

## Main definitions and results

* `BunUnipotent.PointParameter.disc`: the disc in the second chart.
* `BunUnipotent.PunctureAlgebra`: the functions on the second chart off the point.
* `BunUnipotent.PunctureAlgebra.exists_mapOver_move`: the bundle changed by a loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands AlgebraicGeometry.SplitTorus AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.IsUniformizerAt BeilinsonDrinfeldGrassmannian
open scoped MonObj TensorProduct

namespace BunUnipotent

open Cospan

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C} {t : C.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {R₀ R₁ R : CommAlgCat.{u} k}

/-- The charts of the product with an affine scheme, for both orders of the factors. -/
theorem comm_chartIncl (c₁ : affineBase R₁ ⟶ C) (A : CommAlgCat.{u} k) :
    algHomEquivSpec (Algebra.TensorProduct.comm k R₁ A).toAlgHom ≫ chartIncl c₁ A =
      BeilinsonDrinfeld.chartMap A c₁
        (Algebra.TensorProduct.includeRight : R₁ →ₐ[k] A ⊗[k] R₁) := by
  have e₀ : (Algebra.TensorProduct.comm k R₁ A).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeRight := AlgHom.ext fun x ↦ by simp
  have e₁ : (Algebra.TensorProduct.comm k R₁ A).toAlgHom.comp Algebra.TensorProduct.includeRight =
      IsScalarTower.toAlgHom k A (A ⊗[k] R₁) := AlgHom.ext fun x ↦ by simp
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chartIncl_fst c₁ A)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ c₁) ?_) (lift_fst _ _).symm)
    exact (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec e₀)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chartIncl_snd c₁ A)).trans ?_)
    exact ((algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec e₁)).trans
      (lift_snd _ _).symm

namespace PointParameter

variable {c₀ : affineBase R₀ ⟶ C} {c₁ : affineBase R₁ ⟶ C} (q : PointParameter ht c₀ c₁)
  (A : CommAlgCat.{u} k)

/-- The expansion at the point of functions on the second chart times `Spec A`. -/
def series : (chartFunctor R₁).obj A ⟶ .of k (PowerSeries A) :=
  CommAlgCat.ofHom ((expansionWith q.expansion A).comp
    (Algebra.TensorProduct.comm k R₁ A).toAlgHom)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

/-- The disc in the second chart times `Spec A`. -/
def disc : (pointCover ht).disc.obj (op A) ⟶ affineBase ((chartFunctor R₁).obj A) :=
  affineMap (q.series A)

/-- The disc lies over the disc at the point. -/
theorem disc_chartIncl : q.disc A ≫ chartIncl c₁ A = (pointCover ht).discMap.app (op A) := by
  refine Eq.trans ?_ (algHomEquivSpec_expansionWith_comp ht q.discMap_eq A)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (comm_chartIncl c₁ A))
  exact (congrArg (· ≫ chartIncl c₁ A) (algHomEquivSpec_comp _ _)).trans (Category.assoc _ _ _)

variable {A} in
/-- The disc in the second chart is natural in the algebra. -/
theorem disc_chartFunctor {B : CommAlgCat.{u} k} (f : A ⟶ B) :
    q.disc B ≫ affineMap ((chartFunctor R₁).map f) =
      (pointCover ht).disc.map f.op ≫ q.disc A := by
  have e : (chartFunctor R₁).map f ≫ q.series B =
      q.series A ≫ CommAlgCat.ofHom (PowerSeries.mapAlgHom f.hom) := by
    refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_)
      (AlgHom.ext fun a => ?_))
    · show expansionWith q.expansion B (f 1 ⊗ₜ r) =
        PowerSeries.mapAlgHom f.hom (expansionWith q.expansion A (1 ⊗ₜ r))
      simp only [expansionWith, map_one, Algebra.TensorProduct.lift_tmul, one_mul]
      exact PowerSeries.ext fun n => (f.hom.commutes _).symm
    · show expansionWith q.expansion B (f a ⊗ₜ 1) =
        PowerSeries.mapAlgHom f.hom (expansionWith q.expansion A (a ⊗ₜ 1))
      simp only [expansionWith, map_one, Algebra.TensorProduct.lift_tmul, mul_one]
      exact (PowerSeries.map_C f.hom.toRingHom a).symm
  exact (affineMap_comp _ _).symm.trans ((congrArg affineMap e).trans (affineMap_comp _ _))

end PointParameter

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] {M : Type u} [AddCommGroup M]
  {F : SchemeTorsor (scheme k M) C} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts M C F R₀ R₁ R a₀ a₁) (q : PointParameter ht c.chart₀ c.chart₁)
  (A : CommAlgCat.{u} k)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
include q in
/-- The uniformiser is invertible on the overlap. -/
theorem TwoCharts.isUnit_parameter : IsUnit (a₁ q.parameter) := by
  by_contra h
  obtain ⟨m, hm, hm'⟩ := exists_max_ideal_of_mem_nonunits h
  let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  refine q.ne_point ((affineMap a₀).left p) ?_
  refine Eq.trans (congrArg (fun f => f.left p) c.isPullback.w) ?_
  exact (q.eq_point_iff _).2 hm'

/-- The second chart without the point, times `Spec A`: the algebra of functions there. -/
structure PunctureAlgebra where
  /-- The functions on the second chart off the point. -/
  algebra : CommAlgCat.{u} k
  /-- The constants. -/
  const : A ⟶ algebra
  /-- The uniformiser. -/
  parameter : algebraˣ
  /-- Restriction to the overlap of the two charts. -/
  restrict : algebra ⟶ (chartFunctor R).obj A
  /-- The Laurent series at the point. -/
  laurent : algebra ⟶ .of k (LaurentSeries A)
  const_restrict : const ≫ restrict = chartRight R A
  restrict_parameter : restrict parameter.1 = (a₁ q.parameter ⊗ₜ 1 : R ⊗[k] A)
  laurent_const (a) : laurent (const a) = HahnSeries.C a
  laurent_parameter : laurent parameter.1 = HahnSeries.single (1 : ℤ) (1 : A)
  /-- The inclusion into the second chart. -/
  toChart : affineBase algebra ⟶ (c.frame A).piece₁
  /-- The first chart lies off the point. -/
  off₀ : (c.frame A).piece₀ ⟶ (pointCover ht).off.obj (op A)
  /-- The second chart without the point lies off the point. -/
  off₁ : affineBase algebra ⟶ (pointCover ht).off.obj (op A)
  off₀_offMap : off₀ ≫ (pointCover ht).offMap.app (op A) = (c.frame A).incl₀
  off₁_offMap : off₁ ≫ (pointCover ht).offMap.app (op A) = toChart ≫ (c.frame A).incl₁
  isOpenPair : IsOpenPair off₀ off₁
  isPullback : IsPullback (c.frame A).res₀ (affineMap restrict) off₀ off₁
  restrict_toChart : affineMap restrict ≫ toChart = (c.frame A).res₁
  laurent_toChart : affineMap laurent ≫ toChart = (pointCover ht).toDisc.app (op A) ≫ q.disc A
  laurent_off₁ : affineMap laurent ≫ off₁ = (pointCover ht).toOff.app (op A)

/-- The second chart without the point is affine. -/
theorem nonempty_punctureAlgebra : Nonempty (PunctureAlgebra c q A) := by
  have h₀ : IsOpenImmersion c.chart₀.left := c.isOpenPair.left
  have h₁ : IsOpenImmersion c.chart₁.left := c.isOpenPair.right
  have hx : ratPointImage x ∈ Set.range c.chart₁.left :=
    (c.isOpenPair.covers (ratPointImage x)).resolve_left fun ⟨p, hp⟩ => q.ne_point p hp
  let f : A ⊗[k] R₁ := (1 : A) ⊗ₜ[k] q.parameter
  let S : CommAlgCat.{u} k := .of k (Localization.Away f)
  let loc : CommAlgCat.of k (A ⊗[k] R₁) ⟶ S :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (A ⊗[k] R₁) (Localization.Away f))
  let κ : (chartFunctor R₁).obj A ⟶ .of k (A ⊗[k] R₁) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.comm k R₁ A).toAlgHom
  let off := (pointCover ht).offMap.app (op A)
  have hoff : IsOpenImmersion off.left :=
    inferInstanceAs (IsOpenImmersion (punctureAt x ((algSpec (.of k)).obj (op A))).ι)
  have hmono : Mono off := Over.mono_of_mono_left off
  have hκ : IsIso (affineMap κ) := by
    have : IsIso κ := ⟨CommAlgCat.ofHom (Algebra.TensorProduct.comm k A R₁).toAlgHom,
      CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TensorProduct.comm_comm ..),
      CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TensorProduct.comm_comm ..)⟩
    infer_instance
  obtain ⟨iO, hD'⟩ : ∃ iO : affineBase S ⟶ (pointCover ht).off.obj (op A),
      IsPullback (affineMap (κ ≫ loc)) iO (chartIncl c.chart₁ A) off := by
    obtain ⟨iO, hD, -⟩ := exists_isPullback_chartMap h₁ hx q.eq_point_iff A
    refine ⟨iO, ?_⟩
    have := hD.paste_horiz (IsPullback.of_horiz_isIso (fst := affineMap κ) (g := 𝟙 _)
      ⟨(comm_chartIncl c.chart₁ A).trans (Category.comp_id _).symm⟩)
    rw [Category.comp_id] at this
    rw [affineMap_comp]
    exact this
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : (c.frame A).piece₀ ⟶ (pointCover ht).off.obj (op A),
      j₀ ≫ off = (c.frame A).incl₀ := by
    have hr : Set.range (c.frame A).incl₀.left ⊆ Set.range off.left := by
      rintro _ ⟨p, rfl⟩
      have e := congrArg (fun f => f.left p) (chartIncl_fst c.chart₀ A)
      exact (Scheme.Opens.range_ι _).ge fun h =>
        q.ne_point ((affineMap (chartLeft R₀ A)).left p) (e.symm.trans h)
    have e := IsOpenImmersion.lift_fac off.left _ hr
    exact ⟨Over.homMk (IsOpenImmersion.lift off.left _ hr) (by
      rw [← Over.w off, reassoc_of% e]
      exact Over.w (chartIncl c.chart₀ A)), Over.OverMorphism.ext e⟩
  let K := Localization.Away f
  obtain ⟨σ, hσ⟩ := exists_algHom_away (K := K) (f := f)
    (((chartMap a₁).app A).hom.comp (Algebra.TensorProduct.comm k A R₁).toAlgHom) (by
      have := (c.isUnit_parameter q).map (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A)
      exact this)
  have hX : expansionWith q.expansion A f = PowerSeries.X :=
    expansionWith_one_tmul A q.expansion_parameter
  obtain ⟨l, hl⟩ := exists_algHom_away (K := K) (f := f)
    ((LaurentSeries.ofPowerSeriesAlgHom k A).comp (expansionWith q.expansion A)) (by
      rw [AlgHom.comp_apply, hX]
      exact IsLocalization.map_units (LaurentSeries A)
        (⟨PowerSeries.X, 1, pow_one _⟩ : Submonoid.powers (PowerSeries.X : PowerSeries A)))
  have hσ' (z) : σ (algebraMap _ K z) = _ := DFunLike.congr_fun hσ z
  have hl' (z) : l (algebraMap _ K z) = _ := DFunLike.congr_fun hl z
  have hσr : affineMap (CommAlgCat.ofHom σ) ≫ affineMap (κ ≫ loc) = (c.frame A).res₁ := by
    refine (affineMap_comp _ _).symm.trans (congrArg affineMap ?_)
    refine CommAlgCat.hom_ext (AlgHom.ext fun z => (hσ' _).trans ?_)
    exact congrArg ((chartMap a₁).app A).hom (TensorProduct.comm_comm _ _ _ z)
  have hlr : affineMap (CommAlgCat.ofHom l) ≫ affineMap (κ ≫ loc) =
      (pointCover ht).toDisc.app (op A) ≫ q.disc A := by
    refine (affineMap_comp _ _).symm.trans (Eq.trans (congrArg affineMap ?_)
      (affineMap_comp (q.series A) (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k A))))
    exact CommAlgCat.hom_ext (AlgHom.ext fun z => hl' _)
  exact ⟨{
    algebra := S
    const := CommAlgCat.ofHom ((IsScalarTower.toAlgHom k (A ⊗[k] R₁) K).comp
      Algebra.TensorProduct.includeLeft)
    parameter := (IsLocalization.Away.algebraMap_isUnit f).unit
    restrict := CommAlgCat.ofHom σ
    laurent := CommAlgCat.ofHom l
    const_restrict := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun a => (hσ' (a ⊗ₜ 1)).trans ?_)
      show Algebra.TensorProduct.map a₁.hom (.id k A) (1 ⊗ₜ a) = _
      simp [chartRight]
    restrict_parameter := by
      refine (hσ' f).trans ?_
      show Algebra.TensorProduct.map a₁.hom (.id k A) (q.parameter ⊗ₜ 1) = _
      simp
    laurent_const := fun a => (hl' (a ⊗ₜ 1)).trans ((congrArg (algebraMap _ (LaurentSeries A))
      (expansionWith_algebraMap A q.expansion a)).trans (HahnSeries.ofPowerSeries_C a))
    laurent_parameter := (hl' f).trans ((congrArg (algebraMap _ (LaurentSeries A)) hX).trans
      HahnSeries.ofPowerSeries_X)
    toChart := affineMap (κ ≫ loc)
    off₀ := j₀
    off₁ := iO
    off₀_offMap := hj₀
    off₁_offMap := hD'.w.symm
    isOpenPair := (c.frame A).isOpenPair.of_isPullback (q := off) (qa := 𝟙 _)
      ⟨⟨hj₀.trans (Category.id_comp _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd)
        (fun s => (cancel_mono off).1 (by rw [Category.assoc, hj₀, s.condition]))
        (fun s => Category.comp_id _) fun s m _ h => (Category.comp_id m).symm.trans h⟩⟩ hD'.flip
    isPullback := by
      refine (IsPullback.of_right (h₁₂ := affineMap (κ ≫ loc)) (h₂₂ := off) ?_ ?_ hD').flip
      · rw [hσr, hj₀]
        exact (c.frame A).isPullback.flip
      · refine (cancel_mono off).1 ?_
        rw [Category.assoc, Category.assoc, hj₀, ← hD'.w, reassoc_of% hσr]
        exact (c.frame A).isPullback.w.symm
    restrict_toChart := hσr
    laurent_toChart := hlr
    laurent_off₁ := by
      refine (cancel_mono off).1 ?_
      rw [Category.assoc, ← hD'.w, reassoc_of% hlr]
      exact (congrArg (_ ≫ ·) (q.disc_chartIncl A)).trans (puncturedDiscMapOver_comp ht A).symm }⟩

variable {c q A} (S : PunctureAlgebra c q A) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- **Transition functions and loops at a point.** A group-valued function on the second chart off
the point changes the transition function of a bundle. The new bundle is the old one changed by the
loop at the point. -/
theorem PunctureAlgebra.exists_mapOver_move
    {E E' : SchemeTorsor (LanglandsStatement.hopfGroup k H) (C ⊗ affineBase A)}
    {e₀ : (c.frame A).piece₀ ⟶ E.tot} {e₁ : (c.frame A).piece₁ ⟶ E.tot}
    {e₀' : (c.frame A).piece₀ ⟶ E'.tot} {e₁' : (c.frame A).piece₁ ⟶ E'.tot}
    (h₀ : e₀ ≫ E.proj = (c.frame A).incl₀) (h₁ : e₁ ≫ E.proj = (c.frame A).incl₁)
    (h₀' : e₀' ≫ E'.proj = (c.frame A).incl₀) (h₁' : e₁' ≫ E'.proj = (c.frame A).incl₁)
    {g : (c.frame A).overlap ⟶ LanglandsStatement.hopfGroup k H}
    {m : affineBase S.algebra ⟶ LanglandsStatement.hopfGroup k H}
    (hg : (c.frame A).res₁ ≫ e₁ = lift ((c.frame A).res₀ ≫ e₀) g ≫ E.act)
    (hm : (c.frame A).res₁ ≫ e₁' =
      lift ((c.frame A).res₀ ≫ e₀') (g * (affineMap S.restrict ≫ m)) ≫ E'.act)
    (hs : (q.disc A ≫ e₁) ≫ E.proj = (pointCover ht).discMap.app (op A)) :
    ∃ o : MapOver ((pointCover ht).offMap.app (op A))
        (E.pullback ((pointCover ht).offMap.app (op A))) E',
      ((OffPoint.ofFrame ⟨A, E⟩ (q.disc A ≫ e₁) hs).move (affineMap S.laurent ≫ m)).point ≫ o.hom =
        (pointCover ht).toDisc.app (op A) ≫ q.disc A ≫ e₁' := by
  have h {Z} (e : (c.frame A).piece₁ ⟶ Z) : (pointCover ht).toDisc.app (op A) ≫ q.disc A ≫ e =
      affineMap S.laurent ≫ S.toChart ≫ e :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) S.laurent_toChart.symm).trans
      (Category.assoc _ _ _))
  obtain ⟨o, ho⟩ := OffPoint.exists_mapOver_move (C := pointCover ht) S.isOpenPair S.isPullback
    (e₀ := e₀) (e₁ := S.toChart ≫ e₁) (e₀' := e₀') (e₁' := S.toChart ≫ e₁')
    (h₀.trans S.off₀_offMap.symm) (by rw [Category.assoc, h₁, S.off₁_offMap])
    (h₀'.trans S.off₀_offMap.symm) (by rw [Category.assoc, h₁', S.off₁_offMap])
    (c := g) (m := m) (by rw [reassoc_of% S.restrict_toChart, hg])
    (by rw [reassoc_of% S.restrict_toChart, hm]) S.laurent_off₁ hs (h e₁)
  exact ⟨o, ho.trans (h e₁').symm⟩

end BunUnipotent

end
