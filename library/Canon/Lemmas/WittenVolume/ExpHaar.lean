/-
The Haar measure of a compact group of matrices in the exponential chart.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import Canon.RepresentationTheory.Compact.GroupAlgebra

/-!
# The Haar measure in the exponential chart

Let a compact group `G` be embedded in a finite-dimensional normed algebra by `ι`, with Lie
algebra `𝔤`.  The left-trivialised derivative of the exponential has a continuous determinant,
and this is the density of the Haar measure in the exponential chart: the measure it defines near
`1` is invariant under the translations that stay in the chart, and so it is a multiple of the
Haar measure by Fubini.

## Main statements

* `WittenVolume.exists_expChart`: the chart.
* `WittenVolume.exists_haar_expChart`: the Haar measure in the chart.
-/

open Filter Topology MeasureTheory NormedSpace

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

/-- A projection of the algebra onto a subspace. -/
noncomputable def proj (𝔤 : Submodule ℝ 𝔸) : 𝔸 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    (𝔤.projectionOnto (Classical.choose 𝔤.exists_isCompl)
      (Classical.choose_spec 𝔤.exists_isCompl))

/-- The projection is the identity on the subspace. -/
theorem proj_apply (𝔤 : Submodule ℝ 𝔸) (X : 𝔤) : proj 𝔤 (X : 𝔸) = X :=
  Submodule.projectionOnto_apply_left _ _

/-- The left-trivialised derivative of the exponential at `Y`, on a subspace `𝔤`. -/
noncomputable def dexpLeft (𝔤 : Submodule ℝ 𝔸) (Y : 𝔤) : 𝔤 →L[ℝ] 𝔤 :=
  (proj 𝔤).comp ((ContinuousLinearMap.mul ℝ 𝔸 (exp (-(Y : 𝔸)))).comp
    ((fderiv ℝ exp (Y : 𝔸)).comp 𝔤.subtypeL))

/-- The density of the Haar measure in the exponential chart. -/
noncomputable def expDensity (𝔤 : Submodule ℝ 𝔸) (Y : 𝔤) : ℝ :=
  |(dexpLeft 𝔤 Y).det|

/-- The density is continuous. -/
theorem continuous_expDensity (𝔤 : Submodule ℝ 𝔸) : Continuous (expDensity 𝔤) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hd : Continuous fun Y : 𝔸 => fderiv ℝ exp Y :=
    (contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt (n := 1))
      |>.continuous_fderiv one_ne_zero
  have hm : Continuous fun Y : 𝔤 => ContinuousLinearMap.mul ℝ 𝔸 (exp (-(Y : 𝔸))) :=
    (ContinuousLinearMap.mul ℝ 𝔸).continuous.comp
      (exp_continuous.comp (continuous_subtype_val.neg))
  have h : Continuous (dexpLeft 𝔤) :=
    continuous_const.clm_comp (hm.clm_comp
      ((hd.comp continuous_subtype_val).clm_comp continuous_const))
  exact (ContinuousLinearMap.continuous_det.comp h).abs

/-- The density is `1` at `0`. -/
theorem expDensity_zero (𝔤 : Submodule ℝ 𝔸) : expDensity 𝔤 0 = 1 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have he : fderiv ℝ (exp : 𝔸 → 𝔸) 0 = 1 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt.fderiv
  have : dexpLeft 𝔤 0 = ContinuousLinearMap.id ℝ 𝔤 := by
    ext X
    simp [dexpLeft, he, proj_apply]
  simp [expDensity, this, ContinuousLinearMap.det]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {e : 𝔤 → G} (he : ∀ X, ι (e X) = exp (X : 𝔸))

omit [IsTopologicalGroup G] [T2Space G] in
include hι hinj he in
/-- The exponential into the group is continuous. -/
theorem continuous_expMap : Continuous e := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [(hι.isClosedEmbedding hinj).isInducing.continuous_iff]
  exact (exp_continuous.comp continuous_subtype_val).congr fun X => (he X).symm

omit [FiniteDimensional ℝ 𝔸] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] in
include hinj he in
/-- The exponential takes `0` to `1`. -/
theorem expMap_zero : e 0 = 1 := hinj (by rw [he, map_one]; simp)

omit [IsTopologicalGroup G] [T2Space G] in
include hι hinj h𝔤 he in
/-- **The exponential chart.** An open set `U ∋ 0` that the exponential maps onto an open set of
the group, with an inverse `l` that extends to a map `l'` of the algebra differentiable on the
image. -/
theorem exists_expChart : ∃ U : Set 𝔤, IsOpen U ∧ Bornology.IsBounded U ∧ (0 : 𝔤) ∈ U ∧
    IsOpen (e '' U) ∧ ∃ l' : 𝔸 → 𝔤, (∀ Y ∈ U, l' (exp (Y : 𝔸)) = Y) ∧
      ∀ g ∈ e '' U, DifferentiableAt ℝ l' (ι g) ∧
        ∀ᶠ g' in 𝓝 g, ι (e (l' (ι g'))) = ι g' := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hcl : IsClosed ((MonoidHom.mrange ι : Submonoid 𝔸) : Set 𝔸) := by
    rw [MonoidHom.coe_mrange]
    exact (isCompact_range hι).isClosed
  have hinv : ∀ a ∈ MonoidHom.mrange ι, ∃ b ∈ MonoidHom.mrange ι, a * b = 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι x⁻¹, ⟨x⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨log, hmem, hlog1, hlog, hexp, hdiff⟩ := Gauge.exists_log hcl hinv 𝔤 h𝔤
  set l' : 𝔸 → 𝔤 := fun a => proj 𝔤 (log a) with hl'
  have hll : ∀ a, (l' a : 𝔸) = log a := fun a => by
    rw [hl']
    exact congrArg Subtype.val (proj_apply 𝔤 ⟨log a, hmem a⟩)
  obtain ⟨V₁, hV₁, hV₁o, hV₁1⟩ := eventually_nhds_iff.1 (hexp.and hdiff)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff.1 hlog
  set V : Set G := ι ⁻¹' V₁ with hV
  have hVo : IsOpen V := hV₁o.preimage hι
  set U : Set 𝔤 := Metric.ball 0 r ∩ e ⁻¹' V with hU
  have hleft : ∀ Y ∈ U, l' (exp (Y : 𝔸)) = Y := fun Y hY => by
    have h := hB (y := (Y : 𝔸)) (by simpa [dist_zero_right] using hY.1) Y.2
    rw [hl']
    simp only [h, proj_apply]
  have hright : ∀ g ∈ V, ι (e (l' (ι g))) = ι g := fun g hg => by
    rw [he, hll]
    exact (hV₁ _ hg).1 ⟨g, rfl⟩
  have himage : e '' U = V ∩ (fun g => l' (ι g)) ⁻¹' Metric.ball 0 r := by
    ext g
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨hY.2, by
        show l' (ι (e Y)) ∈ Metric.ball 0 r
        rw [he, hleft Y hY]
        exact hY.1⟩
    · rintro ⟨hg, hg'⟩
      exact ⟨l' (ι g), ⟨hg', by
        show ι (e (l' (ι g))) ∈ V₁
        rw [hright g hg]
        exact hg⟩, hinj (hright g hg)⟩
  have hld : ∀ g ∈ V, DifferentiableAt ℝ l' (ι g) := fun g hg =>
    (proj 𝔤).differentiableAt.comp (ι g) (hV₁ _ hg).2
  refine ⟨U, Metric.isOpen_ball.inter (hVo.preimage (continuous_expMap hι hinj he)),
    Metric.isBounded_ball.subset Set.inter_subset_left, ⟨Metric.mem_ball_self hr, ?_⟩, ?_,
    l', hleft, ?_⟩
  · show ι (e 0) ∈ V₁
    rw [expMap_zero hinj he, map_one]
    exact hV₁1
  · rw [himage]
    refine ContinuousOn.isOpen_inter_preimage (fun g hg => ?_) hVo Metric.isOpen_ball
    exact ((hld g hg).continuousAt.comp hι.continuousAt).continuousWithinAt
  · rw [himage]
    exact fun g hg => ⟨hld g hg.1, eventually_of_mem (hVo.mem_nhds hg.1) hright⟩

section Measure

variable [MeasurableSpace 𝔤] [BorelSpace 𝔤] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- The measure on the group given by the density of the exponential chart on `U`. -/
noncomputable def expMeasure (e : 𝔤 → G) (vol : Measure 𝔤) (U : Set 𝔤) : Measure G :=
  Measure.map e ((vol.restrict U).withDensity fun Y => ENNReal.ofReal (expDensity 𝔤 Y))

variable (vol : Measure 𝔤) [vol.IsAddHaarMeasure] {U : Set 𝔤}

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [vol.IsAddHaarMeasure] in
include hι hinj he in
/-- The chart measure of a set. -/
theorem expMeasure_apply {A : Set G} (hA : MeasurableSet A) :
    expMeasure e vol U A = ∫⁻ Y in e ⁻¹' A ∩ U, ENNReal.ofReal (expDensity 𝔤 Y) ∂vol := by
  have hA' : MeasurableSet (e ⁻¹' A) := (continuous_expMap hι hinj he).measurable hA
  rw [expMeasure, Measure.map_apply (continuous_expMap hι hinj he).measurable hA,
    withDensity_apply _ hA', Measure.restrict_restrict hA']

omit [T2Space G] [SecondCountableTopology G] in
include hι hinj he in
/-- The chart measure is invariant under the translations that stay in the chart. -/
theorem expMeasure_translate (hUo : IsOpen U) {l' : 𝔸 → 𝔤}
    (hl : ∀ Y ∈ U, l' (exp (Y : 𝔸)) = Y)
    (hd : ∀ g ∈ e '' U, DifferentiableAt ℝ l' (ι g) ∧
      ∀ᶠ g' in 𝓝 g, ι (e (l' (ι g'))) = ι g')
    {A : Set G} (hA : MeasurableSet A) (hAU : A ⊆ e '' U) {g : G}
    (hgA : ∀ x ∈ A, g * x ∈ e '' U) :
    expMeasure e vol U ((fun x => g⁻¹ * x) ⁻¹' A) = expMeasure e vol U A := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hec := continuous_expMap hι hinj he
  rw [expMeasure_apply hι hinj he vol hA,
    expMeasure_apply hι hinj he vol (hA.preimage (measurable_const_mul _))]
  set T : 𝔤 → 𝔤 := fun Y => l' (ι g * exp (Y : 𝔸)) with hT
  set S : Set 𝔤 := e ⁻¹' A ∩ U with hS
  have hSm : MeasurableSet S := (hec.measurable hA).inter hUo.measurableSet
  have hle : ∀ Y ∈ U, l' (ι (e Y)) = Y := fun Y hY => by rw [he, hl Y hY]
  have heT : ∀ Y ∈ S, e (T Y) = g * e Y ∧ T Y ∈ U := fun Y hY => by
    obtain ⟨Z, hZ, hZe⟩ := hgA _ hY.1
    have hTZ : T Y = Z := by
      rw [hT]
      simp only [← he, ← map_mul, ← hZe, hle Z hZ]
    exact ⟨hTZ ▸ hZe, hTZ ▸ hZ⟩
  have himage : T '' S = e ⁻¹' ((fun x => g⁻¹ * x) ⁻¹' A) ∩ U := by
    ext Z
    constructor
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨?_, (heT Y hY).2⟩
      show g⁻¹ * e (T Y) ∈ A
      rw [(heT Y hY).1, inv_mul_cancel_left]
      exact hY.1
    · rintro ⟨hZA, hZU⟩
      obtain ⟨Y, hY, hYe⟩ := hAU hZA
      refine ⟨Y, ⟨show e Y ∈ A by rw [hYe]; exact hZA, hY⟩, ?_⟩
      rw [hT]
      simp only [← he, ← map_mul, hYe, mul_inv_cancel_left, hle Z hZU]
  have hinjT : Set.InjOn T S := fun Y hY Y' hY' h => by
    have h' := (heT Y hY).1
    rw [h, (heT Y' hY').1] at h'
    exact by rw [← hle Y hY.2, ← hle Y' hY'.2, mul_left_cancel h']
  have hderiv : ∀ Y ∈ S, ∃ T' : 𝔤 →L[ℝ] 𝔤, HasFDerivWithinAt T T' S Y ∧
      ENNReal.ofReal |T'.det| * ENNReal.ofReal (expDensity 𝔤 (T Y)) =
        ENNReal.ofReal (expDensity 𝔤 Y) := by
    intro Y hY
    have hexpd : ∀ Z : 𝔤, HasFDerivAt (fun Z : 𝔤 => exp (Z : 𝔸))
        ((fderiv ℝ exp (Z : 𝔸)).comp 𝔤.subtypeL) Z := fun Z =>
      ((exp_analytic (𝕂 := ℝ) (Z : 𝔸)).differentiableAt.hasFDerivAt).comp Z
        𝔤.subtypeL.hasFDerivAt
    have h₁ : HasFDerivAt (fun Z : 𝔤 => ι g * exp (Z : 𝔸))
        ((ContinuousLinearMap.mul ℝ 𝔸 (ι g)).comp ((fderiv ℝ exp (Y : 𝔸)).comp 𝔤.subtypeL)) Y :=
      (ContinuousLinearMap.mul ℝ 𝔸 (ι g)).hasFDerivAt.comp Y (hexpd Y)
    have hpt : ι g * exp (Y : 𝔸) = ι (g * e Y) := by rw [map_mul, he]
    obtain ⟨hl'd, hev⟩ := hd _ (hgA _ hY.1)
    have h₂ : HasFDerivAt T ((fderiv ℝ l' (ι g * exp (Y : 𝔸))).comp
        ((ContinuousLinearMap.mul ℝ 𝔸 (ι g)).comp ((fderiv ℝ exp (Y : 𝔸)).comp 𝔤.subtypeL))) Y :=
      ((hpt ▸ hl'd).hasFDerivAt).comp Y h₁
    set T' := (fderiv ℝ l' (ι g * exp (Y : 𝔸))).comp
      ((ContinuousLinearMap.mul ℝ 𝔸 (ι g)).comp ((fderiv ℝ exp (Y : 𝔸)).comp 𝔤.subtypeL))
    refine ⟨T', h₂.hasFDerivWithinAt, ?_⟩
    have hTeq : (fun Z : 𝔤 => exp (T Z : 𝔸)) =ᶠ[𝓝 Y] fun Z : 𝔤 => ι g * exp (Z : 𝔸) := by
      have hc : Tendsto (fun Z => g * e Z) (𝓝 Y) (𝓝 (g * e Y)) :=
        (continuous_const.mul hec).tendsto Y
      filter_upwards [hc.eventually hev] with Z hZ
      rw [map_mul, he, he] at hZ
      exact hZ
    have huniq := ((hexpd (T Y)).comp Y h₂).unique (h₁.congr_of_eventuallyEq hTeq)
    have hTY : exp (T Y : 𝔸) = ι g * exp (Y : 𝔸) := hTeq.self_of_nhds
    have hinv : exp (-(T Y : 𝔸)) * ι g = exp (-(Y : 𝔸)) := by
      have h := congrArg (fun a => exp (-(T Y : 𝔸)) * a * exp (-(Y : 𝔸))) hTY
      simp only [mul_assoc, exp_mul_exp_neg, mul_one] at h
      rw [← mul_assoc _ (exp (T Y : 𝔸)), exp_neg_mul_exp, one_mul] at h
      exact h.symm
    have hcomp : (dexpLeft 𝔤 (T Y)).comp T' = dexpLeft 𝔤 Y := by
      ext W
      have h := congrArg (fun L => L W) huniq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] at h
      simp only [dexpLeft, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', h,
        ← mul_assoc, hinv]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), expDensity, expDensity, ← abs_mul, mul_comm]
    congr 2
    rw [← hcomp]
    exact (LinearMap.det_comp _ _).symm
  choose T' hT' hdet using hderiv
  classical
  let D : 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun Y => if h : Y ∈ S then T' Y h else 0
  have hD : ∀ Y ∈ S, HasFDerivWithinAt T (D Y) S Y := fun Y hY => by
    simpa [D, hY] using hT' Y hY
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul vol hSm hD hinjT]
  exact setLIntegral_congr_fun hSm fun Y hY => by simpa [D, hY] using hdet Y hY

variable (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] in
include hι hinj h𝔤 he in
/-- **The Haar measure in the exponential chart.** Near `1` the Haar measure is a constant
multiple of the measure with density `expDensity` in the exponential chart. -/
theorem exists_haar_expChart : ∃ U : Set 𝔤, IsOpen U ∧ (0 : 𝔤) ∈ U ∧ IsOpen (e '' U) ∧
    Set.InjOn e U ∧ ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      μ.restrict (e '' U) = c • expMeasure e vol U := by
  obtain ⟨U, hUo, hUb, hU0, hVo, l', hl, hd⟩ := exists_expChart hι hinj h𝔤 he
  have hec := continuous_expMap hι hinj he
  have hinjU : Set.InjOn e U := fun Y hY Y' hY' h => by
    rw [← hl Y hY, ← hl Y' hY', ← he, ← he, h]
  set W := e '' U with hW
  set ν := expMeasure e vol U with hν
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν, expMeasure_apply hι hinj he vol MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
    obtain ⟨C, hC⟩ :=
      hUb.isCompact_closure.exists_bound_of_continuousOn (continuous_expDensity 𝔤).continuousOn
    calc ∫⁻ Y in U, ENNReal.ofReal (expDensity 𝔤 Y) ∂vol
        ≤ ∫⁻ _ in U, ENNReal.ofReal C ∂vol :=
          setLIntegral_mono' hUo.measurableSet fun Y hY => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (hC Y (subset_closure hY)))
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUb.measure_lt_top
  have hνW : ν W = ν Set.univ := by
    rw [hν, expMeasure_apply hι hinj he vol hVo.measurableSet,
      expMeasure_apply hι hinj he vol MeasurableSet.univ, Set.preimage_univ, Set.univ_inter,
      Set.inter_eq_right.2 (Set.subset_preimage_image e U)]
  have hνpos : ν W ≠ 0 := by
    rw [hν, expMeasure_apply hι hinj he vol hVo.measurableSet,
      Set.inter_eq_right.2 (Set.subset_preimage_image e U)]
    have hopen : IsOpen (U ∩ {Y | 0 < expDensity 𝔤 Y}) :=
      hUo.inter (isOpen_lt continuous_const (continuous_expDensity 𝔤))
    have hne : (U ∩ {Y | 0 < expDensity 𝔤 Y}).Nonempty :=
      ⟨0, hU0, by simp [expDensity_zero]⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (lintegral_mono_set (subset_refl U)))
    rw [setLIntegral_pos_iff (continuous_expDensity 𝔤).measurable.ennreal_ofReal]
    refine (hopen.measure_pos vol hne).trans_le (measure_mono fun Y hY => ⟨?_, hY.1⟩)
    simpa using hY.2
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have : μ.IsInvInvariant := ContinuousMap.isInvInvariant_of_isHaarMeasure μ
  have key : ∀ S : Set G, MeasurableSet S → S ⊆ W → μ S * ν W = ν S * μ W := by
    intro S hS hSW
    have hF : MeasurableSet {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W} :=
      (hS.preimage measurable_mul).inter (hVo.measurableSet.preimage measurable_snd)
    have h₁ : (μ.prod ν) {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W} = μ S * ν W := by
      rw [Measure.prod_apply_symm hF]
      have hslice : ∀ y, μ ((fun x => (x, y)) ⁻¹' {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W}) =
          W.indicator (fun _ => μ S) y := by
        intro y
        by_cases hy : y ∈ W
        · rw [Set.indicator_of_mem hy, ← measure_preimage_mul_right μ y S]
          congr 1
          ext x
          simp [hy]
        · rw [Set.indicator_of_notMem hy, ← measure_empty (μ := μ)]
          congr 1
          ext x
          simp [hy]
      simp_rw [hslice]
      rw [lintegral_indicator_const hVo.measurableSet]
    have h₂ : (μ.prod ν) {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W} = ν S * μ W := by
      rw [Measure.prod_apply hF]
      have hslice : ∀ x, ν (Prod.mk x ⁻¹' {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W}) =
          ν (S ∩ (fun s => x⁻¹ * s) ⁻¹' W) := by
        intro x
        set A := (fun y => x * y) ⁻¹' S ∩ W with hA
        have hpre : Prod.mk x ⁻¹' {p : G × G | p.1 * p.2 ∈ S ∧ p.2 ∈ W} = A := by
          ext y
          simp [hA]
        have himg : (fun s => x⁻¹ * s) ⁻¹' A = S ∩ (fun s => x⁻¹ * s) ⁻¹' W := by
          ext s
          simp [hA, mul_inv_cancel_left]
        rw [hpre, ← himg, hν, expMeasure_translate hι hinj he vol hUo hl hd
          ((hS.preimage (measurable_const_mul x)).inter hVo.measurableSet)
          Set.inter_subset_right fun y hy => hSW hy.1]
      simp_rw [hslice]
      have hG : MeasurableSet {p : G × G | p.2 ∈ S ∧ p.1⁻¹ * p.2 ∈ W} :=
        (hS.preimage measurable_snd).inter
          (hVo.measurableSet.preimage (measurable_fst.inv.mul measurable_snd))
      have h₃ := Measure.prod_apply (μ := μ) (ν := ν) hG
      have h₄ := Measure.prod_apply_symm (μ := μ) (ν := ν) hG
      rw [h₃] at h₄
      refine Eq.trans h₄ ?_
      have hslice' : ∀ s, μ ((fun x => (x, s)) ⁻¹' {p : G × G | p.2 ∈ S ∧ p.1⁻¹ * p.2 ∈ W}) =
          S.indicator (fun _ => μ W) s := by
        intro s
        by_cases hs : s ∈ S
        · rw [Set.indicator_of_mem hs]
          have : ((fun x => (x, s)) ⁻¹' {p : G × G | p.2 ∈ S ∧ p.1⁻¹ * p.2 ∈ W}) =
              ((fun z => z * s) ⁻¹' W)⁻¹ := by
            ext x
            simp [hs]
          rw [this, Measure.measure_inv, measure_preimage_mul_right]
        · rw [Set.indicator_of_notMem hs, ← measure_empty (μ := μ)]
          congr 1
          ext x
          simp [hs]
      simp_rw [hslice']
      rw [lintegral_indicator_const hS, mul_comm]
    rw [← h₁, h₂]
  refine ⟨U, hUo, hU0, hVo, hinjU, μ W / ν W, ?_, ?_, ?_⟩
  · exact (ENNReal.div_pos (hVo.measure_pos μ ⟨_, 0, hU0, rfl⟩).ne' (measure_ne_top ν W)).ne'
  · exact ENNReal.div_ne_top (measure_ne_top μ W) hνpos
  refine Measure.ext fun S hS => ?_
  have hSW : ν S = ν (S ∩ W) := by
    rw [hν, expMeasure_apply hι hinj he vol hS,
      expMeasure_apply hι hinj he vol (hS.inter hVo.measurableSet), Set.preimage_inter,
      Set.inter_assoc, Set.inter_eq_right.2 (Set.subset_preimage_image e U)]
  have hkey := key _ (hS.inter hVo.measurableSet) Set.inter_subset_right
  have hμ : μ (S ∩ W) = ν (S ∩ W) * μ W / ν W :=
    (ENNReal.eq_div_iff hνpos (measure_ne_top ν W)).2 ((mul_comm _ _).trans hkey)
  rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul, hSW, hμ, mul_comm (μ W / ν W),
    ← mul_div_assoc]

end Measure

end WittenVolume
