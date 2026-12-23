/-
Coordinates of a Riemann surface close to an almost conformal map of a disc.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Degree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Solution
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Coordinates from almost conformal maps

An injective `C¹` map `h` of the unit disc into a Riemann surface with dilatation at most a small
`ε` is close to the inverse of a coordinate on the image of the disc of radius one half: the
solution `F` of the Beltrami equation of `h` near the identity gives the coordinate `F ∘ h⁻¹`.

## Main statements

* `StableMappingClass.Moduli.exists_chart_near_inverse`: the coordinate.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {h : ℂ → Y}

omit [RiemannSurface Y] in
/-- A change of coordinates is holomorphic with nonvanishing derivative. -/
theorem exists_deriv_ne_zero_transition {e e' : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    {y : Y} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    DifferentiableAt ℂ (e' ∘ e.symm) (e y) ∧ deriv (e' ∘ e.symm) (e y) ≠ 0 := by
  have hd : ∀ {f f' : OpenPartialHomeomorph Y ℂ}, f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y →
      f' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y → ∀ {x : Y}, x ∈ f.source → x ∈ f'.source →
      DifferentiableAt ℂ (f' ∘ f.symm) (f x) := fun {f f'} hf hf' {x} hx hx' => by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hf).contMDiffAt
      (f.open_target.mem_nhds (f.map_source hx))
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f' (f.symm (f x)) := by
      rw [f.left_inv hx]
      exact (contMDiffOn_of_mem_maximalAtlas hf').contMDiffAt (f'.open_source.mem_nhds hx')
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp (f x) h1)).differentiableAt (by simp)
  refine ⟨hd he he' hy hy', fun h0 => ?_⟩
  have h1 := hd he' he hy' hy
  have hval : (e' ∘ e.symm) (e y) = e' y := by simp [e.left_inv hy]
  have hcomp : HasDerivAt ((e ∘ e'.symm) ∘ (e' ∘ e.symm))
      (deriv (e ∘ e'.symm) (e' y) * deriv (e' ∘ e.symm) (e y)) (e y) :=
    HasDerivAt.comp (e y) (by rw [hval]; exact h1.hasDerivAt) (hd he he' hy hy').hasDerivAt
  have hid : HasDerivAt ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) 1 (e y) := by
    refine (hasDerivAt_id (e y)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hy),
      (e.continuousAt_symm (e.map_source hy)).preimage_mem_nhds
        (e'.open_source.mem_nhds (by rwa [e.left_inv hy]))] with w hw hw'
    simp [e'.left_inv hw', e.right_inv hw]
  have := hid.unique hcomp
  rw [h0, mul_zero] at this
  exact one_ne_zero this

/-- The dilatation of `h`, read in the coordinate at each point. -/
def dilatation (h : ℂ → Y) (z : ℂ) : ℂ :=
  wirtingerBar (chartAt ℂ (h z) ∘ h) z / wirtinger (chartAt ℂ (h z) ∘ h) z

/-- In any coordinate, `h` has the bound and the coefficient of its dilatation. -/
theorem wirtinger_coord {U : Set ℂ} (hU : IsOpen U) (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U)
    {ε : ℝ} (hd : HasDilatationLE h U ε) (hε : ε < 1) {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {z : ℂ} (hz : z ∈ U) (hze : h z ∈ e.source) :
    normSq (wirtingerBar (e ∘ h) z) < normSq (wirtinger (e ∘ h) z) ∧
      wirtingerBar (e ∘ h) z = dilatation h z * wirtinger (e ∘ h) z ∧
      ‖dilatation h z‖ ≤ ε := by
  set c := chartAt ℂ (h z)
  have hMD : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z :=
    (hh.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hcd : DifferentiableAt ℝ (c ∘ h) z := by
    simpa [c, writtenInExtChartAt, differentiableWithinAt_univ, comp_def, chartAt_self_eq] using!
      hMD.differentiableWithinAt_writtenInExtChartAt
  have hL : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z = fderiv ℝ (c ∘ h) z := by
    rw [hMD.mfderiv]
    simp [c, writtenInExtChartAt, comp_def]
    rfl
  obtain ⟨hbij, hle⟩ := hd z hz _ hL.symm
  have hbnd : ‖wirtingerBar (c ∘ h) z‖ ≤ ε * ‖wirtinger (c ∘ h) z‖ := by
    simp only [wirtinger, wirtingerBar, norm_div]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hle (norm_nonneg _)
  have hne : wirtinger (c ∘ h) z ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hbnd
    have h1 : fderiv ℝ (c ∘ h) z 1 = fderiv ℝ (c ∘ h) z 0 := by
      rw [fderiv_apply_one_eq, h0, hbnd, map_zero, add_zero]
    exact one_ne_zero (hbij.1 h1)
  have hcy : h z ∈ c.source := mem_chart_source ℂ (h z)
  obtain ⟨hT, hT0⟩ := exists_deriv_ne_zero_transition
    (IsManifold.chart_mem_maximalAtlas (h z)) he hcy hze
  have heq : e ∘ h =ᶠ[𝓝 z] (e ∘ c.symm) ∘ (c ∘ h) := by
    filter_upwards [(hh.continuousOn.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
      (c.open_source.mem_nhds hcy)] with w hw
    simp [c.left_inv hw]
  obtain ⟨e1, e2⟩ := wirtinger_congr heq
  obtain ⟨c1, c2⟩ := wirtinger_comp (hT.restrictScalars ℝ) hcd
  obtain ⟨t1, t2⟩ := wirtinger_of_differentiableAt hT
  have hm : wirtingerBar (c ∘ h) z = dilatation h z * wirtinger (c ∘ h) z :=
    (div_mul_cancel₀ _ hne).symm
  have hpos : normSq (wirtingerBar (c ∘ h) z) < normSq (wirtinger (c ∘ h) z) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact pow_lt_pow_left₀ (hbnd.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hne) hε))
      (norm_nonneg _) two_ne_zero
  have ea : wirtinger (e ∘ h) z = deriv (e ∘ c.symm) (c (h z)) * wirtinger (c ∘ h) z := by
    rw [e1, c1, comp_apply, t1, t2, zero_mul, add_zero]
  have eb : wirtingerBar (e ∘ h) z = deriv (e ∘ c.symm) (c (h z)) * wirtingerBar (c ∘ h) z := by
    rw [e2, c2, comp_apply, t1, t2, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [ea, eb, normSq_mul, normSq_mul]
    exact mul_lt_mul_of_pos_left hpos (normSq_pos.2 hT0)
  · rw [ea, eb, hm]
    ring
  · rw [dilatation, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact hbnd

/-- The map read in a coordinate is continuously differentiable. -/
theorem contDiffOn_coord {U : Set ℂ} (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U) (y : Y) :
    ContDiffOn ℝ 1 (chartAt ℂ y ∘ h) (U ∩ h ⁻¹' (chartAt ℂ y).source) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact contMDiffOn_chart.comp (hh.mono inter_subset_left) fun z hz => hz.2

/-- The coefficient of the dilatation is continuous. -/
theorem continuousOn_dilatation {U : Set ℂ} (hU : IsOpen U)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U) {ε : ℝ} (hd : HasDilatationLE h U ε) (hε : ε < 1) :
    ContinuousOn (dilatation h) U := by
  refine continuousOn_of_forall_continuousAt fun p hp => ?_
  set e := chartAt ℂ (h p)
  set V := U ∩ h ⁻¹' e.source
  have hV : IsOpen V := hh.continuousOn.isOpen_inter_preimage hU e.open_source
  have hpV : p ∈ V := ⟨hp, mem_chart_source ℂ (h p)⟩
  obtain ⟨h1, h2⟩ := continuousOn_wirtinger hV (contDiffOn_coord hh (h p))
  have hne : ∀ z ∈ V, wirtinger (e ∘ h) z ≠ 0 := fun z hz h0 => by
    have := (wirtinger_coord hU hh hd hε (IsManifold.chart_mem_maximalAtlas (h p)) hz.1 hz.2).1
    rw [h0, map_zero] at this
    exact this.not_ge (normSq_nonneg _)
  refine ((h2.div h1 hne).continuousAt (hV.mem_nhds hpV)).congr ?_
  filter_upwards [hV.mem_nhds hpV] with z hz
  rw [Pi.div_apply, (wirtinger_coord hU hh hd hε (IsManifold.chart_mem_maximalAtlas (h p)) hz.1
    hz.2).2.1, mul_div_cancel_right₀ _ (hne z hz)]

/-- **A coordinate from the solution.**  An injective function holomorphic in the coordinates
`e ∘ h` of an open set gives, composed with the inverse of `h`, a coordinate of the surface. -/
theorem exists_chart_of_coordinates {B : Set ℂ} {F : ℂ → ℂ} (hB : IsOpen B) (hne : B.Nonempty)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h B) (hinj : InjOn h B)
    (hpos : ∀ p ∈ B, ∀ z ∈ B ∩ h ⁻¹' (chartAt ℂ (h p)).source,
      normSq (wirtingerBar (chartAt ℂ (h p) ∘ h) z) < normSq (wirtinger (chartAt ℂ (h p) ∘ h) z))
    (hFinj : InjOn F B) (hF : ∀ p ∈ B, ∃ k : ℂ → ℂ,
      DifferentiableOn ℂ k (chartAt ℂ (h p) ∘ h '' (B ∩ h ⁻¹' (chartAt ℂ (h p)).source)) ∧
        EqOn F (k ∘ (chartAt ℂ (h p) ∘ h)) (B ∩ h ⁻¹' (chartAt ℂ (h p)).source)) :
    ∃ ψ : OpenPartialHomeomorph Y ℂ, ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y ∧
      ψ.source = h '' B ∧ ψ.target = F '' B ∧ ∀ z ∈ B, ψ (h z) = F z := by
  have hVo : ∀ p, IsOpen (B ∩ h ⁻¹' (chartAt ℂ (h p)).source) := fun p =>
    hh.continuousOn.isOpen_inter_preimage hB (chartAt ℂ (h p)).open_source
  have hgo : ∀ p ∈ B, IsOpen (chartAt ℂ (h p) ∘ h '' (B ∩ h ⁻¹' (chartAt ℂ (h p)).source)) :=
    fun p hp => IsHolomorphicInCoordinates.isOpen_image_of_normSq_lt (hVo p)
      (contDiffOn_coord hh (h p)) (hpos p hp)
  -- `h` is open
  have hmap : ∀ p ∈ B, Filter.map h (𝓝 p) = 𝓝 (h p) := fun p hp => by
    set e := chartAt ℂ (h p)
    have hpV : p ∈ B ∩ h ⁻¹' e.source := ⟨hp, mem_chart_source ℂ (h p)⟩
    have h1 : e.symm ∘ (e ∘ h) =ᶠ[𝓝 p] h := by
      filter_upwards [(hVo p).mem_nhds hpV] with z hz
      exact e.left_inv hz.2
    rw [← Filter.map_congr h1, ← Filter.map_map, map_nhds_eq_of_normSq_lt
      ((contDiffOn_coord hh (h p)).contDiffAt ((hVo p).mem_nhds hpV)) (hpos p hp p hpV),
      comp_apply, e.symm_map_nhds_eq hpV.2]
  have : Nonempty Y := ⟨h 0⟩
  have hinv : ∀ z ∈ B, invFunOn h B (h z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  set f : Y → ℂ := F ∘ invFunOn h B
  have hfz : ∀ z ∈ B, f (h z) = F z := fun z hz => by simp [f, hinv z hz]
  have hfi : InjOn f (h '' B) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hfz a ha, hfz b hb] at hab
    rw [hFinj ha hb hab]
  have hopen : IsOpen (h '' B) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hmap z hz]
    exact image_mem_map (hB.mem_nhds hz))
  -- near each point it is a holomorphic function of a coordinate
  have hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (h '' B) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk, hFk⟩ := hF p hp
    set e := chartAt ℂ (h p)
    have hpV : p ∈ B ∩ h ⁻¹' e.source := ⟨hp, mem_chart_source ℂ (h p)⟩
    have he : f =ᶠ[𝓝 (h p)] k ∘ e := by
      rw [EventuallyEq, ← hmap p hp, eventually_map]
      filter_upwards [(hVo p).mem_nhds hpV] with z hz
      rw [hfz z hz.1, hFk hz]
      rfl
    have hkd : DifferentiableAt ℂ k (e (h p)) :=
      hk.differentiableAt ((hgo p hp).mem_nhds ⟨p, hpV, rfl⟩)
    exact ((hkd.mdifferentiableAt.comp (h p) ((contMDiffOn_chart (n := ω)).contMDiffAt
      (e.open_source.mem_nhds hpV.2) |>.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        he).mdifferentiableWithinAt
  obtain ⟨ψ, hψ, hsrc, htgt, heq⟩ := Necks.exists_chart_of_injOn hopen hfd hfi (hne.image h)
  refine ⟨ψ, hψ, hsrc, ?_, fun z hz => (heq (h z)).trans (hfz z hz)⟩
  rw [htgt, image_image]
  exact image_congr hfz

/-- **Coordinates from almost conformal maps.**  For every `δ > 0` there is `ε > 0` such that an
injective `C¹` map `h` of the unit disc into a Riemann surface with dilatation at most `ε` has
a coordinate of the surface on the image of the disc of radius `1/2` which is `δ`-close to
`h⁻¹` and has image containing the disc of radius `1/2 - δ`. -/
theorem exists_chart_near_inverse {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      (h : ℂ → Y), ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h (ball 0 1) → InjOn h (ball 0 1) →
      HasDilatationLE h (ball 0 1) ε →
        ∃ ψ : OpenPartialHomeomorph Y ℂ, ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y ∧
          ψ.source = h '' ball 0 (1 / 2) ∧ (∀ z ∈ ball (0 : ℂ) (1 / 2), ‖ψ (h z) - z‖ ≤ δ) ∧
          ball 0 (1 / 2 - δ) ⊆ ψ.target := by
  set δ' := min δ (1 / 200)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  set a := min (δ' / 8) (1 / 20)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  refine ⟨min (1 / 2) (δ' * a ^ 2 / 256), lt_min (by norm_num) (by positivity), ?_⟩
  intro Y _ _ _ h hh hinj hd
  set ε := min (1 / 2) (δ' * a ^ 2 / 256)
  have hε : ε ≤ 1 / 2 := min_le_left _ _
  have hε' : ε ≤ δ' * a ^ 2 / 256 := min_le_right _ _
  have hε0 : 0 ≤ ε := (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)).le
  set U := interior (centredSquare 0 (7 / 10))
  have hUo : IsOpen U := isOpen_interior
  have hUeq : U = Ioo (-(7 / 10)) (7 / 10) ×ℂ Ioo (-(7 / 10)) (7 / 10) := by
    simp only [U, centredSquare, interior_reProdIm, interior_Icc, zero_re, zero_im, zero_sub,
      zero_add]
  have hUmem : ∀ {w : ℂ}, w ∈ U ↔ |w.re| < 7 / 10 ∧ |w.im| < 7 / 10 := fun {w} => by
    rw [hUeq, mem_reProdIm, abs_lt, abs_lt]
    rfl
  have hUball : U ⊆ ball (0 : ℂ) 1 := fun w hw => by
    obtain ⟨h1, h2⟩ := hUmem.1 hw
    rw [mem_ball_zero_iff]
    have e : ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, sq_abs, sq_abs]
      ring
    nlinarith [abs_nonneg w.re, abs_nonneg w.im, norm_nonneg w]
  have hUc : IsPreconnected U :=
    (((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)).interior.isPreconnected
  have hR : closedBall (0 : ℂ) (29 / 50) ⊆ U := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    exact hUmem.2 ⟨by linarith [abs_re_le_norm w], by linarith [abs_im_le_norm w]⟩
  have hhU := hh.mono hUball
  have hdU : HasDilatationLE h U ε := hd.mono hUball le_rfl
  -- the coefficient and the coordinates
  set μ : ℂ → ℂ := U.indicator (dilatation h)
  have hμ : AEStronglyMeasurable μ volume :=
    (aestronglyMeasurable_indicator_iff hUo.measurableSet).2
    ((continuousOn_dilatation hUo hhU hdU (by linarith)).aestronglyMeasurable hUo.measurableSet)
  have hbound : ∀ z, ‖μ z‖ ≤ ε := fun z => by
    by_cases hz : z ∈ U
    · simp only [μ, indicator_of_mem hz]
      exact (wirtinger_coord hUo hhU hdU (by linarith) (IsManifold.chart_mem_maximalAtlas (h z))
        hz (mem_chart_source ℂ (h z))).2.2
    · simpa [μ, indicator_of_notMem hz] using hε0
  set V : ℂ → Set ℂ := fun p => U ∩ h ⁻¹' (chartAt ℂ (h p)).source
  have hcoord : ∀ p, ∀ z ∈ V p,
      normSq (wirtingerBar (chartAt ℂ (h p) ∘ h) z) < normSq (wirtinger (chartAt ℂ (h p) ∘ h) z) ∧
      wirtingerBar (chartAt ℂ (h p) ∘ h) z = μ z * wirtinger (chartAt ℂ (h p) ∘ h) z :=
    fun p z hz => by
      obtain ⟨h1, h2, -⟩ := wirtinger_coord hUo hhU hdU (by linarith)
        (IsManifold.chart_mem_maximalAtlas (h p)) hz.1 hz.2
      exact ⟨h1, by simp only [μ, indicator_of_mem hz.1]; exact h2⟩
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    hhU.continuousOn.isOpen_inter_preimage hUo (chartAt ℂ (h p)).open_source
  have hVp : ∀ p ∈ U, p ∈ V p := fun p hp => ⟨hp, mem_chart_source ℂ (h p)⟩
  obtain ⟨F, -, hFk, hui, hdi, hu⟩ := exists_beltrami_solution (r := 7 / 10) (by norm_num) hμ hε0
    hε hbound (fun p => chartAt ℂ (h p) ∘ h) V fun p hp =>
      ⟨hVo p, hVp p hp, inter_subset_left, contDiffOn_coord hhU (h p),
        fun x hx y hy hxy => hinj (hUball hx.1) (hUball hy.1)
          ((chartAt ℂ (h p)).injOn hx.2 hy.2 hxy), hcoord p⟩
  have hF : IsHolomorphicInCoordinates F U := fun p hp => by
    obtain ⟨k, hk, he⟩ := hFk p hp
    exact ⟨_, V p, k, hVo p, hVp p hp, inter_subset_left, contDiffOn_coord hhU (h p),
      fun z hz => (hcoord p z hz).1, hk, he⟩
  -- closeness to the identity
  have hnear : ∀ z ∈ closedBall (0 : ℂ) (29 / 50), ‖F z - z‖ ≤ δ' := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsq : centredSquare z (2 * a) ⊆ U := by
      rintro w ⟨⟨w1, w2⟩, w3, w4⟩
      have ha' : a ≤ 1 / 20 := min_le_right _ _
      obtain ⟨r1, r2⟩ := abs_le.1 (abs_re_le_norm z)
      obtain ⟨i1, i2⟩ := abs_le.1 (abs_im_le_norm z)
      exact hUmem.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    have hm := hF.mul_norm_sub_le hUo ha hsq
    obtain ⟨hd1, hb1⟩ := hdi 1 (Or.inl rfl)
    obtain ⟨hd2, hb2⟩ := hdi I (Or.inr rfl)
    have hmono : ∀ {k : ℂ → ℂ}, IntegrableOn k U →
        ∫ w in centredSquare z (2 * a), ‖k w‖ ≤ ∫ w in U, ‖k w‖ := fun hk =>
      setIntegral_mono_set hk.norm (ae_of_all _ fun _ => norm_nonneg _) hsq.eventuallyLE
    have i0 := (hmono hui).trans hu
    have i1 := (hmono hd1).trans hb1
    have i2 := (hmono hd2).trans hb2
    have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have j0 := mul_le_mul_of_nonneg_left i0 (inv_nonneg.2 ha.le)
    have hinva : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha1
    have hεinv := mul_le_mul_of_nonneg_right hinva hε0
    have h5 : a * (‖F z - z‖ - 4 * a) ≤ a⁻¹ * (128 * ε) := by linarith
    have h6 : a * (a⁻¹ * (128 * ε)) ≤ a * (a * (δ' / 2)) := by
      rw [mul_inv_cancel_left₀ ha.ne']
      linarith
    have h7 : a * (a * (‖F z - z‖ - 4 * a)) ≤ a * (a * (δ' / 2)) :=
      (mul_le_mul_of_nonneg_left h5 ha.le).trans h6
    have h8 : ‖F z - z‖ - 4 * a ≤ δ' / 2 :=
      le_of_mul_le_mul_left (le_of_mul_le_mul_left h7 ha) ha
    have h9 : a ≤ δ' / 8 := min_le_left _ _
    linarith
  have hhalf : ball (0 : ℂ) (1 / 2) ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))).trans hR
  have hsmall : δ' ≤ 1 / 200 := min_le_right _ _
  obtain ⟨ψ, hψ, hsrc, htgt, hψF⟩ := exists_chart_of_coordinates (F := F) isOpen_ball
    (nonempty_ball.2 (by norm_num))
    (hhU.mono hhalf) ((hinj.mono hUball).mono hhalf)
    (fun p _ z hz => (hcoord p z ⟨hhalf hz.1, hz.2⟩).1)
    (hF.injOn_ball hUo hUc hsmall hR hnear) fun p hp => by
      obtain ⟨k, hk, he⟩ := hFk p (hhalf hp)
      have hsub : ball (0 : ℂ) (1 / 2) ∩ h ⁻¹' (chartAt ℂ (h p)).source ⊆ V p :=
        inter_subset_inter_left _ hhalf
      exact ⟨k, hk.mono (image_mono hsub), he.mono hsub⟩
  refine ⟨ψ, hψ, hsrc, fun z hz => ?_, ?_⟩
  · rw [hψF z hz]
    exact (hnear z ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))) hz)).trans (min_le_left _ _)
  · have hne : ∃ x ∈ U, ∃ y ∈ U, F x ≠ F y := by
      have hm0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (29 / 50) := mem_closedBall_self (by norm_num)
      have hm1 : (1 / 4 : ℂ) ∈ closedBall (0 : ℂ) (29 / 50) := by
        rw [mem_closedBall_zero_iff]; norm_num
      refine ⟨0, hR hm0, 1 / 4, hR hm1, fun he => ?_⟩
      have h1 := hnear 0 hm0
      have h2 := hnear _ hm1
      rw [← he, norm_sub_rev] at h2
      rw [sub_zero] at h1
      have h3 := norm_sub_norm_le (1 / 4 : ℂ) (F 0)
      norm_num at h3
      linarith
    rw [htgt]
    refine (ball_subset_ball ?_).trans (hF.ball_subset_image hUo hUc hne hδ'.le (by linarith)
      ((closedBall_subset_closedBall (by norm_num)).trans hR) fun z hz =>
        hnear z (closedBall_subset_closedBall (by norm_num) hz))
    linarith [min_le_left δ (1 / 200)]

end StableMappingClass.Moduli
