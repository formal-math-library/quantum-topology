/-
Gluing of strips of different lengths.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.HalfPlaneDiscs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Strips of different lengths

The strips `1 < |z| < 8 R`, with incoming collar `z` and outgoing collar `R z`.

## Main results

* `StatementNotions.OpenModuli.isComposite_strip`: gluing strips multiplies the numbers `R`.
* `StatementNotions.OpenModuli.eq_of_isIso_strip`: strips with different `R` are not isomorphic.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {L : Type u}

/-- A holomorphic family of open embeddings that keeps labels is an embedding. -/
theorem SurfaceFamily.isEmbedding_of_holomorphic {α β α' β' : OpenClosedBoundary L} {n : ℕ}
    {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsEmbeddingFamily φ)
    (hh : ∀ b x, IsHolomorphicAt X Y φ b x)
    (hl : ∀ b (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
      φ b x = y → Y.label y = X.label x) : IsEmbedding X Y φ :=
  ⟨⟨h, fun b x v => ⟨0, 1, one_pos, by rw [zero_smul, zero_add, one_smul]; exact hh b x v⟩, hl⟩, hh⟩

variable {s t : L} {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') (n : ℕ)

/-- The points of a strip. -/
theorem mem_region_concentric {x : EuclideanHalfSpace 2} :
    x ∈ (HalfDiscs.concentric R hR).region ↔ 1 < ‖x.1‖ ∧ ‖x.1‖ < 8 * R := by
  have h0 : realPoint 0 = 0 := by ext i; fin_cases i <;> simp [realPoint]
  show ‖x.1‖ < 8 * R ∧ (∀ _ : Fin 1, 1 < ‖x.1 - realPoint 0‖) ↔ _
  rw [h0, sub_zero, and_comm]
  simp

theorem norm_affineMap_zero (r : ℝ) (hr : 0 ≤ r) (x : EuclideanHalfSpace 2) :
    ‖(affineMap 0 r hr x).1‖ = r * ‖x.1‖ := by
  have h := HalfDiscs.norm_affineMap_sub 0 r hr x
  rwa [show realPoint 0 = 0 by ext i; fin_cases i <;> simp [realPoint], sub_zero] at h

/-- The number of half-discs to the left, in a strip. -/
theorem count_concentric (u : ℝ) :
    (HalfDiscs.concentric R hR).count u = if 0 < u then 1 else 0 := by
  split_ifs with h
  · exact HalfDiscs.count_of_forall_lt _ fun _ => h
  · exact HalfDiscs.count_of_le _ fun _ => not_lt.1 h

/-- The inner part of a strip. -/
def stripInner (x : (HalfDiscs.concentric R hR).region) :
    (HalfDiscs.concentric (R * R') (one_le_mul_of_one_le_of_one_le hR hR')).region :=
  ⟨x.1, (mem_region_concentric _).2 (by
    have h := (mem_region_concentric hR).1 x.2
    exact ⟨h.1, by nlinarith⟩)⟩

/-- The outer part of a strip. -/
def stripOuter (x : (HalfDiscs.concentric R' hR').region) :
    (HalfDiscs.concentric (R * R') (one_le_mul_of_one_le_of_one_le hR hR')).region :=
  ⟨affineMap 0 R (zero_le_one.trans hR) x.1, (mem_region_concentric _).2 (by
    have h := (mem_region_concentric hR').1 x.2
    rw [norm_affineMap_zero]
    exact ⟨by nlinarith, by nlinarith⟩)⟩

/-- Gluing strips multiplies their radii, so it adds their lengths. -/
theorem isComposite_strip : SurfaceFamily.IsComposite (strip s t R hR n) (strip s t R' hR' n)
    (strip s t (R * R') (one_le_mul_of_one_le_of_one_le hR hR') n) (fun _ => stripInner hR hR')
    fun _ => stripOuter hR hR' where
  left := SurfaceFamily.isEmbedding_of_holomorphic
    (isEmbeddingFamily_of_coe_eq_affineMap (f := stripInner hR hR') one_pos
      (fun x => (affineMap_zero_one x.1).symm) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := stripInner hR hR') one_pos
      fun x => (affineMap_zero_one x.1).symm)
    fun b x y h => by
      have h' : y.1.1 = x.1.1 := congrArg Subtype.val h.symm
      show ![s, t] ((HalfDiscs.concentric _ _).count (y.1.1.1 1)) =
        ![s, t] ((HalfDiscs.concentric R hR).count (x.1.1.1 1))
      rw [h', count_concentric, count_concentric]
  right := SurfaceFamily.isEmbedding_of_holomorphic
    (isEmbeddingFamily_of_coe_eq_affineMap (f := stripOuter hR hR') (zero_lt_one.trans_le hR)
      (fun _ => rfl) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := stripOuter hR hR')
      (zero_lt_one.trans_le hR) fun _ => rfl)
    fun b x y h => by
      have h' : y.1.1 = affineMap 0 R (zero_le_one.trans hR) x.1.1 := congrArg Subtype.val h.symm
      show ![s, t] ((HalfDiscs.concentric _ _).count (y.1.1.1 1)) =
        ![s, t] ((HalfDiscs.concentric R' hR').count (x.1.1.1 1))
      rw [h', count_concentric, count_concentric, HalfDiscs.affineMap_apply_one, zero_add]
      simp only [mul_pos_iff_of_pos_left (zero_lt_one.trans_le hR)]
  mem_range b z := by
    have hz := (mem_region_concentric _).1 z.2
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    rcases lt_or_ge ‖z.1.1‖ (8 * R) with h | h
    · exact .inl ⟨⟨z.1, (mem_region_concentric hR).2 ⟨hz.1, h⟩⟩, rfl⟩
    · have e : affineMap 0 R hR0.le (affineMap 0 R⁻¹ (inv_nonneg.2 hR0.le) z.1) = z.1 := by
        rw [affineMap_affineMap]
        convert affineMap_zero_one z.1 using 2
        · simp
        · exact mul_inv_cancel₀ hR0.ne'
      have hn := norm_affineMap_zero R hR0.le (affineMap 0 R⁻¹ (inv_nonneg.2 hR0.le) z.1)
      rw [e] at hn
      exact .inr ⟨⟨affineMap 0 R⁻¹ (inv_nonneg.2 hR0.le) z.1, (mem_region_concentric hR').2
        ⟨by nlinarith, by nlinarith⟩⟩, Subtype.ext e⟩
  eq_iff b x y := by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    constructor
    · intro h
      have h' : x.1 = affineMap 0 R hR0.le y.1 := congrArg Subtype.val h
      have hx := (mem_region_concentric hR).1 x.2
      have hy := (mem_region_concentric hR').1 y.2
      rw [h', norm_affineMap_zero] at hx
      exact ⟨(0 : Fin 1), ⟨y.1, hy.1, by nlinarith⟩, Subtype.ext h'.symm,
        Subtype.ext (affineMap_zero_one _)⟩
    · rintro ⟨k, z, rfl, rfl⟩
      refine Subtype.ext ?_
      show affineMap 0 R hR0.le z.1 = affineMap 0 R hR0.le (affineMap 0 1 zero_le_one z.1)
      rw [affineMap_zero_one]
  incoming k b z := rfl
  outgoing k b z := by
    have h := affineMap_affineMap (p := 0) (q := 0) (zero_le_one.trans hR) (zero_le_one.trans hR')
      z.1
    rw [mul_zero, add_zero] at h
    exact Subtype.ext h.symm

/-- A smooth map of open parts of the half-plane with complex linear derivatives, in the complex
coordinate. -/
def complexReading {U V : Opens (EuclideanHalfSpace 2)} (f : U → V) (x₀ : U) (w : ℂ) : ℂ :=
  toComplex (f ((extChartAt (𝓡∂ 2) x₀).symm (toComplex.symm w))).1.1

theorem extChartAt_symm_val {U : Opens (EuclideanHalfSpace 2)} (x₀ x : U) :
    (extChartAt (𝓡∂ 2) x₀).symm x.1.1 = x := by
  have h : extChartAt (𝓡∂ 2) x₀ = extChartAt (𝓡∂ 2) x := rfl
  rw [h]
  exact (extChartAt (𝓡∂ 2) x).left_inv (mem_extChartAt_source x)

theorem complexReading_apply {U V : Opens (EuclideanHalfSpace 2)} (f : U → V) (x₀ x : U) :
    complexReading f x₀ (toComplex x.1.1) = toComplex (f x).1.1 := by
  rw [complexReading, toComplex.symm_apply_apply, extChartAt_symm_val]

theorem differentiableAt_complexReading {U V : Opens (EuclideanHalfSpace 2)} {f : U → V} (x₀ x : U)
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (hx : 0 < x.1.1 0)
    (hJ : ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (planeI v) =
      planeI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v)) :
    DifferentiableAt ℂ (complexReading f x₀) (toComplex x.1.1) := by
  have h := hf.hasMFDerivAt.2
  have hr : range (𝓡∂ 2) ∈ 𝓝 x.1.1 :=
    mem_of_superset ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0)).mem_nhds hx)
        fun v hv => ⟨⟨v, le_of_lt hv⟩, rfl⟩
  have h' := (h : HasFDerivWithinAt _ _ _ x.1.1).hasFDerivAt hr
  have hx' : toComplex.symm (toComplex x.1.1) = x.1.1 := toComplex.symm_apply_apply _
  have hG : HasFDerivAt (complexReading f x₀) (toComplex.toContinuousLinearMap.comp
      (ContinuousLinearMap.comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x : Plane →L[ℝ] Plane)
        toComplex.symm.toContinuousLinearMap)) (toComplex x.1.1) := by
    have h2 : HasFDerivAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x f) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)
        (toComplex.symm (toComplex x.1.1)) := by
      rw [hx']
      exact h'
    exact toComplex.hasFDerivAt.comp _ (h2.comp _ toComplex.symm.hasFDerivAt)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hG.differentiableAt, ?_⟩
  have h1 : toComplex.symm Complex.I = planeI (toComplex.symm 1) := by
    rw [planeI_eq_timesI, ContinuousLinearEquiv.symm_apply_eq, toComplex_timesI,
      toComplex.apply_symm_apply, mul_one]
  rw [hG.fderiv]
  show toComplex (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (toComplex.symm Complex.I)) =
    Complex.I * toComplex (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (toComplex.symm 1))
  rw [h1, hJ, planeI_eq_timesI, toComplex_timesI]

/-- An open half-annulus is connected. -/
theorem isPreconnected_halfRing {R : ℝ} (hR : 0 < R) :
    IsPreconnected {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < R} := by
  have hc : IsPreconnected (Ioo 0 (Real.log R) ×ℂ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    (((convex_Ioo _ _).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Ioo _ _).is_linear_preimage Complex.imLm.isLinear)).isPreconnected
  convert hc.image (fun u => Complex.I * Complex.exp u)
    (continuous_const.mul Complex.continuous_exp).continuousOn
  ext w
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hw : -Complex.I * w ≠ 0 := by
      have : w ≠ 0 := fun h => by simp [h] at h0
      simpa using this
    have hn : ‖-Complex.I * w‖ = ‖w‖ := by simp
    refine ⟨Complex.log (-Complex.I * w), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_preimage, Complex.log_re, hn]
      exact ⟨Real.log_pos h1, Real.log_lt_log (by linarith) h2⟩
    · rw [mem_preimage, Complex.log_im]
      exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by simpa using h0)))
    · show Complex.I * Complex.exp (Complex.log (-Complex.I * w)) = w
      rw [Complex.exp_log hw, ← mul_assoc]
      simp
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    have hn : ‖Complex.I * Complex.exp u‖ = Real.exp u.re := by simp [Complex.norm_exp]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Complex.exp_re] using mul_pos (Real.exp_pos u.re) (Real.cos_pos_of_mem_Ioo h3)
    · rw [hn]
      exact Real.one_lt_exp_iff.2 h1
    · rw [hn]
      exact (Real.lt_log_iff_exp_lt hR).1 h2

variable {hR hR' n}

/-- Strips are connected. -/
theorem preconnectedSpace_strip : PreconnectedSpace (HalfDiscs.concentric R hR).region := by
  let γ : Icc (0 : ℝ) 1 × Ioo 1 (8 * R) → (HalfDiscs.concentric R hR).region := fun p =>
    ⟨⟨HalfPlanePolar.point (p.1, p.2), mul_nonneg (by linarith [p.2.2.1])
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.1.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le p.1.2.2))⟩, (mem_region_concentric hR).2 (by
      have h : ‖HalfPlanePolar.point (p.1, p.2)‖ = p.2 :=
        congrArg Prod.snd (HalfPlanePolar.polar_point p.1.2 (by linarith [p.2.2.1]))
      exact h.symm ▸ p.2.2)⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact HalfPlanePolar.contDiff_point.continuous.comp (by fun_prop)
  have : PreconnectedSpace (Ioo 1 (8 * R)) := Subtype.preconnectedSpace isPreconnected_Ioo
  refine ⟨(Function.Surjective.range_eq fun x => ?_) ▸ isPreconnected_range hγ⟩
  exact ⟨(⟨_, HalfPlanePolar.polar_fst_mem x.1.2⟩, ⟨_, (mem_region_concentric hR).1 x.2⟩),
    Subtype.ext (Subtype.ext (HalfPlanePolar.point_polar x.1.1))⟩

/-- Discs and annuli are compact. -/
theorem isCompact_of_isExceptional {M : Type} [TopologicalSpace M] {x : M} (hx : IsExceptional x) :
    IsCompact (connectedComponent x) := by
  rw [isCompact_iff_compactSpace]
  rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact e.symm.compactSpace
  · have h : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
      (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
    have : CompactSpace {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := isCompact_iff_compactSpace.1 h
    exact e.symm.compactSpace

/-- The points of a strip have non-compact components. -/
theorem not_isExceptional_strip (x : (HalfDiscs.concentric R hR).region) : ¬ IsExceptional x :=
  fun h => by
    have hc := isCompact_of_isExceptional h
    have := preconnectedSpace_strip (hR := hR)
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hc
    obtain ⟨y, -, hy⟩ := hc.exists_isMaxOn ⟨x, mem_univ x⟩ (f := fun y => ‖y.1.1‖)
      (continuous_subtype_val.comp continuous_subtype_val).norm.continuousOn
    have hn := (mem_region_concentric hR).1 y.2
    obtain ⟨r, h1, h2⟩ := exists_between ((one_lt_div (by linarith)).2 hn.2)
    have hr : 0 ≤ r := by linarith
    rw [lt_div_iff₀ (by linarith)] at h2
    have h3 := hy (mem_univ ⟨affineMap 0 r hr y.1, (mem_region_concentric hR).2 (by
      rw [norm_affineMap_zero]
      exact ⟨by nlinarith, h2⟩)⟩)
    have h4 : ‖(affineMap 0 r hr y.1).1‖ ≤ ‖y.1.1‖ := h3
    rw [norm_affineMap_zero] at h4
    nlinarith

/-- Strips of different lengths are not isomorphic. -/
theorem eq_of_isIso_strip
    {φ : ExtendedSimplex n → (strip s t R hR n).carrier → (strip s t R' hR' n).carrier}
    (h : SurfaceFamily.IsIso (strip s t R hR n) (strip s t R' hR' n) φ) : R = R' := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let f : (HalfDiscs.concentric R hR).region → (HalfDiscs.concentric R' hR').region := φ b
  have hf : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) f :=
    IsEmbeddingFamily.mdifferentiableAt h.isSmoothEmbedding.1 b
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let S : Set ℂ := {w | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < 8 * R}
  have hS : IsOpen S := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  -- the points of the strip with given coordinate
  have hx : ∀ w ∈ S, ∃ x : (HalfDiscs.concentric R hR).region, toComplex x.1.1 = w :=
    fun w hw => ⟨⟨⟨toComplex.symm w, hw.1.le⟩, (mem_region_concentric hR).2 (by
      rw [← norm_toComplex, toComplex.apply_symm_apply]
      exact hw.2)⟩, toComplex.apply_symm_apply w⟩
  let z : halfAnnulus := ⟨⟨!₂[2, 0], by simp⟩, by simp [EuclideanSpace.norm_eq], by
    simp [EuclideanSpace.norm_eq]; norm_num⟩
  let x₀ := (HalfDiscs.concentric R hR).incoming 0 z
  have hG : AnalyticOnNhd ℂ (complexReading f x₀) S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hS
    obtain ⟨x, rfl⟩ := hx w hw
    exact (differentiableAt_complexReading x₀ x (hf x) hw.1
      (h.holomorphic b x (not_isExceptional_strip x))).differentiableWithinAt
  have hz : ‖z.1.1‖ = 2 := by simp [z, EuclideanSpace.norm_eq]
  have hz0 : 0 < (toComplex z.1.1).im := by simp [z, toComplex_apply]
  have hGi : complexReading f x₀ =ᶠ[𝓝 (toComplex z.1.1)] id := by
    have hm : {w : ℂ | 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < 8} ∈ 𝓝 (toComplex z.1.1) :=
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))).mem_nhds
            ⟨hz0, by
              rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, norm_toComplex, hz]
              norm_num⟩
    filter_upwards [hm] with w hw
    obtain ⟨x, rfl⟩ := hx w ⟨hw.1, hw.2.1, by nlinarith [hw.2.2]⟩
    have hn := hw.2
    rw [norm_toComplex] at hn
    have h1 : (HalfDiscs.concentric R hR).incoming 0 ⟨x.1, hn⟩ = x :=
      Subtype.ext (affineMap_zero_one x.1)
    have h2 : f ((HalfDiscs.concentric R hR).incoming 0 ⟨x.1, hn⟩) =
      (HalfDiscs.concentric R' hR').incoming 0 ⟨x.1, hn⟩ := h.incoming (0 : Fin 1) b ⟨x.1, hn⟩
    rw [h1] at h2
    rw [complexReading_apply, h2]
    exact congrArg (fun y => toComplex y.1) (affineMap_zero_one x.1)
  have hS' : IsPreconnected S := isPreconnected_halfRing (by positivity)
  have he := hG.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hS'
    (z₀ := toComplex z.1.1)
    ⟨hz0, by rw [norm_toComplex, hz]; constructor <;> nlinarith⟩ hGi
  have hn := norm_affineMap_zero R hR0.le z.1
  have h0 : (affineMap 0 R hR0.le z.1).1 0 = R * 2 := by
    show (realPoint 0 + R • z.1.1) 0 = _
    simp [realPoint, z]
  have h1 := he (x := toComplex ((HalfDiscs.concentric R hR).outgoing z).1.1)
    ⟨by rw [toComplex_apply]; exact h0.symm ▸ by positivity, by
      rw [norm_toComplex]
      exact (mem_region_concentric hR).1 ((HalfDiscs.concentric R hR).outgoing z).2⟩
  have h2 : f ((HalfDiscs.concentric R hR).outgoing z) = (HalfDiscs.concentric R' hR').outgoing z :=
    h.outgoing (0 : Fin 1) b z
  rw [complexReading_apply, h2] at h1
  have h3 : ‖(affineMap 0 R' (zero_le_one.trans hR') z.1).1‖ = ‖(affineMap 0 R hR0.le z.1).1‖ :=
    congrArg norm (toComplex.injective h1)
  rw [norm_affineMap_zero, hn, hz] at h3
  linarith

end StatementNotions.OpenModuli

end
