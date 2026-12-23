/-
The circles of a flat frame are straight in its coordinate.
-/
import Canon.Lemmas.FloerApplications.Based.HS.FrameRealisation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.SlideLenses
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatFrame
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatPairs

/-!
# The flat pair of a flat frame

In the coordinate of a flat frame the circles before the slide and those of the nice model are
straight.  Each of them bounds a round disc in the plane of the pants and runs round it one way, so
the sides on which the disc lies in the coordinate tell the directions: the circles of the model run
to the left, the kept circle runs one way along its line, the old one up on one of its two lines and
down on the other.  The regions of the rectangle are rectangles, the crossings their corners.

## Main definitions

* `RefinedNotions.flatCorner`: the crossings of the model in the coordinate.

## Main results

* `RefinedNotions.IsFlatFrame.isFlatPair`: the circles are a flat pair.
* `RefinedNotions.IsFlatFrame.region_eq`, `RefinedNotions.IsFlatFrame.crossing_eq`: regions and crossings.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.BP FloerAnalysis.Isotopy FloerAnalysis.NiceModel FarFloer.Signs
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- A function that does not fall along a direction has a derivative that is not negative there. -/
theorem fderiv_nonneg_of_le {f : ℂ → ℝ} {z u : ℂ} (hf : DifferentiableAt ℝ f z)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, f z ≤ f (z + t • u)) : 0 ≤ fderiv ℝ f z u := by
  refine ge_of_tendsto
    (HasDerivAt.tendsto_slope_zero_right (hf.hasFDerivAt.hasLineDerivAt u)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  simp only [zero_add, zero_smul, add_zero]
  exact smul_nonneg (inv_nonneg.2 (le_of_lt ht0)) (sub_nonneg.2 ht)

/-- The derivative of the form of a round circle. -/
theorem fderiv_roundForm_apply (a b : ℝ) (z v : ℂ) : fderiv ℝ (roundForm a b) z v =
    2 * ((z.re - (a + b) / 2) * v.re + z.im * v.im) := by
  obtain ⟨-, h1, hI⟩ := fderiv_roundForm a b z
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h1, hI, smul_eq_mul, smul_eq_mul]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {K : Set S}
  {B : SlideFrame S d K} {e δ : ℝ} {E : ℂ → ℂ} {χ : OpenPartialHomeomorph S ℂ}

/-- The coordinate in the plane of the pants. -/
theorem IsFlatFrame.symm_apply (h : IsFlatFrame B e δ E χ) {z : ℂ} (hz : z ∈ flatWindow δ) :
    χ.symm z = B.chart (E z) := by
  rw [← χ.left_inv (h.mem_source z hz), h.apply_eq z hz]

/-- **A circle runs round its disc one way.**  Numbers of one sign, positive for the round
parametrisation, compare the velocity of a circle in the coordinate with the derivative of the form
that is negative on its disc. -/
theorem IsFlatFrame.exists_turn (h : IsFlatFrame B e δ E χ) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {a b : ℝ} (hab : a < b)
    (hr : range c ⊆ B.chart '' roundCircle a b) (hw : roundCircle a b ⊆ B.domain) :
    ∃ A : Circle → ℝ, (∀ s t, 0 < A s * A t) ∧ (c = B.chart ∘ roundCurve a b → ∀ s, 0 < A s) ∧
      ∀ s, ∀ z ∈ flatWindow δ, c s = χ.symm z → chartVelocity χ c s ≠ 0 ∧
        ∃ p > 0, ∀ u, p * signedArea u (chartVelocity χ c s) =
          A s * fderiv ℝ (fun w => roundForm a b (E w)) z u := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
    hc.contMDiff.comp contMDiff_circleExp
  obtain ⟨q, hq, hqe, -⟩ := B.isDisc.exists_lift hc.contMDiff
  have hq0 : ∀ θ, q θ ∈ roundCircle a b ∧ B.chart (q θ) = c (Circle.exp θ) := fun θ => by
    obtain ⟨w, hw1, hw2⟩ := hr (mem_range_self (Circle.exp θ))
    rw [hqe θ w (hw hw1) hw2.symm]
    exact ⟨hw1, hw2⟩
  have hqd : ∀ θ, HasDerivAt q (deriv q θ) θ := fun θ =>
    ((hq θ ⟨_, hw (hq0 θ).1, (hq0 θ).2⟩).differentiableAt (by simp)).hasDerivAt
  have hqc : Continuous (deriv q) := by
    have h1 : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.2 fun θ => hq θ ⟨_, hw (hq0 θ).1, (hq0 θ).2⟩
    exact h1.continuous_deriv (by simp)
  -- the velocity is along the circle
  have htan : ∀ θ, ((q θ).re - (a + b) / 2) * (deriv q θ).re + (q θ).im * (deriv q θ).im = 0 :=
    fun θ => by
      have h1 := (((fderiv_roundForm a b (q θ)).1.differentiable (by simp)
        (q θ)).hasFDerivAt.comp_hasDerivAt θ (hqd θ)).unique
          ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun φ =>
            (hq0 φ).1))
      rw [fderiv_roundForm_apply] at h1
      linarith
  have hnorm : ∀ θ, ((q θ).re - (a + b) / 2) ^ 2 + (q θ).im ^ 2 = ((b - a) / 2) ^ 2 := fun θ => by
    have h1 : roundForm a b (q θ) = 0 := (hq0 θ).1
    rw [roundForm_eq] at h1
    linear_combination h1
  have hpos : 0 < ((b - a) / 2) ^ 2 := by have := sub_pos.2 hab; positivity
  set A : ℝ → ℝ := fun θ => signedArea (q θ - ((a + b) / 2 : ℝ)) (deriv q θ) with hA
  have hA1 : ∀ θ, A θ = ((q θ).re - (a + b) / 2) * (deriv q θ).im - (q θ).im * (deriv q θ).re :=
    fun θ => by simp [hA, signedArea]
  have hA0 : ∀ θ, A θ ≠ 0 := fun θ h0 => by
    have h1 : deriv q θ = 0 := by
      rw [hA1] at h0
      have h2 := htan θ
      have h3 := hnorm θ
      have h4 : ((b - a) / 2) ^ 2 * (deriv q θ).re = 0 := by
        rw [← h3]
        linear_combination ((q θ).re - (a + b) / 2) * h2 - (q θ).im * h0
      have h5 : ((b - a) / 2) ^ 2 * (deriv q θ).im = 0 := by
        rw [← h3]
        linear_combination (q θ).im * h2 + ((q θ).re - (a + b) / 2) * h0
      exact Complex.ext ((mul_eq_zero.1 h4).resolve_left hpos.ne')
        ((mul_eq_zero.1 h5).resolve_left hpos.ne')
    refine FloerTheory.BorderedUniqueness.velocity_ne_zero hc (Circle.exp θ) ?_
    have h2 : HasDerivAt (fun φ => q (θ + φ)) (deriv q θ) 0 :=
      HasDerivAt.comp_const_add θ 0 (by rw [add_zero]; exact hqd θ)
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B.chart (q (θ + 0))
    have h3 : velocity c (Circle.exp θ) = L (deriv q θ) :=
      B.isDisc.velocity_eq (σ := fun φ => q (θ + φ)) (hw (hq0 _).1) h2
        (Eventually.of_forall fun φ => by
          show c (Circle.exp θ * Circle.exp φ) = B.chart (q (θ + φ))
          rw [← Circle.exp_add, (hq0 _).2])
    rw [h3, h1, map_zero]
  have hAc : Continuous A := by
    have h1 : Continuous q := continuous_iff_continuousAt.2 fun θ => (hqd θ).continuousAt
    rw [show A = _ from funext hA1]
    fun_prop
  have hAs : ∀ θ θ', 0 < A θ * A θ' := fun θ θ' => by
    by_contra h0
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range A := by
      rcases lt_or_gt_of_ne (hA0 θ) with h1 | h1
      · exact mem_range_of_exists_le_of_exists_ge hAc ⟨θ, h1.le⟩
          ⟨θ', not_lt.1 fun h2 => h0 (mul_pos_of_neg_of_neg h1 h2)⟩
      · exact mem_range_of_exists_le_of_exists_ge hAc
          ⟨θ', not_lt.1 fun h2 => h0 (mul_pos h1 h2)⟩ ⟨θ, h1.le⟩
    exact hA0 t ht
  refine ⟨fun s => A (Complex.arg s), fun s t => hAs _ _, fun hround s => ?_, fun s z hz hs => ?_⟩
  · set θ := Complex.arg s
    have h1 : ∀ φ, q φ = roundCurve a b (Circle.exp φ) := fun φ =>
      hqe φ _ (hw (roundForm_roundCurve a b _)) (by rw [hround, comp_apply])
    have h2 : HasDerivAt q (((b - a) / 2 : ℝ) * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
      rw [show q = fun φ : ℝ => ((a + b) / 2 : ℝ) + ((b - a) / 2 : ℝ) *
        Complex.exp (φ * Complex.I) from funext fun φ => by rw [h1, roundCurve, Circle.coe_exp]]
      exact ((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_mul _).const_add _
        |>.congr_deriv (by simp)
    have h3 := hnorm θ
    have h4 : deriv q θ = Complex.I * (q θ - ((a + b) / 2 : ℝ)) := by
      rw [h2.deriv, h1, roundCurve, Circle.coe_exp]
      ring
    show 0 < A θ
    rw [hA1, h4]
    refine lt_of_lt_of_eq hpos ?_
    rw [← h3]
    simp
    ring
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg s := ⟨_, rfl⟩
    have hes : Circle.exp θ = s := by rw [hθ, Circle.exp_arg]
    have hsrc : c s ∈ χ.source := by
      rw [hs, h.symm_apply hz]
      exact h.mem_source z hz
    have hχ : χ (c s) = z := by rw [hs, h.symm_apply hz, h.apply_eq z hz]
    have hd := hasDerivAt_chart_circle hexp h.chart_mem hsrc
    have hEz : DifferentiableAt ℝ E z := (h.isFlatRing.contDiffOn.contDiffAt
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)).differentiableAt (by simp)
    have hEq : q θ = E z := hqe θ _ (B.window_subset (thickened_subset_window B
      (h.isFlatRing.mapsTo hz))) (by rw [hes, hs, h.symm_apply hz])
    -- the lift in flat coordinates
    have hv : fderiv ℝ E z (chartVelocity χ c s) = deriv q θ := by
      have h1 : HasDerivAt (fun φ => q (θ + φ)) (deriv q θ) 0 :=
        HasDerivAt.comp_const_add θ 0 (by rw [add_zero]; exact hqd θ)
      refine (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hEz.hasFDerivAt hd (by simp [hχ])).unique
        (h1.congr_of_eventuallyEq ?_)
      have h2 : ContinuousAt (fun φ : ℝ => c (s * Circle.exp φ)) 0 :=
        (hc.contMDiff.continuous.comp (continuous_const.mul Circle.exp.continuous)).continuousAt
      have h3 : c (s * Circle.exp 0) ∈ χ.source := by simpa using hsrc
      have h6 : χ (c (s * Circle.exp 0)) ∈ flatWindow δ := by
        rwa [Circle.exp_zero, mul_one, hχ]
      filter_upwards [h2.eventually_mem (χ.open_source.mem_nhds h3), hd.continuousAt.eventually_mem
        ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds h6)] with φ h4 h5
      refine (hqe _ _ (B.window_subset (thickened_subset_window B
        (h.isFlatRing.mapsTo h5))) ?_).symm
      rw [← h.symm_apply h5, χ.left_inv h4, ← hes, Circle.exp_add]
    have hne : deriv q θ ≠ 0 := fun h0 => hA0 θ (by rw [hA1, h0]; simp)
    refine ⟨fun h0 => hne (by rw [← hv, h0, map_zero]), 2 * (((b - a) / 2) ^ 2 *
      (fderiv ℝ E z).det), mul_pos two_pos (mul_pos hpos (h.isFlatRing.det_pos z hz)), fun u => ?_⟩
    have h1 : fderiv ℝ (fun w => roundForm a b (E w)) z u =
        2 * (((E z).re - (a + b) / 2) * (fderiv ℝ E z u).re + (E z).im * (fderiv ℝ E z u).im) := by
      rw [← fderiv_roundForm_apply, fderiv_fun_comp z ((fderiv_roundForm a b (E z)).1.differentiable
        (by simp) _) hEz, ContinuousLinearMap.comp_apply]
    have h2 := signedArea_map_eq (fderiv ℝ E z) u (chartVelocity χ c s)
    rw [hv] at h2
    show _ = A (Complex.arg s) * _
    rw [h1, ← hθ, hA1, hEq, mul_assoc, mul_assoc, ← h2, ← hnorm θ, hEq, signedArea]
    have h3 := htan θ
    rw [hEq] at h3
    linear_combination (2 * ((fderiv ℝ E z u).re * (E z).im -
      (fderiv ℝ E z u).im * ((E z).re - (a + b) / 2))) * h3

/-- The signs of the forms in flat coordinates. -/
theorem IsFlatRing.signs {p : PantsShape} {ε : ℝ} (h : IsFlatRing p e ε δ E) (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ flatWindow δ) : (1 < z.re → 0 < p.keptForm (E z)) ∧
      (0 < z.re → z.re < 2 → 0 < p.oldForm (E z)) ∧ (0 < z.im → 0 < p.innerForm e (E z)) ∧
      (z.im < 1 → p.outerForm e (E z) < 0) := by
  obtain ⟨hA, hB, hG, hK⟩ := p.continuous_forms e
  have h0 : (⟨3 / 2, 1 / 2⟩ : ℂ) ∈ flatWindow δ :=
    ⟨⟨by show -δ < 3 / 2; linarith, by show (3 / 2 : ℝ) < 2 + δ; linarith⟩,
      by show -δ < 1 / 2; linarith, by show (1 / 2 : ℝ) < 1 + δ; linarith⟩
  obtain ⟨-, h1, h2, h3, h4⟩ : E ⟨3 / 2, 1 / 2⟩ ∈ p.planeRegion e .upper :=
    h.image_upper ▸ mem_image_of_mem E ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  have hconv : Convex ℝ (flatWindow δ) := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have key : ∀ {f : ℂ → ℝ} {U : Set ℂ}, Continuous f → Convex ℝ U →
      (∀ w ∈ flatWindow δ ∩ U, f (E w) ≠ 0) → (⟨3 / 2, 1 / 2⟩ : ℂ) ∈ U → z ∈ U →
        0 < f (E z) * f (E ⟨3 / 2, 1 / 2⟩) := fun {f U} hf hU hne h5 h6 =>
    CornerChart.mul_pos_of_isPreconnected (hconv.inter hU).isPreconnected
      (hf.comp_continuousOn (h.contDiffOn.continuousOn.mono inter_subset_left)) hne ⟨hz, h6⟩
        ⟨h0, h5⟩
  refine ⟨fun hr => ?_, fun hr hr' => ?_, fun hi => ?_, fun hi => ?_⟩
  · refine (pos_iff_pos_of_mul_pos (key hA (convex_halfSpace_re_gt 1) (fun w hw hf => ?_)
      (by norm_num) hr)).2 h3
    have h5 : 1 < w.re := hw.2
    rcases (h.keptForm_eq_zero_iff w hw.1).1 hf with h6 | h6 <;> linarith
  · refine (pos_iff_pos_of_mul_pos (key hB ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_re_lt 2)) (fun w hw hf => ?_) (by norm_num) ⟨hr, hr'⟩)).2 h4
    have h5 : 0 < w.re ∧ w.re < 2 := hw.2
    rcases (h.oldForm_eq_zero_iff w hw.1).1 hf with h6 | h6 <;> linarith
  · refine (pos_iff_pos_of_mul_pos (key hK (convex_halfSpace_im_gt 0) (fun w hw hf => ?_)
      (by norm_num) hi)).2 h2
    have h5 : 0 < w.im := hw.2
    linarith [(h.innerForm_eq_zero_iff w hw.1).1 hf]
  · refine (neg_iff_neg_of_mul_pos (key hG (convex_halfSpace_im_lt 1) (fun w hw hf => ?_)
      (by norm_num) hi)).2 h1
    have h5 : w.im < 1 := hw.2
    linarith [(h.outerForm_eq_zero_iff w hw.1).1 hf]

/-- Smooth functions do not fall in flat coordinates along directions in which they grow. -/
theorem IsFlatRing.fderiv_nonneg {p : PantsShape} {ε : ℝ} (h : IsFlatRing p e ε δ E) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {z u : ℂ} (hz : z ∈ flatWindow δ)
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, z + t • u ∈ flatWindow δ → f (E z) ≤ f (E (z + t • u))) :
    0 ≤ fderiv ℝ (fun w => f (E w)) z u := by
  have ho : flatWindow δ ∈ 𝓝 (z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz
  have hc : ContinuousAt (fun t : ℝ => z + t • u) 0 := by fun_prop
  refine fderiv_nonneg_of_le (((hf.comp_contDiffOn h.contDiffOn).contDiffAt
    ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)).differentiableAt (by simp)) ?_
  filter_upwards [nhdsWithin_le_nhds (hc.eventually_mem ho), Ioo_mem_nhdsGT one_pos] with t h1 h2
  exact hu t h2 h1

/-- Smooth functions that are constant in flat coordinates along a direction. -/
theorem IsFlatRing.fderiv_eq_zero {p : PantsShape} {ε : ℝ} (h : IsFlatRing p e ε δ E) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {z u : ℂ} (hz : z ∈ flatWindow δ)
    (hu : ∀ t : ℝ, z + t • u ∈ flatWindow δ → f (E (z + t • u)) = f (E z)) :
    fderiv ℝ (fun w => f (E w)) z u = 0 := by
  refine le_antisymm ?_ (h.fderiv_nonneg hf hz fun t _ ht => (hu t ht).ge)
  have h1 := h.fderiv_nonneg hf (u := -u) hz fun t _ ht => by
    rw [smul_neg, ← neg_smul] at ht ⊢
    exact (hu (-t) ht).ge
  rwa [map_neg, neg_nonneg] at h1

/-- The corners of the two squares in flat coordinates, at the crossings of the nice model. -/
def flatCorner (c : Kind × Bool) : ℂ :=
  ⟨if c.1 = .p ∨ c.1 = .e then if c.2 then 1 else 1 / 2 else if c.2 then 2 else 0,
    if c.1 = .p ∨ c.1 = .q then 1 else 0⟩

/-- The corners are in the window. -/
theorem flatCorner_mem (hδ : 0 < δ) (c : Kind × Bool) : flatCorner c ∈ flatWindow δ := by
  obtain ⟨k, b⟩ := c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases k <;> cases b <;> simp [flatCorner] <;> linarith

/-- Two round circles with different centres meet at one height up to the sign. -/
theorem re_eq_and_sq_im_eq {x y x' y' : ℝ} (hne : x + y ≠ x' + y') {w w' : ℂ}
    (h1 : roundForm x y w = 0) (h2 : roundForm x' y' w = 0) (h1' : roundForm x y w' = 0)
    (h2' : roundForm x' y' w' = 0) : w.re = w'.re ∧ w.im ^ 2 = w'.im ^ 2 := by
  rw [roundForm_eq] at h1 h2 h1' h2'
  have hre : w.re = w'.re := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hne) ?_
    linear_combination h2 - h1 - h2' + h1'
  refine ⟨hre, ?_⟩
  rw [hre] at h1
  linear_combination h1 - h1'

/-- **The crossings in flat coordinates.** -/
theorem IsFlatRing.exists_eq_flatCorner {p : PantsShape} {ε : ℝ} (h : IsFlatRing p e ε δ E)
    (hδ : 0 < δ) (he : p.IsPictureSmall e ε) {k : Kind} {w : ℂ}
    (h1 : roundForm (p.lowerEnds k).1 (p.lowerEnds k).2 w = 0)
    (h2 : roundForm (p.upperEnds e k).1 (p.upperEnds e k).2 w = 0) :
    ∃ b : Bool, (if b then w.im < 0 else 0 < w.im) ∧ w = E (flatCorner (k, b)) := by
  have := he.pos; have := he.old; have := he.kept; have := he.gap
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have hne : (p.lowerEnds k).1 + (p.lowerEnds k).2 ≠
      (p.upperEnds e k).1 + (p.upperEnds e k).2 := by
    cases k <;> simp only [PantsShape.lowerEnds, PantsShape.upperEnds] <;> intro h0 <;> linarith
  obtain ⟨P, -, hP, -⟩ := he.exists_planeCrossings
  obtain ⟨hP1, hP2, hP3⟩ := hP (k, true)
  replace hP1 : (P (k, true)).im < 0 := hP1
  -- the corners are crossings
  have hcorner : ∀ b, roundForm (p.lowerEnds k).1 (p.lowerEnds k).2 (E (flatCorner (k, b))) = 0 ∧
      roundForm (p.upperEnds e k).1 (p.upperEnds e k).2 (E (flatCorner (k, b))) = 0 := fun b => by
    have hm := flatCorner_mem hδ (k, b)
    have hA := (h.keptForm_eq_zero_iff _ hm).2
    have hB := (h.oldForm_eq_zero_iff _ hm).2
    have hK := (h.innerForm_eq_zero_iff _ hm).2
    have hG := (h.outerForm_eq_zero_iff _ hm).2
    cases k
    case p => exact ⟨hA (by cases b <;> simp [flatCorner]), hG (by simp [flatCorner])⟩
    case q => exact ⟨hB (by cases b <;> simp [flatCorner]), hG (by simp [flatCorner])⟩
    case e => exact ⟨hA (by cases b <;> simp [flatCorner]), hK (by simp [flatCorner])⟩
    case f => exact ⟨hB (by cases b <;> simp [flatCorner]), hK (by simp [flatCorner])⟩
  have him : ∀ {v : ℂ}, roundForm (p.lowerEnds k).1 (p.lowerEnds k).2 v = 0 →
      roundForm (p.upperEnds e k).1 (p.upperEnds e k).2 v = 0 → v.im ≠ 0 := fun hv hv' h0 => by
    have h3 := (re_eq_and_sq_im_eq hne hv hv' hP2 hP3).2
    rw [h0, zero_pow two_ne_zero] at h3
    exact hP1.ne (pow_eq_zero_iff two_ne_zero |>.1 h3.symm)
  have hsign : ∀ b : Bool, if b then (E (flatCorner (k, b))).im < 0
      else 0 < (E (flatCorner (k, b))).im := fun b => by
    have hc := h.contDiffOn.continuousOn.continuousWithinAt (flatCorner_mem hδ (k, b))
    have h0 := him (hcorner b).1 (hcorner b).2
    cases b
    · have h3 : flatCorner (k, false) ∈ closure (Ioo 0 (1 / 2) ×ℂ Ioo (0 : ℝ) 1) := by
        rw [Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo zero_ne_one]
        refine ⟨?_, ?_⟩ <;> cases k <;> simp [flatCorner]
      refine lt_of_le_of_ne ?_ h0.symm
      refine closure_minimal ?_ (isClosed_Ici.preimage Complex.continuous_im)
        ((hc.mono fun v hv => ?_).mem_closure_image h3)
      · rw [h.image_lower]
        exact fun v hv => hv.1.le
      · exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, by linarith [hv.2.1],
          by linarith [hv.2.2]⟩
    · have h3 : flatCorner (k, true) ∈ closure (Ioo 1 2 ×ℂ Ioo (0 : ℝ) 1) := by
        rw [Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo zero_ne_one]
        refine ⟨?_, ?_⟩ <;> cases k <;> simp [flatCorner]
      refine lt_of_le_of_ne ?_ h0
      refine closure_minimal ?_ (isClosed_Iic.preimage Complex.continuous_im)
        ((hc.mono fun v hv => ?_).mem_closure_image h3)
      · rw [h.image_upper]
        exact fun v hv => hv.1.le
      · exact ⟨⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩, by linarith [hv.2.1],
          by linarith [hv.2.2]⟩
  have heq : ∀ b : Bool, (if b then w.im < 0 else 0 < w.im) → w = E (flatCorner (k, b)) :=
    fun b hb => by
      obtain ⟨h3, h4⟩ := re_eq_and_sq_im_eq hne h1 h2 (hcorner b).1 (hcorner b).2
      refine Complex.ext h3 ?_
      have h5 := hsign b
      cases b
      · exact (pow_left_inj₀ hb.le h5.le two_ne_zero).1 h4
      · exact neg_injective ((pow_left_inj₀ (neg_pos.2 hb).le (neg_pos.2 h5).le two_ne_zero).1
          (by rwa [neg_sq, neg_sq]))
  rcases lt_or_gt_of_ne (him h1 h2) with h3 | h3
  exacts [⟨true, h3, heq true h3⟩, ⟨false, h3, heq false h3⟩]

section Pair

variable (h : IsFlatFrame B e δ E χ)
include h

/-- A round circle in flat coordinates. -/
theorem IsFlatFrame.symm_mem_iff {a b : ℝ} (hw : roundCircle a b ⊆ B.window) {z : ℂ}
    (hz : z ∈ flatWindow δ) : χ.symm z ∈ B.chart '' roundCircle a b ↔ roundForm a b (E z) = 0 := by
  rw [h.symm_apply hz]
  exact B.isDisc.injOn.mem_image_iff (hw.trans B.window_subset)
    (B.window_subset (thickened_subset_window B (h.isFlatRing.mapsTo hz)))

/-- The window of the coordinate is in that of the frame. -/
theorem IsFlatFrame.image_flatWindow_subset : χ.symm '' flatWindow δ ⊆ B.chart '' B.window := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨E z, thickened_subset_window B (h.isFlatRing.mapsTo hz), (h.symm_apply hz).symm⟩

variable [CompactSpace S] (hδ : 0 < δ) (he : B.shape.IsPictureSmall e (frameMargin B))
  (heδ : e < B.δ)
include hδ he heδ

/-- **The circles of a flat frame are a flat pair.** -/
theorem IsFlatFrame.isFlatPair : IsFlatPair B.coreCurve (niceAt B e 1) B.kept B.slid δ χ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨o1, o2, o3⟩, hwo, hwi⟩ := niceAt_ends he.pos heδ h1
  have hro := range_roundCurve (o1.trans (o2.trans o3))
  have hri := range_roundCurve o2
  rw [hro] at hwo
  rw [hri] at hwi
  simp only [sub_self, zero_mul, zero_add, one_mul] at o1 o2 o3 hro hri hwo hwi
  have hout : niceAt B e 1 B.slid =
      B.chart ∘ roundCurve (B.shape.oldLeft + e) (B.shape.keptRight - e) := by
    rw [niceAt, if_pos rfl]
    simp
  have hinn : niceAt B e 1 B.kept =
      B.chart ∘ roundCurve (B.shape.oldRight - e) (B.shape.keptRight - 2 * e) := by
    rw [niceAt, if_neg B.kept_ne, if_pos rfl]
    simp
  obtain ⟨hso, hsk⟩ := range_coreCurve_round (B := B)
  obtain ⟨hcwo, hcwk⟩ := roundCircle_core_subset_window (B := B)
  have hrest : ∀ k, k ≠ B.kept → k ≠ B.slid →
      Disjoint (range (B.coreCurve k) ∪ range (niceAt B e 1 k)) (B.chart '' B.window) :=
    fun k k1 k2 => by
      rw [range_coreCurve_band, niceAt, if_neg k2, if_neg k1]
      exact (B.disjoint_bandCurve_window (by simp) k1 k2).union_left
        (B.disjoint_bandCurve_window (abs_niceWave h1) k1 k2)
  have hmem : flatWindow δ ⊆ χ.target := fun z hz => by
    rw [← h.apply_eq z hz]
    exact χ.map_source (h.mem_source z hz)
  -- the vertical velocities
  have side : ∀ {l : Fin d} {a b : ℝ}, a < b → range (B.coreCurve l) = B.chart '' roundCircle a b →
      roundCircle a b ⊆ B.window → ∃ A : Circle → ℝ, (∀ s t, 0 < A s * A t) ∧
        ∀ s, ∀ z ∈ flatWindow δ, χ.symm z = B.coreCurve l s →
          fderiv ℝ (fun w => roundForm a b (E w)) z Complex.I = 0 →
          (chartVelocity χ (B.coreCurve l) s).im ≠ 0 ∧
            ∃ p > 0, p * (chartVelocity χ (B.coreCurve l) s).im =
              A s * fderiv ℝ (fun w => roundForm a b (E w)) z 1 := fun {l a b} hab hc hw => by
    obtain ⟨A, hA, -, hT⟩ := h.exists_turn (B.isSmoothEmbedding_coreCurve l) hab hc.subset
      (hw.trans B.window_subset)
    refine ⟨A, hA, fun s z hz hs h0 => ?_⟩
    obtain ⟨hne, p, hp, hu⟩ := hT s z hz hs.symm
    have h2 := hu Complex.I
    have h3 := hu 1
    rw [h0, mul_zero] at h2
    simp only [signedArea, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_mul,
      one_mul, zero_sub, sub_zero] at h2 h3
    exact ⟨fun h4 => hne (Complex.ext (neg_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hp.ne')) h4),
      p, hp, h3⟩
  refine ⟨B.kept_ne, hδ, h.chart_mem, hmem, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, ?_, ?_, fun k k1 k2 =>
      (hrest k k1 k2).mono_right h.image_flatWindow_subset, ?_, ?_, ?_⟩
  · rw [hsk, h.symm_mem_iff hcwk hz]
    exact h.isFlatRing.keptForm_eq_zero_iff z hz
  · rw [hso, h.symm_mem_iff hcwo hz]
    exact h.isFlatRing.oldForm_eq_zero_iff z hz
  · rw [hinn, range_comp, hri, h.symm_mem_iff hwi hz]
    exact h.isFlatRing.innerForm_eq_zero_iff z hz
  · rw [hout, range_comp, hro, h.symm_mem_iff hwo hz]
    exact h.isFlatRing.outerForm_eq_zero_iff z hz
  · rintro j k s t hj hk hst
    have key : ∀ c : Kind, B.coreCurve j s ∈
        B.chart '' roundCircle (B.shape.lowerEnds c).1 (B.shape.lowerEnds c).2 →
        niceAt B e 1 k t ∈
          B.chart '' roundCircle (B.shape.upperEnds e c).1 (B.shape.upperEnds e c).2 →
        B.coreCurve j s ∈ χ.symm '' flatWindow δ := fun c h2 h3 => by
      obtain ⟨w, hw, h2⟩ := h2
      obtain ⟨v, hv, h3⟩ := h3
      obtain rfl : w = v := B.isDisc.injOn (B.window_subset (by cases c <;> first
        | exact hcwk hw
        | exact hcwo hw)) (B.window_subset (by cases c <;> first
        | exact hwo hv
        | exact hwi hv)) (h2.trans (hst.trans h3.symm))
      obtain ⟨b, -, rfl⟩ := h.isFlatRing.exists_eq_flatCorner hδ he hw hv
      have hm := flatCorner_mem hδ (c, b)
      exact ⟨_, hm, (h.symm_apply hm).trans h2⟩
    have h2 := mem_range_self (f := B.coreCurve j) s
    have h3 := mem_range_self (f := niceAt B e 1 k) t
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · rw [hsk] at h2
      rw [hinn, range_comp, hri] at h3
      exact key .e h2 (by rwa [hinn])
    · rw [hsk] at h2
      rw [hout, range_comp, hro] at h3
      exact key .p h2 (by rwa [hout])
    · rw [hso] at h2
      rw [hinn, range_comp, hri] at h3
      exact key .f h2 (by rwa [hinn])
    · rw [hso] at h2
      rw [hout, range_comp, hro] at h3
      exact key .q h2 (by rwa [hout])
  · intro j k s t hst
    have hin : ∀ {l}, (l = B.kept ∨ l = B.slid) →
        range (B.coreCurve l) ∪ range (niceAt B e 1 l) ⊆ B.chart '' B.window := fun hl => by
      refine union_subset ?_ (range_niceAt_subset he.pos heδ h1 hl)
      rcases hl with rfl | rfl
      exacts [hsk.trans_subset (image_mono hcwk), hso.trans_subset (image_mono hcwo)]
    by_cases hj : j = B.kept ∨ j = B.slid <;> by_cases hk : k = B.kept ∨ k = B.slid
    · exact .inr ⟨hj, hk⟩
    · exact absurd (hin hj (.inl ⟨s, rfl⟩)) (disjoint_left.1
        (hrest k (not_or.1 hk).1 (not_or.1 hk).2) (.inr ⟨t, hst.symm⟩))
    · exact absurd (hin hk (.inr ⟨t, rfl⟩)) (disjoint_left.1
        (hrest j (not_or.1 hj).1 (not_or.1 hj).2) (.inl ⟨s, hst⟩))
    · have h2 := mem_range_self (f := B.coreCurve j) s
      have h3 := mem_range_self (f := niceAt B e 1 k) t
      rw [range_coreCurve_band, B.isBandFamily_shell.range_bandCurve] at h2
      rw [niceAt, if_neg (not_or.1 hk).2, if_neg (not_or.1 hk).1,
        B.isBandFamily_shell.range_bandCurve] at h3
      obtain ⟨θ, h2⟩ := h2
      obtain ⟨φ, h3⟩ := h3
      refine .inl (B.isBandFamily_shell.eq_of_apply_eq j k (θ, wave 0 θ)
        (φ, wave (1 * (1 / 8), 0) φ) ((abs_wave_le _ θ).trans_lt (by simp))
        ((abs_wave_le _ φ).trans_lt (abs_niceWave h1)) (h2.trans (hst.trans ?_)))
      rw [niceAt, if_neg (not_or.1 hk).2, if_neg (not_or.1 hk).1]
      exact h3.symm
  · rintro k s hk ⟨z, hz, hzs⟩
    have hsm := ((niceAt_spec he.pos heδ h1).1 k).1
    -- the velocity from the derivative of the form
    have key : ∀ {a b : ℝ}, a < b → niceAt B e 1 k = B.chart ∘ roundCurve a b →
        roundCircle a b ⊆ B.window → 0 ≤ fderiv ℝ (fun w => roundForm a b (E w)) z Complex.I →
        fderiv ℝ (fun w => roundForm a b (E w)) z 1 = 0 →
        (chartVelocity χ (niceAt B e 1 k) s).re < 0 := fun {a b} hab hc hw hI h0 => by
      obtain ⟨A, -, hA, hT⟩ := h.exists_turn hsm hab (by rw [hc, range_comp, range_roundCurve hab])
        (hw.trans B.window_subset)
      obtain ⟨hne, p, hp, hu⟩ := hT s z hz hzs.symm
      have h2 := hu Complex.I
      have h3 := hu 1
      rw [h0, mul_zero] at h3
      simp only [signedArea, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_mul,
        one_mul, zero_sub, sub_zero] at h2 h3
      have h4 := (mul_eq_zero.1 h3).resolve_left hp.ne'
      refine lt_of_le_of_ne ?_ fun h5 => hne (Complex.ext h5 h4)
      have h5 := mul_nonneg (hA hc s).le hI
      rw [← h2] at h5
      linarith [nonneg_of_mul_nonneg_right h5 hp]
    rcases hk with rfl | rfl
    · have hz0 : z.im = 0 := (h.isFlatRing.innerForm_eq_zero_iff z hz).1
        ((h.symm_mem_iff hwi hz).1 (by
          rw [hzs, ← hri, ← range_comp, ← hinn]
          exact mem_range_self s))
      have hf0 := (h.isFlatRing.innerForm_eq_zero_iff z hz).2 hz0
      refine key o2 hinn hwi (h.isFlatRing.fderiv_nonneg (fderiv_roundForm _ _ 0).1 hz
        fun t ht hm => ?_) (h.isFlatRing.fderiv_eq_zero (fderiv_roundForm _ _ 0).1 hz
          fun t hm => ?_)
      · exact hf0.trans_le ((h.isFlatRing.signs hδ hm).2.2.1 (by simpa [hz0] using ht.1)).le
      · exact ((h.isFlatRing.innerForm_eq_zero_iff _ hm).2 (by simp [hz0])).trans hf0.symm
    · have hz0 : z.im = 1 := (h.isFlatRing.outerForm_eq_zero_iff z hz).1
        ((h.symm_mem_iff hwo hz).1 (by
          rw [hzs, ← hro, ← range_comp, ← hout]
          exact mem_range_self s))
      have hf0 := (h.isFlatRing.outerForm_eq_zero_iff z hz).2 hz0
      refine key (o1.trans (o2.trans o3)) hout hwo ?_
        (h.isFlatRing.fderiv_eq_zero (fderiv_roundForm _ _ 0).1 hz fun t hm => ?_)
      · have h2 := h.isFlatRing.fderiv_nonneg (fderiv_roundForm (B.shape.oldLeft + e)
          (B.shape.keptRight - e) 0).1.neg (u := -Complex.I) hz fun t ht hm =>
            neg_le_neg (((h.isFlatRing.signs hδ hm).2.2.2 (by simpa [hz0] using ht.1)).le.trans_eq
              hf0.symm)
        simpa [fderiv_fun_neg] using h2
      · exact ((h.isFlatRing.outerForm_eq_zero_iff _ hm).2 (by simp [hz0])).trans hf0.symm
  · rintro s t ⟨z, hz, hzs⟩ ⟨w, hw, hwt⟩ hs ht
    obtain ⟨A, hA, hT⟩ := side B.shape.kept_lt hsk hcwk
    rw [← hzs, χ.right_inv (hmem hz)] at hs
    rw [← hwt, χ.right_inv (hmem hw)] at ht
    have h2 : ∀ {v : ℂ}, v ∈ flatWindow δ → v.re = 1 →
        0 ≤ fderiv ℝ (fun w => B.shape.keptForm (E w)) v 1 ∧
          fderiv ℝ (fun w => B.shape.keptForm (E w)) v Complex.I = 0 := fun hv hv1 => by
      have hf0 := (h.isFlatRing.keptForm_eq_zero_iff _ hv).2 (.inr hv1)
      exact ⟨h.isFlatRing.fderiv_nonneg (fderiv_roundForm _ _ 0).1 hv fun t ht hm =>
          hf0.trans_le ((h.isFlatRing.signs hδ hm).1 (by simpa [hv1] using ht.1)).le,
        h.isFlatRing.fderiv_eq_zero (fderiv_roundForm _ _ 0).1 hv fun t hm =>
          ((h.isFlatRing.keptForm_eq_zero_iff _ hm).2 (.inr (by simp [hv1]))).trans hf0.symm⟩
    obtain ⟨h3, p, hp, h4⟩ := hT s z hz hzs (h2 hz hs).2
    obtain ⟨h5, q, hq, h6⟩ := hT t w hw hwt (h2 hw ht).2
    refine lt_of_le_of_ne ?_ (mul_ne_zero h3 h5).symm
    refine nonneg_of_mul_nonneg_right (b := _) (?_ : 0 ≤ p * q * _) (mul_pos hp hq)
    rw [mul_mul_mul_comm, h4, h6, mul_mul_mul_comm]
    exact mul_nonneg (hA s t).le (mul_nonneg (h2 hz hs).1 (h2 hw ht).1)
  · rintro s t ⟨z, hz, hzs⟩ ⟨w, hw, hwt⟩ hs ht
    obtain ⟨A, hA, hT⟩ := side B.shape.old_lt hso hcwo
    rw [← hzs, χ.right_inv (hmem hz)] at hs
    rw [← hwt, χ.right_inv (hmem hw)] at ht
    have h2 : ∀ {v : ℂ}, v ∈ flatWindow δ → v.re = 0 ∨ v.re = 2 →
        fderiv ℝ (fun w => B.shape.oldForm (E w)) v Complex.I = 0 := fun hv hv1 =>
      h.isFlatRing.fderiv_eq_zero (fderiv_roundForm _ _ 0).1 hv fun t hm =>
        ((h.isFlatRing.oldForm_eq_zero_iff _ hm).2 (by simpa using hv1)).trans
          ((h.isFlatRing.oldForm_eq_zero_iff _ hv).2 hv1).symm
    obtain ⟨h3, p, hp, h4⟩ := hT s z hz hzs (h2 hz (.inl hs))
    obtain ⟨h5, q, hq, h6⟩ := hT t w hw hwt (h2 hw (.inr ht))
    have h7 : 0 ≤ fderiv ℝ (fun w => B.shape.oldForm (E w)) z 1 :=
      h.isFlatRing.fderiv_nonneg (fderiv_roundForm _ _ 0).1 hz fun t ht hm =>
        ((h.isFlatRing.oldForm_eq_zero_iff _ hz).2 (.inl hs)).trans_le
          ((h.isFlatRing.signs hδ hm).2.1 (by simpa [hs] using ht.1)
            (by simpa [hs] using ht.2.trans one_lt_two)).le
    have h8 : 0 ≤ fderiv ℝ (fun w => B.shape.oldForm (E w)) w (-1) :=
      h.isFlatRing.fderiv_nonneg (fderiv_roundForm _ _ 0).1 hw fun t h0 hm =>
        ((h.isFlatRing.oldForm_eq_zero_iff _ hw).2 (.inr ht)).trans_le
          ((h.isFlatRing.signs hδ hm).2.1 (by simpa [ht] using h0.2.trans one_lt_two)
            (by simpa [ht] using h0.1)).le
    refine lt_of_le_of_ne ?_ (mul_ne_zero h3 h5)
    refine neg_nonneg.1 (nonneg_of_mul_nonneg_right (b := _) (?_ : 0 ≤ p * q * _) (mul_pos hp hq))
    rw [mul_neg, mul_mul_mul_comm, h4, h6, mul_mul_mul_comm, ← mul_neg, ← mul_neg]
    rw [map_neg] at h8
    exact mul_nonneg (hA s t).le (mul_nonneg h7 h8)

end Pair

section Model

variable {N : FarFloer.Based.BasedDiagram} {K : Set N.Surface} {B : SlideFrame N.Surface N.d K}
  {χ : OpenPartialHomeomorph N.Surface ℂ} (h : IsFlatFrame B e δ E χ) (hδ : 0 < δ)
  {R : FarFloer.Based.NiceRealisation N {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}}
  (hR : R.IsFramed B e)
include h hδ hR

/-- **The regions of the rectangle** of a flat frame in its coordinate. -/
theorem IsFlatFrame.region_eq :
    R.table.region (.inl .lower) = χ.symm '' (Ioo 0 (1 / 2) ×ℂ Ioo 0 1) ∧
      R.table.region (.inl .stripA) = χ.symm '' (Ioo (1 / 2) 1 ×ℂ Ioo 0 1) ∧
      R.table.region (.inl .upper) = χ.symm '' (Ioo 1 2 ×ℂ Ioo 0 1) := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 2 → χ.symm '' (Ioo a b ×ℂ Ioo 0 1) =
      B.chart '' (E '' (Ioo a b ×ℂ Ioo 0 1)) := fun ha hb => by
    rw [image_image]
    exact image_congr fun z hz => h.symm_apply
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  rw [hR.region_core, hR.region_core, hR.region_core, key le_rfl (by norm_num),
    key (by norm_num) (by norm_num), key zero_le_one le_rfl, h.isFlatRing.image_lower,
    h.isFlatRing.image_stripA, h.isFlatRing.image_upper]
  exact ⟨rfl, rfl, rfl⟩

/-- **The crossings on the pants** in the coordinate of a flat frame. -/
theorem IsFlatFrame.crossing_eq (he : B.shape.IsPictureSmall e (frameMargin B))
    (c : Kind × Bool) : (R.table.crossing (.inl c) : N.Surface) = χ.symm (flatCorner c) := by
  obtain ⟨w, hw, h1, h2, h3⟩ := hR.crossing_core c
  obtain ⟨b, hb, rfl⟩ := h.isFlatRing.exists_eq_flatCorner hδ he h1 h2
  obtain ⟨k, s⟩ := c
  obtain rfl : b = s := by
    cases b <;> cases s
    exacts [rfl, absurd h3 (lt_asymm hb), absurd h3 (lt_asymm hb), rfl]
  rw [hw, h.symm_apply (flatCorner_mem hδ _)]

end Model

end RefinedNotions
