import Canon.Lemmas.Riemannian.Geometrisation.CuspTube
import Canon.Published3.Riemannian.CuspFilling

/-!
# Tubes in place of cusps

Some proofs replace the part of height at least `2` of a cusp by a tube (`Hyperbolic.CuspTube`). Its
metric is given by two functions of the distance from the core, by the radius of the torus of height
`2` and by a stretch of the coordinate along the core. In the official coordinates the metric is
`dr² + f(r)² dμ² + h(r)² dλ²`, where `-r` is the distance from the torus of height `1`, and a
meridian and a curve along the tube are run through once when `μ` and `λ` grow by one. The tubes
fill cusps along slopes of any length, so only their scalar curvature is bounded from below; the
official warping functions (`Published3.Riemannian.IsFillingProfile`), which make the sectional
curvature negative, exist for slopes longer than `2π` only. Both are smooth profiles
(`Published3.Links.CuspTube.IsSmoothProfile`), hyperbolic near the core and cuspidal near the
boundary.

## Main results

* `Published3.Links.CuspTube.isSmoothProfile`: tubes have smooth profiles.
* `Published3.Links.CuspTube.isFillingProfile_iff`: the official warping functions are the smooth
  profiles that are increasing and strictly convex.
* `Published3.Links.CuspTube.exists_cuspTube_iff`: the smooth profiles that come from tubes.
-/

open Filter Set Topology
open Hyperbolic (CompleteStructure CuspTube)
open Published3.Riemannian (IsFillingProfile)
open scoped ContDiff

noncomputable section

namespace Published3.Links.CuspTube

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {C : S.CuspChart}

/-- The lengths of the meridians of a tube, as a function of the signed distance from the torus of
height one. -/
def meridianLength (T : CuspTube C) (r : ℝ) : ℝ :=
  2 * Real.pi * T.F (r + (T.seam + Real.log 2))

/-- The lengths of the curves that run once along the tube, orthogonally to the meridians, as a
function of the same signed distance from the torus of height one. -/
def coreLength (T : CuspTube C) (r : ℝ) : ℝ :=
  C.scale * (T.stretch * |C.width|) * T.H (r + (T.seam + Real.log 2))

/-- The metric `dr² + f(r)² dμ² + h(r)² dλ²` of a solid torus is smooth, is hyperbolic near the core
at `r = r₀` and is that of a cusp near the boundary torus at `r = 0`. -/
def IsSmoothProfile (ℓ₁ ℓ₂ r₀ : ℝ) (f h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧ (∀ r ∈ Ioc r₀ 0, 0 < f r ∧ 0 < h r) ∧ r₀ < 0 ∧
    (∃ b > 0, ∀ᶠ r in 𝓝 r₀,
      f r = 2 * Real.pi * Real.sinh (r - r₀) ∧ h r = b * Real.cosh (r - r₀)) ∧
    ∀ᶠ r in 𝓝 0, f r = ℓ₁ * Real.exp r ∧ h r = ℓ₂ * Real.exp r

/-- **The official warping functions** are the smooth profiles that are increasing and strictly
convex. -/
theorem isFillingProfile_iff {ℓ₁ ℓ₂ r₀ : ℝ} {f h : ℝ → ℝ} :
    IsFillingProfile ℓ₁ ℓ₂ r₀ f h ↔ IsSmoothProfile ℓ₁ ℓ₂ r₀ f h ∧
      (∀ r ∈ Ioc r₀ 0, 0 < deriv f r ∧ 0 < deriv (deriv f) r) ∧
      ∀ r ∈ Ioc r₀ 0, 0 < deriv h r ∧ 0 < deriv (deriv h) r := by
  simp only [IsFillingProfile, IsSmoothProfile, and_assoc]

/-- The slope has the angle `2π`. -/
theorem norm_mul_scale (C : S.CuspChart) : ‖C.w‖ * C.scale = 2 * Real.pi := by
  have hw := C.norm_w_pos
  rw [CompleteStructure.CuspChart.scale]
  field_simp

/-- The cusp gives the lengths from height two on. -/
theorem length_eq (T : CuspTube C) {r : ℝ} (hr : -Real.log 2 ≤ r) :
    meridianLength T r = ‖C.w‖ * Real.exp r ∧ coreLength T r = |C.width| * Real.exp r := by
  obtain ⟨h1, h2⟩ := T.eq_cusp (r + (T.seam + Real.log 2)) (by linarith)
  rw [add_sub_cancel_right] at h1 h2
  constructor
  · rw [meridianLength, ← norm_mul_scale C, ← h1]
    ring
  · rw [coreLength, ← mul_div_cancel₀ (Real.exp r) T.stretch_pos.ne', ← h2]
    ring

/-- **Tubes have smooth profiles.** -/
theorem isSmoothProfile (T : CuspTube C) :
    IsSmoothProfile ‖C.w‖ |C.width| (-(T.seam + Real.log 2)) (meridianLength T)
      (coreLength T) := by
  have hR : 0 < T.seam + Real.log 2 := add_pos T.seam_pos (Real.log_pos one_lt_two)
  have hb : 0 < C.scale * (T.stretch * |C.width|) :=
    mul_pos C.scale_pos (mul_pos T.stretch_pos (abs_pos.2 C.width_ne_zero))
  refine ⟨contDiff_const.mul (T.contDiff_F.comp (contDiff_id.add contDiff_const)),
    contDiff_const.mul (T.contDiff_H.comp (contDiff_id.add contDiff_const)), fun r hr =>
      ⟨mul_pos Real.two_pi_pos (T.F_pos _ (by linarith [hr.1])), mul_pos hb (T.H_pos _)⟩,
    neg_neg_of_pos hR, ⟨_, hb, ?_⟩, ?_⟩
  · filter_upwards [Iio_mem_nhds (show -(T.seam + Real.log 2) < T.core - (T.seam + Real.log 2) by
      linarith [T.core_pos])] with r hr
    obtain ⟨h1, h2⟩ := T.eq_hyperbolic (r + (T.seam + Real.log 2)) (by linarith [mem_Iio.1 hr])
    rw [sub_neg_eq_add, meridianLength, coreLength, h1, h2]
    exact ⟨rfl, rfl⟩
  · filter_upwards [Ioi_mem_nhds (neg_neg_of_pos (Real.log_pos one_lt_two))] with r hr
    exact length_eq T (le_of_lt hr)

/-- Minus half of the scalar curvature of the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
def negHalfScalar (f h : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r / f r + deriv (deriv h) r / h r + deriv f r * deriv h r / (f r * h r)

/-- The curvature depends on the functions near the point only. -/
theorem negHalfScalar_congr {f f' h h' : ℝ → ℝ} {r : ℝ} (hf : f =ᶠ[𝓝 r] f') (hh : h =ᶠ[𝓝 r] h') :
    negHalfScalar f h r = negHalfScalar f' h' r := by
  rw [negHalfScalar, negHalfScalar, hf.deriv.deriv_eq, hh.deriv.deriv_eq, hf.deriv_eq, hh.deriv_eq,
    hf.eq_of_nhds, hh.eq_of_nhds]

/-- Constant factors of the two functions do not change the curvature. -/
theorem negHalfScalar_scaled {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (d : ℝ) (f h : ℝ → ℝ) (r : ℝ) :
    negHalfScalar (fun r => a * f (r + d)) (fun r => b * h (r + d)) r =
      negHalfScalar f h (r + d) := by
  have hd (c : ℝ) (u : ℝ → ℝ) : deriv (fun r => c * u (r + d)) = fun r => c * deriv u (r + d) :=
    funext fun r => by rw [deriv_const_mul_field, deriv_comp_add_const]
  simp only [negHalfScalar, hd]
  rw [mul_div_mul_left _ _ ha, mul_div_mul_left _ _ hb, mul_mul_mul_comm a (deriv f _),
    mul_mul_mul_comm a (f _), mul_div_mul_left _ _ (mul_ne_zero ha hb)]

/-- The metric of a cusp. -/
theorem negHalfScalar_exp (r : ℝ) : negHalfScalar Real.exp Real.exp r = 3 := by
  rw [negHalfScalar, Real.deriv_exp, Real.deriv_exp, div_self (Real.exp_ne_zero r),
    div_self (mul_ne_zero (Real.exp_ne_zero r) (Real.exp_ne_zero r))]
  norm_num

/-- A function that is given by two smooth functions, which agree near the seam, is smooth. -/
theorem contDiff_glue {a : ℝ} {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : u =ᶠ[𝓝 a] v) : ContDiff ℝ ∞ fun r => if r < a then u r else v r := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_trichotomy r a with hr | rfl | hr
  · refine hu.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with x hx using if_pos hx
  · refine hv.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h] with x hx
    split_ifs
    exacts [hx, rfl]
  · refine hv.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx using if_neg (not_lt.2 (le_of_lt hx))

/-- The function `u` on the interval from `0` to `R`, continued by `u₀` and by `u₁`. -/
def extend (R : ℝ) (u₀ u u₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r < 0 then u₀ r else if r < R then u r else u₁ r

section Extend

variable {R s r : ℝ} {u₀ u u₁ : ℝ → ℝ}

/-- The continued function is the given one on the interval. -/
theorem extend_of_mem (hr : r ∈ Ico 0 R) : extend R u₀ u u₁ r = u r := by
  rw [extend, if_neg (not_lt.2 hr.1), if_pos hr.2]

/-- Where the function continues `u₀` the continued function is `u₀`. -/
theorem extend_of_lt (hu : ∀ r ∈ Ico 0 s, u r = u₀ r) (hs : s ≤ R) (hr : r < s) :
    extend R u₀ u u₁ r = u₀ r := by
  rcases lt_or_ge r 0 with h | h
  · exact if_pos h
  · rw [extend_of_mem ⟨h, hr.trans_le hs⟩, hu r ⟨h, hr⟩]

/-- Where the function is continued by `u₁` the continued function is `u₁`. -/
theorem extend_of_le (hu : ∀ r ∈ Ico s R, u r = u₁ r) (hs : 0 ≤ s) (hr : s ≤ r) :
    extend R u₀ u u₁ r = u₁ r := by
  rcases lt_or_ge r R with h | h
  · rw [extend_of_mem ⟨hs.trans hr, h⟩, hu r ⟨hr, h⟩]
  · rw [extend, if_neg (not_lt.2 (hs.trans hr)), if_neg (not_lt.2 h)]

/-- The continued function is smooth. -/
theorem contDiff_extend (hR : 0 < R) (h₀ : ContDiff ℝ ∞ u₀) (h : ContDiff ℝ ∞ u)
    (h₁ : ContDiff ℝ ∞ u₁) (e₀ : u₀ =ᶠ[𝓝 0] u) (e₁ : u =ᶠ[𝓝 R] u₁) :
    ContDiff ℝ ∞ (extend R u₀ u u₁) := by
  refine contDiff_glue h₀ (contDiff_glue h h₁ e₁) (e₀.trans ?_)
  filter_upwards [Iio_mem_nhds hR] with r hr using (if_pos hr).symm

end Extend

/-- A smooth profile whose metric is that of the cusp from height two on, with scalar curvature at
least `-6` and with little volume comes from a tube. -/
theorem exists_cuspTube {r₀ : ℝ} {f h : ℝ → ℝ} (hp : IsSmoothProfile ‖C.w‖ |C.width| r₀ f h)
    (hr₀ : r₀ < -Real.log 2)
    (hcusp : ∀ r ∈ Icc (-Real.log 2) 0, f r = ‖C.w‖ * Real.exp r ∧ h r = |C.width| * Real.exp r)
    (hcurv : ∀ r ∈ Ioo r₀ 0, negHalfScalar f h r ≤ 3)
    (hvol : ∫ r in r₀..-Real.log 2, f r * h r < ‖C.w‖ * |C.width| / 8) :
    ∃ T : CuspTube C, r₀ = -(T.seam + Real.log 2) ∧
      ∀ r ∈ Icc r₀ 0, f r = meridianLength T r ∧ h r = coreLength T r := by
  obtain ⟨hf, hh, hpos, hr, ⟨b, hb, hcore⟩, hbd⟩ := hp
  have hc := C.scale_pos
  have hW : 0 < |C.width| := abs_pos.2 C.width_ne_zero
  have hlog := Real.log_pos one_lt_two
  have hw := C.norm_w_pos
  have hwc := norm_mul_scale C
  obtain ⟨δ, hδ, hcore'⟩ := Metric.eventually_nhds_iff.1 hcore
  -- the profile as a function of the radius
  let u r := (2 * Real.pi)⁻¹ * f (r + r₀)
  let v r := b⁻¹ * h (r + r₀)
  let u₁ r := (2 * Real.pi)⁻¹ * ‖C.w‖ * Real.exp (r + r₀)
  let v₁ r := b⁻¹ * |C.width| * Real.exp (r + r₀)
  have huv₀ {r : ℝ} (h : |r| < δ) : Real.sinh r = u r ∧ Real.cosh r = v r := by
    obtain ⟨h1, h2⟩ := hcore' (y := r + r₀) (by rwa [Real.dist_eq, add_sub_cancel_right])
    simp only [u, v, h1, h2, add_sub_cancel_right]
    exact ⟨(inv_mul_cancel_left₀ Real.two_pi_pos.ne' _).symm, (inv_mul_cancel_left₀ hb.ne' _).symm⟩
  have huv₁ {r : ℝ} (h : f (r + r₀) = ‖C.w‖ * Real.exp (r + r₀) ∧
      h (r + r₀) = |C.width| * Real.exp (r + r₀)) : u r = u₁ r ∧ v r = v₁ r := by
    simp only [u, v, u₁, v₁, h.1, h.2, mul_assoc, and_self]
  have e₀ : ∀ᶠ r : ℝ in 𝓝 0, |r| < δ :=
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hδ
  have e₁ : ∀ᶠ r in 𝓝 (-r₀), u r = u₁ r ∧ v r = v₁ r :=
    (((continuous_add_const r₀).tendsto' (-r₀) 0 (neg_add_cancel r₀)).eventually hbd).mono
      fun r => huv₁
  let F := extend (-r₀) Real.sinh u u₁
  let H := extend (-r₀) Real.cosh v v₁
  have hFH₀ {r : ℝ} (hr : r < min δ (-r₀)) : F r = Real.sinh r ∧ H r = Real.cosh r := by
    have h {r : ℝ} (hr : r ∈ Ico 0 (min δ (-r₀))) : |r| < δ := by
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_le (min_le_left _ _)
    exact ⟨extend_of_lt (fun r hr => (huv₀ (h hr)).1.symm) (min_le_right _ _) hr,
      extend_of_lt (fun r hr => (huv₀ (h hr)).2.symm) (min_le_right _ _) hr⟩
  have hFH₁ {r : ℝ} (hr : -r₀ - Real.log 2 ≤ r) : F r = u₁ r ∧ H r = v₁ r := by
    have h {r : ℝ} (hr : r ∈ Ico (-r₀ - Real.log 2) (-r₀)) : u r = u₁ r ∧ v r = v₁ r :=
      huv₁ (hcusp _ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact ⟨extend_of_le (fun r hr => (h hr).1) (by linarith) hr,
      extend_of_le (fun r hr => (h hr).2) (by linarith) hr⟩
  have hFH {r : ℝ} (hr : r ∈ Icc r₀ 0) :
      F (r - r₀) = (2 * Real.pi)⁻¹ * f r ∧ H (r - r₀) = b⁻¹ * h r := by
    rcases lt_or_ge r (-Real.log 2) with h1 | h1
    · have h2 : r - r₀ ∈ Ico 0 (-r₀) := ⟨by linarith [hr.1], by linarith⟩
      rw [show F (r - r₀) = u (r - r₀) from extend_of_mem h2,
        show H (r - r₀) = v (r - r₀) from extend_of_mem h2]
      simp only [u, v, sub_add_cancel, and_self]
    · rw [(hFH₁ (by linarith)).1, (hFH₁ (by linarith)).2, (hcusp r ⟨h1, hr.2⟩).1,
        (hcusp r ⟨h1, hr.2⟩).2]
      simp only [u₁, v₁, sub_add_cancel, mul_assoc, and_self]
  have hFHpos {r : ℝ} (hr : 0 < r) : 0 < F r ∧ 0 < H r := by
    rcases lt_or_ge r (-r₀) with h | h
    · rw [show F r = u r from extend_of_mem ⟨hr.le, h⟩,
        show H r = v r from extend_of_mem ⟨hr.le, h⟩]
      obtain ⟨h1, h2⟩ := hpos (r + r₀) ⟨by linarith, by linarith⟩
      exact ⟨mul_pos (inv_pos.2 Real.two_pi_pos) h1, mul_pos (inv_pos.2 hb) h2⟩
    · rw [(hFH₁ (by linarith)).1, (hFH₁ (by linarith)).2]
      exact ⟨mul_pos (mul_pos (inv_pos.2 Real.two_pi_pos) hw) (Real.exp_pos _),
        mul_pos (mul_pos (inv_pos.2 hb) hW) (Real.exp_pos _)⟩
  have hexp (r : ℝ) : Real.exp (r - (-r₀ - Real.log 2 + Real.log 2)) = Real.exp (r + r₀) := by
    rw [sub_add_cancel, sub_neg_eq_add]
  let T : CuspTube C :=
    { core := min (δ / 2) (-r₀ - Real.log 2)
      seam := -r₀ - Real.log 2
      stretch := b / (C.scale * |C.width|)
      F := F
      H := H
      core_pos := lt_min (half_pos hδ) (by linarith)
      core_le_seam := min_le_right _ _
      stretch_pos := by positivity
      contDiff_F := contDiff_extend (neg_pos.2 hr) Real.contDiff_sinh
        (contDiff_const.mul (hf.comp (contDiff_id.add contDiff_const)))
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.add contDiff_const)))
        (e₀.mono fun r hr => (huv₀ hr).1) (e₁.mono fun r hr => hr.1)
      contDiff_H := contDiff_extend (neg_pos.2 hr) Real.contDiff_cosh
        (contDiff_const.mul (hh.comp (contDiff_id.add contDiff_const)))
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.add contDiff_const)))
        (e₀.mono fun r hr => (huv₀ hr).2) (e₁.mono fun r hr => hr.2)
      F_pos := fun r hr => (hFHpos hr).1
      H_pos := fun r => by
        rcases lt_or_ge r (min δ (-r₀)) with h | h
        · rw [(hFH₀ h).2]
          exact Real.cosh_pos r
        · exact (hFHpos ((lt_min hδ (neg_pos.2 hr)).trans_le h)).2
      eq_hyperbolic := fun r hr => hFH₀ (hr.trans_lt (lt_min
        ((min_le_left _ _).trans_lt (half_lt_self hδ)) ((min_le_right _ _).trans_lt (by linarith))))
      eq_cusp := fun r hr => by
        rw [hexp, (hFH₁ hr).1, (hFH₁ hr).2]
        simp only [u₁, v₁, ← hwc]
        constructor <;> field_simp
      riccati_le := fun r hr => by
        rcases lt_or_ge r (-r₀) with h | h
        · have hn : Ioo 0 (-r₀) ∈ 𝓝 r := Ioo_mem_nhds hr h
          refine (negHalfScalar_congr
            (eventually_of_mem hn fun s hs => extend_of_mem (Ioo_subset_Ico_self hs))
            (eventually_of_mem hn fun s hs => extend_of_mem (Ioo_subset_Ico_self hs))).trans_le ?_
          exact (negHalfScalar_scaled (inv_ne_zero Real.two_pi_pos.ne') (inv_ne_zero hb.ne') _ _ _
            _).trans_le (hcurv _ ⟨by linarith, by linarith⟩)
        · have hn : Ioi (-r₀ - Real.log 2) ∈ 𝓝 r := Ioi_mem_nhds (by linarith)
          refine (negHalfScalar_congr (eventually_of_mem hn fun s hs => (hFH₁ (le_of_lt hs)).1)
            (eventually_of_mem hn fun s hs => (hFH₁ (le_of_lt hs)).2)).trans_le ?_
          exact ((negHalfScalar_scaled (mul_pos (inv_pos.2 Real.two_pi_pos) hw).ne'
            (mul_pos (inv_pos.2 hb) hW).ne' _ _ _ _).trans (negHalfScalar_exp _)).le
      integral_lt := by
        let g x := (2 * Real.pi)⁻¹ * b⁻¹ * (f x * h x)
        have h1 : ∫ r in (0 : ℝ)..(-r₀ - Real.log 2), F r * H r =
            ∫ r in (0 : ℝ)..(-r₀ - Real.log 2), g (r + r₀) := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le (by linarith)] at hr
          obtain ⟨h1, h2⟩ := hFH (r := r + r₀) ⟨by linarith [hr.1], by linarith [hr.2]⟩
          rw [add_sub_cancel_right] at h1 h2
          simp only [h1, h2, g]
          ring
        rw [h1.trans (intervalIntegral.integral_comp_add_right g r₀), zero_add,
          show -r₀ - Real.log 2 + r₀ = -Real.log 2 by ring, intervalIntegral.integral_const_mul]
        have h2 (I : ℝ) : C.scale ^ 2 * (b / (C.scale * |C.width|)) *
            ((2 * Real.pi)⁻¹ * b⁻¹ * I) = I / (‖C.w‖ * |C.width|) := by
          rw [← hwc]
          field_simp
        rw [h2, div_lt_iff₀ (mul_pos hw hW)]
        linarith [hvol] }
  refine ⟨T, by simp [T], fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hFH hr
  have h3 : r + (T.seam + Real.log 2) = r - r₀ := by
    simp only [T]
    ring
  rw [meridianLength, coreLength, h3]
  show f r = 2 * Real.pi * F (r - r₀) ∧
    h r = C.scale * (b / (C.scale * |C.width|) * |C.width|) * H (r - r₀)
  rw [h1, h2]
  constructor <;> field_simp

/-- **Profiles of tubes.** A smooth profile comes from a tube exactly when its metric is
that of the cusp from height two on, its scalar curvature is at least `-6`, and it has less volume
than the part of the cusp of height at least two. -/
theorem exists_cuspTube_iff {r₀ : ℝ} {f h : ℝ → ℝ}
    (hp : IsSmoothProfile ‖C.w‖ |C.width| r₀ f h) :
    (∃ T : CuspTube C, r₀ = -(T.seam + Real.log 2) ∧
        ∀ r ∈ Icc r₀ 0, f r = meridianLength T r ∧ h r = coreLength T r) ↔
      r₀ < -Real.log 2 ∧
        (∀ r ∈ Icc (-Real.log 2) 0, f r = ‖C.w‖ * Real.exp r ∧ h r = |C.width| * Real.exp r) ∧
        (∀ r ∈ Ioo r₀ 0, negHalfScalar f h r ≤ 3) ∧
        ∫ r in r₀..-Real.log 2, f r * h r < ‖C.w‖ * |C.width| / 8 := by
  have hc := C.scale_pos
  have hW : 0 < |C.width| := abs_pos.2 C.width_ne_zero
  have hw := C.norm_w_pos
  have hwc := norm_mul_scale C
  have hlog := Real.log_pos one_lt_two
  constructor
  · rintro ⟨T, rfl, hT⟩
    have hs := T.seam_pos
    have hb : 0 < C.scale * (T.stretch * |C.width|) := mul_pos hc (mul_pos T.stretch_pos hW)
    refine ⟨by linarith, fun r hr => ?_, fun r hr => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hT r ⟨by linarith [hr.1], hr.2⟩
      rw [h1, h2]
      exact length_eq T hr.1
    · have hn : Icc (-(T.seam + Real.log 2)) 0 ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      rw [negHalfScalar_congr (eventually_of_mem hn fun s hs => (hT s hs).1)
        (eventually_of_mem hn fun s hs => (hT s hs).2)]
      exact (negHalfScalar_scaled Real.two_pi_pos.ne' hb.ne' _ T.F T.H r).trans_le
        (T.riccati_le _ (by linarith [hr.1]))
    · let g x := ‖C.w‖ * |C.width| * (C.scale ^ 2 * T.stretch * (T.F x * T.H x))
      have h1 : ∫ r in -(T.seam + Real.log 2)..-Real.log 2, f r * h r =
          ∫ r in -(T.seam + Real.log 2)..-Real.log 2, g (r + (T.seam + Real.log 2)) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le (by linarith)] at hr
        obtain ⟨h1, h2⟩ := hT r ⟨hr.1, by linarith [hr.2]⟩
        simp only [h1, h2, meridianLength, coreLength, ← hwc, g]
        ring
      refine (h1.trans (intervalIntegral.integral_comp_add_right g _)).trans_lt ?_
      rw [neg_add_cancel, neg_add_cancel_comm_assoc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_left T.integral_lt (mul_pos hw hW)
  · rintro ⟨hr₀, hcusp, hcurv, hvol⟩
    exact exists_cuspTube hp hr₀ hcusp hcurv hvol

end Published3.Links.CuspTube
