/-
The change of the lines near one circle.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The bend near a circle

A point near a saddle at the distance `r` from the axis and at the height `y` is on a line that
meets the surface at the distance `r * y` from the circle.  The two-form near the saddle has other
lines, on which `r ^ 2 * y` is constant.  Here the lines are changed along the rays through zero of
the annulus, for times before `9 / 8`, such that near the saddle they are those of the two-form.

## Main definitions

* `SeibergWitten.HeegaardPlug.bandDomain`: the lines near a circle.
* `SeibergWitten.HeegaardPlug.lineOf`: the line of a point near a saddle.
* `SeibergWitten.HeegaardPlug.IsShift`: the admissible changes.
* `SeibergWitten.HeegaardPlug.fade`: a cut-off function.

## Main results

* `SeibergWitten.HeegaardPlug.exists_bend`: the change.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The lines near a circle in which a saddle begins at the time one. -/
def bandDomain : Set (ℂ × ℝ) :=
  {q | q.1 ∈ circleDomain ∧ 1 / 2 < q.2 ∧ (q.2 ≤ 1 → Real.log ‖q.1‖ ≠ 0)}

/-- The point of the annulus and the time of a point near a saddle. -/
def lineOf (q : ℂ × ℝ) : ℂ × ℝ :=
  (Real.exp (‖q.1‖ * q.2) • (q.1 / ‖q.1‖), 1 + ‖q.1‖ ^ 2 - q.2 ^ 2)

/-- A smooth change of the lines near a circle, for times before `9 / 8` and close to the circle. -/
structure IsShift (e : ℂ × ℝ → ℂ × ℝ) : Prop where
  mapsTo : MapsTo e bandDomain bandDomain
  contDiffOn : ContDiffOn ℝ ∞ e bandDomain
  snd_eq (q : ℂ × ℝ) (hq : q ∈ bandDomain) : (e q).2 = q.2
  eq_self (q : ℂ × ℝ) (hq : q ∈ bandDomain) (h : 1 / 16 ≤ |Real.log ‖q.1‖| ∨ 9 / 8 ≤ q.2) : e q = q

/-- The annulus of a circle is open. -/
theorem isOpen_circleDomain : IsOpen circleDomain := by
  have h : ContinuousOn (fun ζ : ℂ => |Real.log ‖ζ‖|) {ζ | ζ ≠ 0} := fun ζ hζ =>
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hζ)).abs.continuousWithinAt
  exact h.isOpen_inter_preimage isOpen_ne isOpen_Iio

/-- Closed annuli are compact. -/
theorem isCompact_annulus (r : ℝ) : IsCompact {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ r} := by
  have h1 : {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ r} =
      (fun ζ : ℂ => ‖ζ‖) ⁻¹' Icc (Real.exp (-r)) (Real.exp r) := by
    ext ζ
    constructor
    · rintro ⟨h2, h3⟩
      rw [abs_le] at h3
      exact ⟨(Real.le_log_iff_exp_le (norm_pos_iff.2 h2)).1 h3.1,
        (Real.log_le_iff_le_exp (norm_pos_iff.2 h2)).1 h3.2⟩
    · rintro ⟨h2, h3⟩
      have h4 : 0 < ‖ζ‖ := (Real.exp_pos _).trans_le h2
      exact ⟨norm_pos_iff.1 h4, abs_le.2 ⟨(Real.le_log_iff_exp_le h4).2 h2,
        (Real.log_le_iff_le_exp h4).2 h3⟩⟩
  rw [h1]
  exact (isCompact_closedBall (0 : ℂ) (Real.exp r)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2

/-- The domain of the lines near a circle is open. -/
theorem isOpen_bandDomain : IsOpen bandDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨ζ, t⟩ ⟨h1, h2, h3⟩
  have hc : ContinuousAt (fun q : ℂ × ℝ => Real.log ‖q.1‖) (ζ, t) :=
    (continuous_fst.norm.continuousAt).log (norm_ne_zero_iff.2 h1.1)
  have h4 : ∀ᶠ q : ℂ × ℝ in 𝓝 (ζ, t), q.2 ≤ 1 → Real.log ‖q.1‖ ≠ 0 := by
    by_cases h : t ≤ 1
    · filter_upwards [hc.eventually_ne (h3 h)] with q hq _ using hq
    · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds (not_le.1 h))] with q hq
        hq' using absurd hq' (not_le.2 hq)
  filter_upwards [continuous_fst.continuousAt (isOpen_circleDomain.mem_nhds h1),
    continuous_snd.continuousAt (lt_mem_nhds h2), h4] with q h5 h6 h7
  exact ⟨h5, h6, h7⟩

/-- The logarithm of the norm of a multiple. -/
theorem log_norm_exp_smul {ζ : ℂ} (hζ : ζ ≠ 0) (x : ℝ) :
    Real.log ‖Real.exp x • ζ‖ = x + Real.log ‖ζ‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos x).le,
    Real.log_mul (Real.exp_pos x).ne' (norm_ne_zero_iff.2 hζ), Real.log_exp]

/-- The point with the logarithmic distance `h q` from zero, in the direction of `q`. -/
def pointAt (h : ℂ × ℝ → ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (Real.exp (h q - Real.log ‖q.1‖) • q.1, q.2)

variable {h : ℂ × ℝ → ℝ}

/-- The derivative of a function along a ray. -/
theorem hasDerivAt_ray {q : ℂ × ℝ} {x : ℝ}
    (hd : DifferentiableAt ℝ h (Real.exp x • q.1, q.2)) :
    HasDerivAt (fun x : ℝ => h (Real.exp x • q.1, q.2))
      (fderiv ℝ h (Real.exp x • q.1, q.2) (Real.exp x • q.1, 0)) x :=
  hd.hasFDerivAt.comp_hasDerivAt x
    (((Real.hasDerivAt_exp x).smul_const q.1).prodMk (hasDerivAt_const x q.2))

/-- A function that increases along the rays has different values at two points on the same side. -/
theorem lt_of_forall_fderiv_pos {q : ℂ × ℝ} {x : ℝ} (hx : 0 < x)
    (hd : ∀ u ∈ Icc 0 x, DifferentiableAt ℝ h (Real.exp u • q.1, q.2))
    (hpos : ∀ u ∈ Ioo 0 x, 0 < fderiv ℝ h (Real.exp u • q.1, q.2) (Real.exp u • q.1, 0)) :
    h q < h (Real.exp x • q.1, q.2) := by
  have h1 : StrictMonoOn (fun u : ℝ => h (Real.exp u • q.1, q.2)) (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun u hu => (hasDerivAt_ray (hd u hu)).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_ray (hd u (Ioo_subset_Icc_self hu))).deriv]
    exact hpos u hu
  have h2 := h1 (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  simpa using h2

/-- The logarithm of the norm is smooth away from the axis. -/
theorem contDiffAt_log_norm {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => Real.log ‖q.1‖) q :=
  (contDiff_fst.contDiffAt.norm ℝ hq).log (norm_ne_zero_iff.2 hq)

/-- The logarithm of the norm increases at unit speed along the rays. -/
theorem fderiv_log_norm {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    fderiv ℝ (fun q : ℂ × ℝ => Real.log ‖q.1‖) q (q.1, 0) = 1 := by
  have h1 := hasDerivAt_ray (h := fun q : ℂ × ℝ => Real.log ‖q.1‖) (q := q) (x := 0)
    (by simpa using (contDiffAt_log_norm hq).differentiableAt (by simp))
  simp only [Real.exp_zero, one_smul, Prod.mk.eta] at h1
  refine h1.unique (((hasDerivAt_id (0 : ℝ)).add_const (Real.log ‖q.1‖)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => log_norm_exp_smul hq x))

/-- The height of the point of the ray at the height `h q`. -/
theorem log_norm_pointAt {q : ℂ × ℝ} (hq : q.1 ≠ 0) : Real.log ‖(pointAt h q).1‖ = h q := by
  rw [pointAt, log_norm_exp_smul hq, sub_add_cancel]

/-- The point of the ray at the height `h q` determines `q` if `h` increases along the rays. -/
theorem injOn_pointAt (hh : ContDiffOn ℝ ∞ h bandDomain)
    (hpos : ∀ q ∈ bandDomain, 0 < fderiv ℝ h q (q.1, 0))
    (hsign : ∀ q ∈ bandDomain, q.2 ≤ 1 → 0 < h q * Real.log ‖q.1‖) :
    InjOn (pointAt h) bandDomain := by
  have key : ∀ q ∈ bandDomain, ∀ q' ∈ bandDomain, pointAt h q = pointAt h q' →
      ¬ Real.log ‖q.1‖ < Real.log ‖q'.1‖ := by
    rintro ⟨ζ, t⟩ hq ⟨ζ', t'⟩ hq' he hlt
    obtain rfl : t = t' := congrArg Prod.snd he
    have h1 : h (ζ, t) = h (ζ', t) := by
      rw [← log_norm_pointAt (h := h) hq.1.1, he, log_norm_pointAt hq'.1.1]
    have he1 := congrArg Prod.fst he
    simp only [pointAt] at he1
    have h3 : ζ' = Real.exp (Real.log ‖ζ'‖ - Real.log ‖ζ‖) • ζ := by
      rw [h1] at he1
      have h4 := congrArg (fun z : ℂ => Real.exp (Real.log ‖ζ'‖ - h (ζ', t)) • z) he1
      simp only [smul_smul, ← Real.exp_add] at h4
      ring_nf at h4 ⊢
      simpa using h4.symm
    have hmem : ∀ u ∈ Icc 0 (Real.log ‖ζ'‖ - Real.log ‖ζ‖),
        ((Real.exp u • ζ, t) : ℂ × ℝ) ∈ bandDomain := by
      intro u hu
      have h5 := log_norm_exp_smul hq.1.1 u
      refine ⟨⟨smul_ne_zero (Real.exp_pos u).ne' hq.1.1, ?_⟩, hq.2.1, fun ht h6 => ?_⟩
      · change |Real.log ‖Real.exp u • ζ‖| < 1 / 4
        have h6 := abs_lt.1 hq.1.2
        have h7 := abs_lt.1 hq'.1.2
        rw [h5, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      · change Real.log ‖Real.exp u • ζ‖ = 0 at h6
        have h7 : 0 < h (ζ, t) * Real.log ‖ζ‖ := hsign _ hq ht
        have h8 : 0 < h (ζ', t) * Real.log ‖ζ'‖ := hsign _ hq' ht
        rw [← h1] at h8
        rcases lt_trichotomy (h (ζ, t)) 0 with h9 | h9 | h9
        · have := neg_of_mul_pos_right h8 h9.le
          linarith [hu.2]
        · simp [h9] at h7
        · have := pos_of_mul_pos_right h7 h9.le
          linarith [hu.1]
    have h10 := lt_of_forall_fderiv_pos (h := h) (q := (ζ, t)) (sub_pos.2 hlt)
      (fun u hu => (hh.contDiffAt (isOpen_bandDomain.mem_nhds (hmem u hu))).differentiableAt
        (by simp)) fun u hu => hpos _ (hmem u (Ioo_subset_Icc_self hu))
    rw [← h3] at h10
    exact h10.ne h1
  intro q hq q' hq' he
  have h1 : Real.log ‖q.1‖ = Real.log ‖q'.1‖ :=
    le_antisymm (not_lt.1 (key q' hq' q hq he.symm)) (not_lt.1 (key q hq q' hq' he))
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  simp only [pointAt] at he1 he2
  have h2 : h q = h q' := by
    rw [← log_norm_pointAt (h := h) hq.1.1, he, log_norm_pointAt hq'.1.1]
  rw [h1, h2] at he1
  exact Prod.ext (smul_right_injective ℂ (Real.exp_pos _).ne' he1) he2

/-- The derivative of the point of the ray at the height `h q` has a positive determinant if `h`
increases along the rays. -/
theorem exists_hasFDerivAt_pointAt {q : ℂ × ℝ} (hd : DifferentiableAt ℝ h q) (hq : q.1 ≠ 0)
    (hpos : 0 < fderiv ℝ h q (q.1, 0)) :
    ∃ L : ℂ × ℝ →L[ℝ] ℂ × ℝ, HasFDerivAt (pointAt h) L q ∧ 0 < L.det := by
  have h0 := (contDiffAt_log_norm hq).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => h q - Real.log ‖q.1‖) _ q :=
    hd.hasFDerivAt.sub h0.hasFDerivAt
  set l := fderiv ℝ h q - fderiv ℝ (fun q : ℂ × ℝ => Real.log ‖q.1‖) q with hl
  have h2 : HasFDerivAt (pointAt h) _ q := (h1.exp.smul hasFDerivAt_fst).prodMk hasFDerivAt_snd
  refine ⟨_, h2, ?_⟩
  set r := Real.exp (h q - Real.log ‖q.1‖)
  have h3 : ∀ L : ℂ × ℝ →L[ℝ] ℂ × ℝ, (∀ v, L v = (r • (v.1 + l v • q.1), v.2)) → 0 < L.det := by
    intro L hL
    have h4 : (L : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) = (LinearMap.prodMap (r • LinearMap.id) LinearMap.id) ∘ₗ
        LinearMap.transvection (l : ℂ × ℝ →ₗ[ℝ] ℝ) (q.1, 0) := by
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, LinearMap.transvection.apply]
      refine (hL v).trans (Prod.ext ?_ ?_) <;> simp
    have h5 : l (q.1, 0) = fderiv ℝ h q (q.1, 0) - 1 := by
      rw [hl, sub_apply, fderiv_log_norm hq]
    rw [ContinuousLinearMap.det, h4, LinearMap.det_comp, LinearMap.transvection.det,
      LinearMap.det_prodMap]
    simp only [LinearMap.det_smul, LinearMap.det_id, mul_one, ContinuousLinearMap.coe_coe, h5]
    have h6 : 0 < r := Real.exp_pos _
    rw [add_sub_cancel]
    positivity
  refine h3 _ fun v => ?_
  rw [smul_add, smul_smul]
  rfl

/-- A function that increases along the rays gives coordinates. -/
theorem exists_pointAt (hh : ContDiffOn ℝ ∞ h bandDomain)
    (hpos : ∀ q ∈ bandDomain, 0 < fderiv ℝ h q (q.1, 0))
    (hsign : ∀ q ∈ bandDomain, q.2 ≤ 1 → 0 < h q * Real.log ‖q.1‖) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), e.source = bandDomain ∧
      e.target = pointAt h '' bandDomain ∧ ⇑e = pointAt h ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hc : ∀ q ∈ bandDomain, ContDiffAt ℝ ∞ (pointAt h) q := fun q hq =>
    (((hh.contDiffAt (isOpen_bandDomain.mem_nhds hq)).sub (contDiffAt_log_norm hq.1.1)).exp.smul
      contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_of_injOn isOpen_bandDomain
    (injOn_pointAt hh hpos hsign) (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓘(ℝ, ℂ × ℝ)) (n := ∞) fun q hq => by
      obtain ⟨L, h6, h7⟩ := exists_hasFDerivAt_pointAt ((hh.contDiffAt
        (isOpen_bandDomain.mem_nhds hq)).differentiableAt (by simp)) hq.1.1 (hpos q hq)
      exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (by filter_upwards [isOpen_bandDomain.mem_nhds hq] with q' hq' using hc q' hq') h6
        (L.toContinuousLinearEquivOfDetNeZero h7.ne').bijective
  exact ⟨e, h1, h2, h3, contMDiffOn_iff_contDiffOn.1 h4, contMDiffOn_iff_contDiffOn.1 h5⟩

/-- The square of the distance from the axis of the saddle, on the line of the point `q.1` at the
time `q.2`. -/
def radiusSq (q : ℂ × ℝ) : ℝ := (√((q.2 - 1) ^ 2 + 4 * Real.log ‖q.1‖ ^ 2) + (q.2 - 1)) / 2

/-- The equation of the square of the radius. -/
theorem radiusSq_mul (q : ℂ × ℝ) :
    radiusSq q * (radiusSq q - (q.2 - 1)) = Real.log ‖q.1‖ ^ 2 := by
  have h1 := Real.sq_sqrt (show 0 ≤ (q.2 - 1) ^ 2 + 4 * Real.log ‖q.1‖ ^ 2 by positivity)
  rw [radiusSq]
  nlinarith

/-- The radicand in the square of the radius is positive. -/
theorem add_pos_of_mem_bandDomain {q : ℂ × ℝ} (hq : q ∈ bandDomain) :
    0 < (q.2 - 1) ^ 2 + 4 * Real.log ‖q.1‖ ^ 2 := by
  by_cases h1 : q.2 ≤ 1
  · have := hq.2.2 h1
    positivity
  · have : 0 < q.2 - 1 := by linarith
    positivity

/-- The square of the radius is positive. -/
theorem radiusSq_pos {q : ℂ × ℝ} (hq : q ∈ bandDomain) : 0 < radiusSq q := by
  have h1 : |q.2 - 1| ≤ √((q.2 - 1) ^ 2 + 4 * Real.log ‖q.1‖ ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (Real.log ‖q.1‖)])
  have h2 : 0 ≤ radiusSq q := by
    rw [radiusSq]
    linarith [neg_abs_le (q.2 - 1)]
  refine lt_of_le_of_ne h2 fun h3 => ?_
  by_cases h4 : q.2 ≤ 1
  · have h5 := radiusSq_mul q
    rw [← h3, zero_mul] at h5
    exact hq.2.2 h4 (pow_eq_zero_iff two_ne_zero |>.1 h5.symm)
  · have h5 : 0 < q.2 - 1 := by linarith
    rw [radiusSq] at h3
    linarith [(abs_nonneg _).trans h1]

/-- The square of the radius is smooth. -/
theorem contDiffAt_radiusSq {q : ℂ × ℝ} (hq : q ∈ bandDomain) : ContDiffAt ℝ ∞ radiusSq q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => q.2 - 1) q := contDiffAt_snd.sub contDiffAt_const
  exact ((((h1.pow 2).add (contDiffAt_const.mul ((contDiffAt_log_norm hq.1.1).pow 2))).sqrt
    (add_pos_of_mem_bandDomain hq).ne').add h1).div_const 2

/-- The derivative of the square of the radius along a ray. -/
theorem exists_hasDerivAt_radiusSq {q : ℂ × ℝ} (hq : q ∈ bandDomain) : ∃ R > 0,
    HasDerivAt (fun x : ℝ => radiusSq (Real.exp x • q.1, q.2)) (Real.log ‖q.1‖ * R) 0 := by
  have h1 := add_pos_of_mem_bandDomain hq
  refine ⟨2 / √((q.2 - 1) ^ 2 + 4 * Real.log ‖q.1‖ ^ 2), by positivity, ?_⟩
  have h2 : HasDerivAt (fun x : ℝ => (q.2 - 1) ^ 2 + 4 * (x + Real.log ‖q.1‖) ^ 2)
      (8 * Real.log ‖q.1‖) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).add_const (Real.log ‖q.1‖)).pow 2).const_mul 4).const_add
      ((q.2 - 1) ^ 2)
    refine this.congr_deriv ?_
    simp only [id, zero_add]
    ring
  have h3 := ((h2.sqrt (by simpa using h1.ne')).add_const (q.2 - 1)).div_const 2
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [radiusSq, log_norm_exp_smul hq.1.1]
  · simp only [zero_add]
    field_simp
    ring

/-- The height of the line of a point near a saddle. -/
theorem log_norm_lineOf {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    Real.log ‖(lineOf q).1‖ = ‖q.1‖ * q.2 := by
  have h1 : q.1 / (‖q.1‖ : ℂ) ≠ 0 := div_ne_zero hq (by simpa using hq)
  have h2 : ‖q.1 / (‖q.1‖ : ℂ)‖ = 1 := by simp [hq]
  rw [lineOf, log_norm_exp_smul h1, h2, Real.log_one, add_zero]

/-- The line of a point near a saddle is near the circle. -/
theorem lineOf_mem_bandDomain {q : ℂ × ℝ} (hq : q ∈ saddleDomain) (h0 : q.1 ≠ 0) :
    lineOf q ∈ bandDomain := by
  have h1 : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have h2 : |q.2| < 1 := (sq_lt_one_iff_abs_lt_one q.2).1 (by linarith [hq.2])
  refine ⟨⟨smul_ne_zero (Real.exp_pos _).ne' (div_ne_zero h0 (by simpa using h0)), ?_⟩, ?_,
    fun h3 => ?_⟩
  · rw [log_norm_lineOf h0, abs_mul, abs_of_pos h1]
    nlinarith [hq.1, abs_nonneg q.2]
  · simp only [lineOf]
    nlinarith [hq.2]
  · rw [log_norm_lineOf h0]
    refine mul_ne_zero h1.ne' fun h4 => ?_
    simp only [lineOf, h4] at h3
    nlinarith

/-- The square of the radius of a point near a saddle. -/
theorem radiusSq_lineOf {q : ℂ × ℝ} (hq : q.1 ≠ 0) : radiusSq (lineOf q) = ‖q.1‖ ^ 2 := by
  rw [radiusSq, log_norm_lineOf hq]
  simp only [lineOf]
  rw [show (1 + ‖q.1‖ ^ 2 - q.2 ^ 2 - 1) ^ 2 + 4 * (‖q.1‖ * q.2) ^ 2 = (‖q.1‖ ^ 2 + q.2 ^ 2) ^ 2 by
    ring, Real.sqrt_sq (by positivity)]
  ring

section Height

variable {k : ℂ → ℝ}

/-- The derivative of a function of the first coordinate. -/
theorem fderiv_comp_fst {q : ℂ × ℝ} (hk : DifferentiableAt ℝ k q.1) (v : ℂ) :
    fderiv ℝ (fun q : ℂ × ℝ => k q.1) q (v, 0) = fderiv ℝ k q.1 v := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => k q.1) _ q := hk.hasFDerivAt.comp q hasFDerivAt_fst
  rw [h1.fderiv]
  rfl

/-- A function that vanishes on the unit circle and increases along the rays is positive outside and
negative inside. -/
theorem mul_log_pos {ζ : ℂ} (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0) (hζ : Real.log ‖ζ‖ ≠ 0)
    (hd : ∀ ξ : ℂ, ξ ≠ 0 → |Real.log ‖ξ‖| ≤ |Real.log ‖ζ‖| →
      DifferentiableAt ℝ k ξ ∧ 0 < fderiv ℝ k ξ ξ) : 0 < k ζ * Real.log ‖ζ‖ := by
  have hne : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have key : ∀ (ξ : ℂ) (x : ℝ), ξ ≠ 0 → 0 < x → |Real.log ‖ξ‖| ≤ |Real.log ‖ζ‖| →
      |x + Real.log ‖ξ‖| ≤ |Real.log ‖ζ‖| → k ξ < k (Real.exp x • ξ) := by
    intro ξ x hξ hx h1 h2
    have h3 : ∀ u ∈ Icc 0 x, |Real.log ‖Real.exp u • ξ‖| ≤ |Real.log ‖ζ‖| := by
      intro u hu
      rw [log_norm_exp_smul hξ]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [hu.1, hu.2]
    have h4 : ∀ u ∈ Icc 0 x, _ := fun u hu =>
      hd (Real.exp u • ξ) (smul_ne_zero (Real.exp_pos u).ne' hξ) (h3 u hu)
    refine lt_of_forall_fderiv_pos (h := fun q => k q.1) (q := (ξ, (0 : ℝ))) hx
      (fun u hu => DifferentiableAt.comp (Real.exp u • ξ, (0 : ℝ)) (h4 u hu).1
        differentiableAt_fst) fun u hu => ?_
    rw [fderiv_comp_fst (h4 u (Ioo_subset_Icc_self hu)).1]
    exact (h4 u (Ioo_subset_Icc_self hu)).2
  have hn : ‖Real.exp (-Real.log ‖ζ‖) • ζ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      Real.exp_log (norm_pos_iff.2 hne), inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  rcases hζ.lt_or_gt with h1 | h1
  · have h2 := key ζ (-Real.log ‖ζ‖) hne (neg_pos.2 h1) le_rfl (by simp)
    rw [h0 _ hn] at h2
    exact mul_pos_of_neg_of_neg h2 h1
  · have h2 := key (Real.exp (-Real.log ‖ζ‖) • ζ) (Real.log ‖ζ‖)
      (smul_ne_zero (Real.exp_pos _).ne' hne) h1 (by rw [hn]; simp) (by rw [hn]; simp)
    rw [h0 _ hn, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h2
    exact mul_pos h2 h1

/-- A function that vanishes on the unit circle and increases along the rays is comparable with the
logarithm of the norm. -/
theorem exists_le_mul_log (hk : ContDiffOn ℝ ∞ k circleDomain) (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0)
    (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ) : ∃ c > 0, ∀ ζ : ℂ, ζ ≠ 0 →
      |Real.log ‖ζ‖| ≤ 1 / 16 → c * Real.log ‖ζ‖ ^ 2 ≤ k ζ * Real.log ‖ζ‖ := by
  have hs : {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ 1 / 16} ⊆ circleDomain := fun ζ hζ =>
    ⟨hζ.1, hζ.2.trans_lt (by norm_num)⟩
  have hd : ContinuousOn (fun ζ : ℂ => fderiv ℝ k ζ ζ) circleDomain :=
    (hk.continuousOn_fderiv_of_isOpen isOpen_circleDomain (by simp)).clm_apply continuousOn_id
  have hne : {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ 1 / 16}.Nonempty := ⟨1, by simp⟩
  obtain ⟨ζ₀, h1, h2⟩ := (isCompact_annulus _).exists_isMinOn hne (hd.mono hs)
  refine ⟨fderiv ℝ k ζ₀ ζ₀ / 2, half_pos (hpos _ (hs h1)), fun ζ hζ h3 => ?_⟩
  by_cases h4 : Real.log ‖ζ‖ = 0
  · simp [h4]
  have h5 := mul_log_pos (k := fun ζ => k ζ - fderiv ℝ k ζ₀ ζ₀ / 2 * Real.log ‖ζ‖) (ζ := ζ)
    (fun ξ hξ => by simp [h0 ξ hξ, hξ]) h4 fun ξ hξ h6 => ?_
  · nlinarith
  have h7 : ξ ∈ {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ 1 / 16} := ⟨hξ, h6.trans h3⟩
  have h8 : DifferentiableAt ℝ k ξ :=
    (hk.contDiffAt (isOpen_circleDomain.mem_nhds (hs h7))).differentiableAt (by simp)
  have h9 : DifferentiableAt ℝ (fun ζ : ℂ => Real.log ‖ζ‖) ξ :=
    (((contDiffAt_id (𝕜 := ℝ) (n := ∞)).norm ℝ hξ).log (norm_ne_zero_iff.2 hξ)).differentiableAt
      (by simp)
  refine ⟨h8.sub (h9.const_mul _), ?_⟩
  have h10 : fderiv ℝ (fun ζ : ℂ => Real.log ‖ζ‖) ξ ξ = 1 := by
    have := fderiv_log_norm (q := (ξ, 0)) hξ
    rwa [fderiv_comp_fst (k := fun ζ : ℂ => Real.log ‖ζ‖) h9] at this
  rw [fderiv_fun_sub h8 (h9.const_mul _), sub_apply, fderiv_const_mul h9,
    smul_apply, h10]
  have h11 : fderiv ℝ k ζ₀ ζ₀ ≤ fderiv ℝ k ξ ξ := h2 h7
  have h12 := hpos _ (hs h1)
  simp only [smul_eq_mul]
  linarith

/-- One below `δ / 2` and zero above `δ`. -/
def fade (δ x : ℝ) : ℝ := Real.smoothTransition (2 - 2 * x / δ)

/-- The cut-off function is smooth. -/
theorem contDiff_fade (δ : ℝ) : ContDiff ℝ ∞ (fade δ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))

/-- The cut-off function has values between zero and one. -/
theorem fade_mem (δ x : ℝ) : fade δ x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off function is one for small arguments. -/
theorem fade_eq_one {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ / 2) : fade δ x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 2 * x / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
    linarith)

/-- The cut-off function is zero for large arguments. -/
theorem fade_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : fade δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 2 * x / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith)

/-- The cut-off function decreases. -/
theorem antitone_fade {δ : ℝ} (hδ : 0 < δ) : Antitone (fade δ) := fun x y hxy =>
  Real.smoothTransition.monotone (by
    have : 2 * x / δ ≤ 2 * y / δ := by gcongr
    linarith)

/-- Where the line `q` meets the surface after the bend, measured by the area `k` from the circle:
the square of the distance from the axis times the height, near the axis. -/
def bentArea (k : ℂ → ℝ) (δ : ℝ) (q : ℂ × ℝ) : ℝ :=
  fade δ (radiusSq q) * (√(radiusSq q) * Real.log ‖q.1‖) + (1 - fade δ (radiusSq q)) * k q.1

variable {δ c : ℝ}

/-- The area is not changed far from the saddle. -/
theorem bentArea_of_le (hδ : 0 < δ) {q : ℂ × ℝ} (h : δ ≤ radiusSq q) : bentArea k δ q = k q.1 := by
  rw [bentArea, fade_eq_zero hδ h]
  ring

/-- The changed area is smooth. -/
theorem contDiffOn_bentArea (hk : ContDiffOn ℝ ∞ k circleDomain) :
    ContDiffOn ℝ ∞ (bentArea k δ) bandDomain := by
  intro q hq
  have h1 := contDiffAt_radiusSq hq
  have h2 := (contDiff_fade δ).contDiffAt.comp q h1
  have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => k q.1) q :=
    (hk.contDiffAt (isOpen_circleDomain.mem_nhds hq.1)).comp q contDiffAt_fst
  exact ((h2.mul ((h1.sqrt (radiusSq_pos hq).ne').mul (contDiffAt_log_norm hq.1.1))).add
    ((contDiffAt_const.sub h2).mul h3)).contDiffWithinAt

/-- Points far from the circle or above it are far from the saddle. -/
theorem le_radiusSq {q : ℂ × ℝ} (hδ : δ ≤ 1 / 200) (hq : q ∈ bandDomain)
    (h : 1 / 16 ≤ |Real.log ‖q.1‖| ∨ 9 / 8 ≤ q.2) : δ ≤ radiusSq q := by
  have h1 := radiusSq_mul q
  have h2 := radiusSq_pos hq
  by_contra! h3
  rcases h with h | h
  · have h4 : (1 / 16) ^ 2 ≤ Real.log ‖q.1‖ ^ 2 := by
      rw [← sq_abs (Real.log ‖q.1‖)]
      gcongr
    nlinarith [hq.2.1]
  · nlinarith [sq_nonneg (Real.log ‖q.1‖)]

/-- The changed area increases along the rays. -/
theorem fderiv_bentArea_pos (hk : ContDiffOn ℝ ∞ k circleDomain)
    (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ)
    (hc : ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ 1 / 16 →
      c * Real.log ‖ζ‖ ^ 2 ≤ k ζ * Real.log ‖ζ‖) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hδc : √δ ≤ c)
    {q : ℂ × ℝ} (hq : q ∈ bandDomain) : 0 < fderiv ℝ (bentArea k δ) q (q.1, 0) := by
  obtain ⟨R, hR, h1⟩ := exists_hasDerivAt_radiusSq hq
  have hσ := radiusSq_pos hq
  have hk1 : DifferentiableAt ℝ k q.1 :=
    (hk.contDiffAt (isOpen_circleDomain.mem_nhds hq.1)).differentiableAt (by simp)
  have h0 : ((Real.exp 0 • q.1, q.2) : ℂ × ℝ) = q := by simp
  have h2 : HasDerivAt (fun x : ℝ => k (Real.exp x • q.1)) (fderiv ℝ k q.1 q.1) 0 := by
    have h3 := hasDerivAt_ray (h := fun q => k q.1) (q := q) (x := 0)
      (by rw [h0]; exact hk1.comp q differentiableAt_fst)
    rwa [h0, Real.exp_zero, one_smul, fderiv_comp_fst hk1] at h3
  have h3 : HasDerivAt (fun x : ℝ => fade δ (radiusSq (Real.exp x • q.1, q.2)))
      (deriv (fade δ) (radiusSq q) * (Real.log ‖q.1‖ * R)) 0 := by
    have h4 := ((contDiff_fade δ).differentiable (by simp) (radiusSq q)).hasDerivAt
    rw [← h0] at h4
    have h5 := h4.comp (0 : ℝ) h1
    rwa [h0] at h5
  have h4 := h1.sqrt (by rw [h0]; exact hσ.ne')
  have h5 := (hasDerivAt_id (0 : ℝ)).add_const (Real.log ‖q.1‖)
  have h6 := (h3.mul (h4.mul h5)).add ((h3.const_sub 1).mul h2)
  have h7 := hasDerivAt_ray (h := bentArea k δ) (q := q) (x := 0) (by
    rw [h0]
    exact ((contDiffOn_bentArea hk).contDiffAt (isOpen_bandDomain.mem_nhds hq)).differentiableAt
      (by simp))
  rw [h0, Real.exp_zero, one_smul] at h7
  have h8 := h7.unique (h6.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    simp only [bentArea, log_norm_exp_smul hq.1.1]
    rfl))
  rw [h8]
  simp only [Pi.mul_apply, id, zero_add, Real.exp_zero, one_smul, Prod.mk.eta]
  have h9 := hpos _ hq.1
  obtain ⟨h10, h11⟩ := fade_mem δ (radiusSq q)
  have h12 : 0 ≤ deriv (fade δ) (radiusSq q) * (Real.log ‖q.1‖ * R) *
      (√(radiusSq q) * Real.log ‖q.1‖ - k q.1) := by
    rcases le_or_gt δ (radiusSq q) with h | h
    · have h13 : IsLocalMin (fade δ) (radiusSq q) :=
        Eventually.of_forall fun x => by rw [fade_eq_zero hδ h]; exact (fade_mem δ x).1
      rw [h13.deriv_eq_zero]
      simp
    · have h13 : |Real.log ‖q.1‖| ≤ 1 / 16 := by
        by_contra! h14
        exact (le_radiusSq hδ' hq (Or.inl h14.le)).not_gt h
      have h14 := hc _ hq.1.1 h13
      have h15 : √(radiusSq q) ≤ c := (Real.sqrt_le_sqrt h.le).trans hδc
      have h16 : deriv (fade δ) (radiusSq q) ≤ 0 := (antitone_fade hδ).deriv_nonpos
      have h17 : Real.log ‖q.1‖ * (√(radiusSq q) * Real.log ‖q.1‖ - k q.1) ≤ 0 := by
        nlinarith [sq_nonneg (Real.log ‖q.1‖)]
      have h18 := mul_nonneg_of_nonpos_of_nonpos h16
        (mul_nonpos_of_nonneg_of_nonpos hR.le h17)
      linarith
  have h13 : 0 < Real.log ‖q.1‖ * R / (2 * √(radiusSq q)) * Real.log ‖q.1‖ + √(radiusSq q) := by
    have h14 := Real.sqrt_pos.2 hσ
    have h15 : Real.log ‖q.1‖ * R / (2 * √(radiusSq q)) * Real.log ‖q.1‖ =
      Real.log ‖q.1‖ ^ 2 * (R / (2 * √(radiusSq q))) := by ring
    rw [h15]
    positivity
  rcases h10.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have h14 := mul_pos h h13
    have h15 := mul_nonneg (sub_nonneg.2 h11) h9.le
    linarith

/-- Multiples of a point in the annulus. -/
theorem mem_circleDomain_smul {ζ : ℂ} (hζ : ζ ≠ 0) {u : ℝ} (hu : |u + Real.log ‖ζ‖| < 1 / 4) :
    Real.exp u • ζ ∈ circleDomain :=
  ⟨smul_ne_zero (Real.exp_pos u).ne' hζ, by rwa [log_norm_exp_smul hζ]⟩

/-- A function that vanishes on the unit circle and increases along the rays has the sign of the
logarithm of the norm. -/
theorem mul_log_pos' (hk : ContDiffOn ℝ ∞ k circleDomain) (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0)
    (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ) {ζ : ℂ} (hζ : ζ ∈ circleDomain)
    (h1 : Real.log ‖ζ‖ ≠ 0) : 0 < k ζ * Real.log ‖ζ‖ :=
  mul_log_pos h0 h1 fun ξ hξ h2 =>
    have h3 : ξ ∈ circleDomain := ⟨hξ, h2.trans_lt hζ.2⟩
    ⟨(hk.contDiffAt (isOpen_circleDomain.mem_nhds h3)).differentiableAt (by simp), hpos ξ h3⟩

/-- The changed area has the sign of the logarithm of the norm. -/
theorem bentArea_mul_log_pos (hk : ContDiffOn ℝ ∞ k circleDomain)
    (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0) (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ) {q : ℂ × ℝ}
    (hq : q ∈ bandDomain) (h1 : Real.log ‖q.1‖ ≠ 0) : 0 < bentArea k δ q * Real.log ‖q.1‖ := by
  have h2 := mul_log_pos' hk h0 hpos hq.1 h1
  obtain ⟨h3, h4⟩ := fade_mem δ (radiusSq q)
  have h5 : 0 < √(radiusSq q) * Real.log ‖q.1‖ ^ 2 :=
    mul_pos (Real.sqrt_pos.2 (radiusSq_pos hq)) (by positivity)
  have h6 : bentArea k δ q * Real.log ‖q.1‖ = fade δ (radiusSq q) *
      (√(radiusSq q) * Real.log ‖q.1‖ ^ 2) + (1 - fade δ (radiusSq q)) *
        (k q.1 * Real.log ‖q.1‖) := by
    rw [bentArea]
    ring
  rw [h6]
  rcases h3.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have h7 := mul_pos h h5
    have h8 := mul_nonneg (sub_nonneg.2 h4) h2.le
    linarith

/-- The changed area is not larger than the area. -/
theorem bentArea_mul_log_le (hc : ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ 1 / 16 →
      c * Real.log ‖ζ‖ ^ 2 ≤ k ζ * Real.log ‖ζ‖) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hδc : √δ ≤ c)
    {q : ℂ × ℝ} (hq : q ∈ bandDomain) :
    bentArea k δ q * Real.log ‖q.1‖ ≤ k q.1 * Real.log ‖q.1‖ := by
  rcases le_or_gt δ (radiusSq q) with h | h
  · rw [bentArea_of_le hδ h]
  have h1 : |Real.log ‖q.1‖| ≤ 1 / 16 := by
    by_contra! h14
    exact (le_radiusSq hδ' hq (Or.inl h14.le)).not_gt h
  have h2 := hc _ hq.1.1 h1
  have h3 : √(radiusSq q) ≤ c := (Real.sqrt_le_sqrt h.le).trans hδc
  have h4 : √(radiusSq q) * Real.log ‖q.1‖ ^ 2 ≤ k q.1 * Real.log ‖q.1‖ :=
    (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans h2
  have h5 := mul_le_mul_of_nonneg_left h4 (fade_mem δ (radiusSq q)).1
  rw [bentArea]
  nlinarith

/-- The point at a height depends only on the ray and the height. -/
theorem pointAt_smul {h' : ℂ × ℝ → ℝ} {q : ℂ × ℝ} (hq : q.1 ≠ 0) {u : ℝ}
    (h1 : h' (Real.exp u • q.1, q.2) = h q) : pointAt h' (Real.exp u • q.1, q.2) = pointAt h q := by
  rw [pointAt, pointAt, h1, log_norm_exp_smul hq, smul_smul, ← Real.exp_add]
  ring_nf

/-- The area increases along the rays. -/
theorem mul_lt_mul_ray (hk : ContDiffOn ℝ ∞ k circleDomain)
    (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ) {ζ : ℂ} (hζ : ζ ∈ circleDomain) {x : ℝ}
    (hx : |x + Real.log ‖ζ‖| < 1 / 4) (hx0 : x ≠ 0) : k ζ * x < k (Real.exp x • ζ) * x := by
  have key : ∀ ξ ∈ circleDomain, ∀ y > 0, |y + Real.log ‖ξ‖| < 1 / 4 →
      k ξ < k (Real.exp y • ξ) := by
    intro ξ hξ y hy h1
    have h2 : ∀ u ∈ Icc 0 y, Real.exp u • ξ ∈ circleDomain := fun u hu =>
      mem_circleDomain_smul hξ.1 (by
        have h3 := abs_lt.1 hξ.2
        rw [abs_lt] at h1 ⊢
        constructor <;> linarith [hu.1, hu.2])
    have h3 : ∀ u ∈ Icc 0 y, DifferentiableAt ℝ k (Real.exp u • ξ) := fun u hu =>
      (hk.contDiffAt (isOpen_circleDomain.mem_nhds (h2 u hu))).differentiableAt (by simp)
    refine lt_of_forall_fderiv_pos (h := fun q => k q.1) (q := (ξ, (0 : ℝ))) hy
      (fun u hu => DifferentiableAt.comp (Real.exp u • ξ, (0 : ℝ)) (h3 u hu)
        differentiableAt_fst) fun u hu => ?_
    rw [fderiv_comp_fst (h3 u (Ioo_subset_Icc_self hu))]
    exact hpos _ (h2 u (Ioo_subset_Icc_self hu))
  rcases hx0.lt_or_gt with h | h
  · have h1 := key (Real.exp x • ζ) (mem_circleDomain_smul hζ.1 hx) (-x) (neg_pos.2 h)
      (by rw [log_norm_exp_smul hζ.1, neg_add_cancel_left]; exact hζ.2)
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at h1
    exact mul_lt_mul_of_neg_right h1 h
  · exact mul_lt_mul_of_pos_right (key ζ hζ x h hx) h

/-- The area and the changed area have the same values on each ray. -/
theorem image_pointAt_bentArea (hk : ContDiffOn ℝ ∞ k circleDomain)
    (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0) (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ)
    (hc : ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| ≤ 1 / 16 →
      c * Real.log ‖ζ‖ ^ 2 ≤ k ζ * Real.log ‖ζ‖) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 200) (hδc : √δ ≤ c) :
    pointAt (bentArea k δ) '' bandDomain = pointAt (fun q => k q.1) '' bandDomain := by
  have hz : ∀ q ∈ bandDomain, Real.log ‖q.1‖ = 0 → bentArea k δ q = k q.1 := by
    intro q hq h1
    have h2 : ‖q.1‖ = 1 := Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hq.1.1) h1
    simp [bentArea, h1, h0 _ h2]
  have hmem : ∀ a b s : ℝ, s ≠ 0 → ∀ x, a * s ≤ x * s → x * s ≤ b * s → x ∈ uIcc a b := by
    intro a b s hs x h1 h2
    rcases hs.lt_or_gt with h | h
    · exact mem_uIcc.2 (Or.inr ⟨(mul_le_mul_right_of_neg h).1 h2, (mul_le_mul_right_of_neg h).1 h1⟩)
    · exact mem_uIcc.2 (Or.inl ⟨le_of_mul_le_mul_right h1 h, le_of_mul_le_mul_right h2 h⟩)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    by_cases h1 : Real.log ‖q.1‖ = 0
    · exact ⟨q, hq, by rw [pointAt, pointAt, hz q hq h1]⟩
    have h2 := bentArea_mul_log_pos (δ := δ) hk h0 hpos hq h1
    have h3 := bentArea_mul_log_le hc hδ hδ' hδc hq
    have h4 : ∀ u ∈ uIcc (-Real.log ‖q.1‖) 0, |u + Real.log ‖q.1‖| < 1 / 4 := by
      intro u hu
      have h5 := abs_lt.1 hq.1.2
      rw [abs_lt]
      rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
    have h5 : ContinuousOn (fun u : ℝ => k (Real.exp u • q.1)) (uIcc (-Real.log ‖q.1‖) 0) :=
      fun u hu => ((hk.continuousOn.continuousAt (isOpen_circleDomain.mem_nhds
        (mem_circleDomain_smul hq.1.1 (h4 u hu)))).comp
          (f := fun u : ℝ => Real.exp u • q.1) (by fun_prop)).continuousWithinAt
    have h6 : ‖Real.exp (-Real.log ‖q.1‖) • q.1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
        Real.exp_log (norm_pos_iff.2 hq.1.1), inv_mul_cancel₀ (norm_ne_zero_iff.2 hq.1.1)]
    obtain ⟨u, hu, h7⟩ := intermediate_value_uIcc h5 (hmem _ _ _ h1 (bentArea k δ q)
      (by rw [h0 _ h6, zero_mul]; exact h2.le) (by simpa using h3))
    refine ⟨(Real.exp u • q.1, q.2), ⟨mem_circleDomain_smul hq.1.1 (h4 u hu), hq.2.1,
      fun _ h8 => ?_⟩, pointAt_smul hq.1.1 h7⟩
    have h9 := h0 _ (Real.eq_one_of_pos_of_log_eq_zero
      (norm_pos_iff.2 (mem_circleDomain_smul hq.1.1 (h4 u hu)).1) h8)
    simp only at h7
    rw [← h7, h9, zero_mul] at h2
    exact h2.false
  · rintro _ ⟨q, hq, rfl⟩
    by_cases h1 : Real.log ‖q.1‖ = 0
    · exact ⟨q, hq, by rw [pointAt, pointAt, hz q hq h1]⟩
    by_cases h2 : 1 / 16 ≤ |Real.log ‖q.1‖|
    · exact ⟨q, hq, by rw [pointAt, pointAt, bentArea_of_le hδ (le_radiusSq hδ' hq (Or.inl h2))]⟩
    rw [not_le, abs_lt] at h2
    obtain ⟨e, he, he', he''⟩ : ∃ e : ℝ, |e| = 1 / 16 ∧ 0 < e * Real.log ‖q.1‖ ∧
        0 < (e - Real.log ‖q.1‖) * Real.log ‖q.1‖ := by
      rcases Ne.lt_or_gt h1 with h | h
      · exact ⟨-(1 / 16), by rw [abs_neg, abs_of_pos (by norm_num)], by nlinarith, by nlinarith⟩
      · exact ⟨1 / 16, abs_of_pos (by norm_num), by nlinarith, by nlinarith⟩
    have hm : ∀ u ∈ uIcc 0 (e - Real.log ‖q.1‖),
        ((Real.exp u • q.1, q.2) : ℂ × ℝ) ∈ bandDomain := by
      intro u hu
      have h3 : |u + Real.log ‖q.1‖| < 1 / 4 ∧ u + Real.log ‖q.1‖ ≠ 0 := by
        have h4 : Real.log ‖q.1‖ < 0 ∧ e = -(1 / 16) ∨ 0 < Real.log ‖q.1‖ ∧ e = 1 / 16 := by
          rcases Ne.lt_or_gt h1 with h | h
          · exact Or.inl ⟨h, by
              rw [← he, abs_of_neg (neg_of_mul_pos_left he' h.le), neg_neg]⟩
          · exact Or.inr ⟨h, by rw [← he, abs_of_pos (pos_of_mul_pos_left he' h.le)]⟩
        rw [abs_lt]
        rcases h4 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
        · rw [uIcc_of_ge (by linarith)] at hu
          exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hu.2]⟩
        · rw [uIcc_of_le (by linarith)] at hu
          exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hu.1]⟩
      refine ⟨mem_circleDomain_smul hq.1.1 h3.1, hq.2.1, fun _ => ?_⟩
      change Real.log ‖Real.exp u • q.1‖ ≠ 0
      rw [log_norm_exp_smul hq.1.1]
      exact h3.2
    have h3 : ContinuousOn (fun u : ℝ => bentArea k δ (Real.exp u • q.1, q.2))
        (uIcc 0 (e - Real.log ‖q.1‖)) := fun u hu =>
      (((contDiffOn_bentArea hk).continuousOn.continuousAt (isOpen_bandDomain.mem_nhds
        (hm u hu))).comp (f := fun u : ℝ => ((Real.exp u • q.1, q.2) : ℂ × ℝ))
          (by fun_prop)).continuousWithinAt
    have h4 := bentArea_mul_log_le hc hδ hδ' hδc hq
    have h5 := mul_lt_mul_ray hk hpos hq.1 (x := e - Real.log ‖q.1‖)
      (by rw [sub_add_cancel, he]; norm_num) (left_ne_zero_of_mul he''.ne')
    obtain ⟨u, hu, h7⟩ := intermediate_value_uIcc h3 (hmem _ _ _ h1 (k q.1) (by simpa using h4) (by
      rw [bentArea_of_le hδ (le_radiusSq hδ' (hm _ right_mem_uIcc) (Or.inl (by
        rw [log_norm_exp_smul hq.1.1, sub_add_cancel, he])))]
      by_contra! h6
      simp only at h6
      nlinarith [mul_pos (sub_pos.2 h5) (sub_pos.2 h6), mul_nonneg (sq_nonneg
        (k (Real.exp (e - Real.log ‖q.1‖) • q.1) - k q.1)) he''.le]))
    exact ⟨_, hm u hu, pointAt_smul (h := fun q => k q.1) hq.1.1 h7⟩


/-- **The bend near a saddle.** A line that meets the surface at the area `k` from the circle passes
the saddle at a point with this product of height and square of the distance from the axis. -/
theorem exists_bend (hk : ContDiffOn ℝ ∞ k circleDomain) (h0 : ∀ ξ : ℂ, ‖ξ‖ = 1 → k ξ = 0)
    (hpos : ∀ ξ ∈ circleDomain, 0 < fderiv ℝ k ξ ξ) :
    ∃ e e' : ℂ × ℝ → ℂ × ℝ, IsShift e ∧ IsShift e' ∧
      (∀ q ∈ bandDomain, e' (e q) = q ∧ e (e' q) = q ∧ 0 < (fderiv ℝ e q).det ∧
        ∃ r : ℝ, 0 < r ∧ (e' q).1 = r • q.1) ∧ (∀ q ∈ bandDomain, ‖q.1‖ = 1 → e q = q) ∧
      ∃ r > 0, ∀ q ∈ saddleDomain, q.1 ≠ 0 → ‖q.1‖ < r → k (e' (lineOf q)).1 = ‖q.1‖ ^ 2 * q.2 := by
  obtain ⟨c, hc, hc'⟩ := exists_le_mul_log hk h0 hpos
  obtain ⟨δ, hδ, hδ', hδc⟩ : ∃ δ > 0, δ ≤ 1 / 200 ∧ √δ ≤ c :=
    ⟨min (1 / 200) (c ^ 2), by positivity, min_le_left _ _,
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans (Real.sqrt_sq hc.le).le⟩
  have hkd : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => k q.1) bandDomain :=
    hk.comp contDiffOn_fst fun q hq => hq.1
  have hkp : ∀ q ∈ bandDomain, 0 < fderiv ℝ (fun q : ℂ × ℝ => k q.1) q (q.1, 0) := fun q hq => by
    rw [fderiv_comp_fst ((hk.contDiffAt (isOpen_circleDomain.mem_nhds hq.1)).differentiableAt
      (by simp))]
    exact hpos _ hq.1
  have hbp : ∀ q ∈ bandDomain, 0 < fderiv ℝ (bentArea k δ) q (q.1, 0) := fun q hq =>
    fderiv_bentArea_pos hk hpos hc' hδ hδ' hδc hq
  obtain ⟨K, hK1, hK2, hK3, hK4, hK5⟩ := exists_pointAt hkd hkp fun q hq h1 =>
    mul_log_pos' hk h0 hpos hq.1 (hq.2.2 h1)
  obtain ⟨P, hP1, hP2, hP3, hP4, hP5⟩ := exists_pointAt (contDiffOn_bentArea hk) hbp
    fun q hq h1 => bentArea_mul_log_pos hk h0 hpos hq (hq.2.2 h1)
  have hKP : K.target = P.target := by
    rw [hK2, hP2, image_pointAt_bentArea hk h0 hpos hc' hδ hδ' hδc]
  have hK : MapsTo K bandDomain P.target := fun q hq => hKP ▸ K.map_source (hK1 ▸ hq)
  have hP : MapsTo P bandDomain K.target := fun q hq => hKP ▸ P.map_source (hP1 ▸ hq)
  have hm : MapsTo (P.symm ∘ K) bandDomain bandDomain := fun q hq => hP1 ▸ P.map_target (hK hq)
  have hm' : MapsTo (K.symm ∘ P) bandDomain bandDomain := fun q hq => hK1 ▸ K.map_target (hP hq)
  have hpk : ∀ q ∈ bandDomain, pointAt (bentArea k δ) (P.symm (K q)) = pointAt (fun q => k q.1) q :=
    fun q hq => by rw [← hP3, P.right_inv (hK hq), hK3]
  have hkp' : ∀ q ∈ bandDomain, pointAt (fun q => k q.1) (K.symm (P q)) =
      pointAt (bentArea k δ) q := fun q hq => by rw [← hK3, K.right_inv (hP hq), hP3]
  have hs : ContDiffOn ℝ ∞ (P.symm ∘ K) bandDomain := hP5.comp (hK1 ▸ hK4) hK
  have hself : ∀ q ∈ bandDomain, 1 / 16 ≤ |Real.log ‖q.1‖| ∨ 9 / 8 ≤ q.2 → P q = K q :=
    fun q hq h1 => by
      rw [hP3, hK3, pointAt, pointAt, bentArea_of_le hδ (le_radiusSq hδ' hq h1)]
  refine ⟨P.symm ∘ K, K.symm ∘ P, ⟨hm, hs, fun q hq => ?_, fun q hq h => ?_⟩,
    ⟨hm', hK5.comp (hP1 ▸ hP4) hP, fun q hq => ?_, fun q hq h => ?_⟩, fun q hq => ⟨?_, ?_, ?_, ?_⟩,
    fun q hq h1 => ?_, √(δ / 2), by positivity, fun q hq h1 h2 => ?_⟩
  · have h1 := congrArg Prod.snd (hpk q hq)
    exact h1
  · rw [Function.comp_apply, ← hself q hq h]
    exact P.left_inv (hP1 ▸ hq)
  · have h1 := congrArg Prod.snd (hkp' q hq)
    exact h1
  · rw [Function.comp_apply, hself q hq h]
    exact K.left_inv (hK1 ▸ hq)
  · rw [Function.comp_apply, Function.comp_apply, P.right_inv (hK hq), K.left_inv (hK1 ▸ hq)]
  · rw [Function.comp_apply, Function.comp_apply, K.right_inv (hP hq), P.left_inv (hP1 ▸ hq)]
  · obtain ⟨L, h1, h2⟩ := exists_hasFDerivAt_pointAt (((contDiffOn_bentArea hk).contDiffAt
      (isOpen_bandDomain.mem_nhds (hm hq))).differentiableAt (by simp)) (hm hq).1.1 (hbp _ (hm hq))
    obtain ⟨L', h3, h4⟩ := exists_hasFDerivAt_pointAt ((hkd.contDiffAt
      (isOpen_bandDomain.mem_nhds hq)).differentiableAt (by simp)) hq.1.1 (hkp q hq)
    have h5 : HasFDerivAt (P.symm ∘ K) (fderiv ℝ (P.symm ∘ K) q) q :=
      ((hs.contDiffAt (isOpen_bandDomain.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h6 := (h1.comp q h5).unique (h3.congr_of_eventuallyEq (by
      filter_upwards [isOpen_bandDomain.mem_nhds hq] with q' hq' using hpk q' hq'))
    rw [← h6] at h4
    have h7 : (L.comp (fderiv ℝ (P.symm ∘ K) q)).det = L.det * (fderiv ℝ (P.symm ∘ K) q).det :=
      LinearMap.det_comp _ _
    rw [h7] at h4
    exact pos_of_mul_pos_right h4 h2.le
  · have h1 := congrArg Prod.fst (hkp' q hq)
    simp only [pointAt] at h1
    have h2 := congrArg (fun z : ℂ => (Real.exp (k (K.symm (P q)).1 -
      Real.log ‖(K.symm (P q)).1‖))⁻¹ • z) h1
    simp only [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul] at h2
    exact ⟨_, by positivity, h2⟩
  · have h2 := hpk q hq
    have hm1 : P.symm (K q) ∈ bandDomain := hm hq
    have h3 : bentArea k δ (P.symm (K q)) = 0 := by
      rw [← log_norm_pointAt (h := bentArea k δ) hm1.1.1, h2,
        log_norm_pointAt (h := fun q => k q.1) hq.1.1, h0 _ h1]
    have h4 : Real.log ‖(P.symm (K q)).1‖ = 0 := by
      by_contra h4
      have h5 := bentArea_mul_log_pos (δ := δ) hk h0 hpos hm1 h4
      rw [h3, zero_mul] at h5
      exact h5.false
    simp only [pointAt, h3, h4, h0 _ h1, h1, Real.log_one, sub_self, Real.exp_zero, one_smul] at h2
    exact h2
  · have h3 := lineOf_mem_bandDomain hq h1
    have h4 := congrArg (fun q : ℂ × ℝ => Real.log ‖q.1‖) (hkp' _ h3)
    simp only [log_norm_pointAt h3.1.1] at h4
    have h5 := log_norm_pointAt (h := fun q => k q.1) (hm' h3).1.1
    rw [← h5, Function.comp_apply, h4, bentArea, radiusSq_lineOf h1, fade_eq_one hδ,
      Real.sqrt_sq (norm_nonneg _), log_norm_lineOf h1]
    · ring
    · exact (Real.lt_sqrt (norm_nonneg _) |>.1 h2).le

end Height

end SeibergWitten.HeegaardPlug
