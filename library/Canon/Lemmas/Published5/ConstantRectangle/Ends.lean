/-
A holomorphic function on the rectangle with constant arguments on the edges, and its ends.
-/
import Canon.Lemmas.Published5.ConstantRectangle.DualForm
import Canon.Lemmas.Published5.RegularRectangle.Frames
import Canon.Lemmas.Published5.StraightRectangle.Solution

/-!
# The edge form and its ends

The dual form, as a function without zeros of the coordinates of the strip, is the exponential of a
holomorphic function whose derivative has limits at the two ends of the strip and, in their own
coordinates, at the two marked points.  So it is there, up to a factor with a limit, an exponential
function of the coordinate.

## Main definition

* `Published5.edgeForm`: the dual form in the coordinates of the strip.

## Main results

* `Published5.endLimit_edgeForm`: the ends of the strip.
* `Published5.endLimit_edgeForm_corner`: the marked points.
-/

open scoped ContDiff Real Topology
open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.StraightRectangle hiding sin_mem_slitPlane

noncomputable section

namespace Published5

variable {a l h k : ℝ} {p : ℝ × ℝ}

/-- The logarithm of the dual form. -/
def logDualForm (a l h : ℝ) (z : ℂ) : ℂ :=
  I * l * z - a * Complex.log (sin (π * z / 2)) - a * Complex.log (sin (π * (z - I * h) / 2))

/-- The *edge form*: a function without zeros that is the dual form off the marked points. -/
def edgeForm (a l h : ℝ) (p : ℝ × ℝ) : ℂ :=
  cexp (logDualForm a l h (pt p))

theorem edgeForm_ne_zero (a l h : ℝ) (p : ℝ × ℝ) : edgeForm a l h p ≠ 0 :=
  Complex.exp_ne_zero _

theorem edgeForm_eq (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    edgeForm a l h p = dualForm a a l h (pt p) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pt_mem hp
  rw [mul_comm] at h3 h4
  rw [edgeForm, logDualForm, dualForm,
    cpow_def_of_ne_zero (slitPlane_ne_zero (sin_mem_slitPlane h1 h2)),
    cpow_def_of_ne_zero (slitPlane_ne_zero (sin_mem_slitPlane h3 h4)), ← Complex.exp_add,
    ← Complex.exp_add]
  ring_nf

/-- The derivative of the logarithm of the dual form. -/
def dualFormRate (a l h : ℝ) (z : ℂ) : ℂ :=
  I * l - a * (π / 2) * (cot (π * (z - I * (0 : ℝ)) / 2) + cot (π * (z - I * h) / 2))

/-- In the closed strip without the marked points the logarithm of the dual form is holomorphic. -/
theorem hasFDerivWithinAt_logDualForm (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    HasFDerivWithinAt (fun p => logDualForm a l h (pt p)) (dz (dualFormRate a l h (pt p))) strip
      p := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pt_mem hp
  rw [mul_comm] at h3 h4
  have key : ∀ {c : ℂ}, sin (π * (pt p - c) / 2) ∈ slitPlane →
      HasDerivAt (fun z => Complex.log (sin (π * (z - c) / 2))) (π / 2 * cot (π * (pt p - c) / 2))
        (pt p) := fun {c} hc => by
    refine ((((((hasDerivAt_id (pt p)).sub_const c).const_mul (π : ℂ)).div_const 2).csin).clog
      hc).congr_deriv ?_
    rw [Complex.cot]
    simp only [id]
    ring
  have k0 := key (c := 0) (by simpa using sin_mem_slitPlane h1 h2)
  simp only [sub_zero] at k0
  refine hasFDerivWithinAt_comp_pt (((((hasDerivAt_id (pt p)).const_mul (I * l)).sub
    (k0.const_mul (a : ℂ))).sub ((key (sin_mem_slitPlane h3 h4)).const_mul (a : ℂ))).congr_deriv ?_)
  rw [dualFormRate, ofReal_zero, mul_zero, sub_zero]
  ring

/-- The edge form is holomorphic off the marked points. -/
theorem hasFDerivWithinAt_edgeForm (hp : p ∈ strip \ {(0, 0), (0, h)}) :
    HasFDerivWithinAt (edgeForm a l h) (dz (edgeForm a l h p * dualFormRate a l h (pt p))) strip
      p := by
  refine (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt p
    (hasFDerivWithinAt_logDualForm hp)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [edgeForm]
  ring

theorem contDiffOn_edgeForm (a l h : ℝ) :
    ContDiffOn ℝ ∞ (edgeForm a l h) (strip \ {(0, 0), (0, h)}) := fun p hp => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pt_mem hp
  rw [mul_comm] at h3 h4
  have key : ∀ {c : ℂ}, sin (π * (pt p - c) / 2) ∈ slitPlane →
      AnalyticAt ℂ (fun z => Complex.log (sin (π * (z - c) / 2))) (pt p) := fun {c} hc =>
    ((differentiable_sin.analyticAt _).comp (f := fun z => π * (z - c) / 2)
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div_const)).clog hc
  have k0 := key (c := 0) (by simpa using sin_mem_slitPlane h1 h2)
  simp only [sub_zero] at k0
  exact (((((analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul k0)).sub
    (analyticAt_const.mul (key (sin_mem_slitPlane h3 h4)))).cexp).contDiffAt.restrict_scalars ℝ
      |>.comp p equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt

/-- The cotangent in terms of the half plane point. -/
theorem cot_eq (p : ℝ × ℝ) (c : ℝ) : cot (π * (pt p - I * c) / 2) =
    (halfPlanePoint p * Real.exp (π * c) + 1) /
      (I * (1 - halfPlanePoint p * Real.exp (π * c))) := by
  have e : cexp (2 * I * (π * (pt p - I * c) / 2)) = halfPlanePoint p * Real.exp (π * c) := by
    rw [halfPlanePoint, ofReal_exp, ← Complex.exp_add, pt_eq]
    congr 1
    push_cast
    linear_combination (-(π * c : ℂ)) * I_sq
  rw [Complex.cot_eq_exp_ratio, e]

/-- A quotient of affine functions of a quantity that tends to zero. -/
theorem endLimit_quotient {u : ℝ × ℝ → ℂ} {σ : ℤˣ} (hu : EndLimit u (fun _ => 0) σ)
    {α β γ δ : ℂ} (hδ : δ ≠ 0) :
    EndLimit (fun p => (α * u p + β) / (γ * u p + δ)) (fun _ => β / δ) σ := by
  have hV : IsOpen {a : ℝ × ℂ | γ * a.2 + δ ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hΦ : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => (α * a.2 + β) / (γ * a.2 + δ))
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ {a : ℝ × ℂ | γ * a.2 + δ ≠ 0}) :=
    ((contDiffOn_const.mul contDiffOn_snd).add contDiffOn_const).mul
      (((contDiffOn_const.mul contDiffOn_snd).add contDiffOn_const).inv fun a ha => ha.2)
  exact (hu.comp hV hΦ fun _ _ => by simpa using hδ).congr_limit fun _ _ => by simp

/-- The cotangents at the two ends of the strip. -/
theorem endLimit_cot (c : ℝ) (σ : ℤˣ) :
    EndLimit (fun p => cot (π * (pt p - I * c) / 2)) (fun _ => -(((σ : ℤ) : ℂ) * I)) σ := by
  set r : ℂ := (Real.exp (π * c) : ℂ) with hr
  have hr0 : r ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ((endLimit_quotient endLimit_halfPlanePoint (α := r) (β := 1) (γ := -(I * r))
      I_ne_zero).congr (T₀ := 0) fun p _ _ => ?_).congr_limit fun _ _ => by simp
    rw [cot_eq, ← hr]
    congr 1 <;> ring
  · refine ((endLimit_quotient endLimit_inv_halfPlanePoint (α := 1) (β := r) (γ := I)
      (neg_ne_zero.2 (mul_ne_zero I_ne_zero hr0))).congr (T₀ := 0) fun p _ _ => ?_).congr_limit
        fun _ _ => ?_
    · have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
      refine Eq.trans ?_ (mul_div_mul_left _ _ h0)
      rw [cot_eq, ← hr]
      congr 1 <;> field_simp <;> ring
    · field_simp
      simp

/-- **The ends of the strip.**  There the edge form is, up to a factor with a limit, an exponential
function. -/
theorem endLimit_edgeForm (a l h : ℝ) (σ : ℤˣ) : ∃ c : ℂ, c ≠ 0 ∧
    EndLimit (fun p => cexp (-(I * (l + ((σ : ℤ) : ℂ) * (a * π)) * pt p)) * edgeForm a l h p)
      (fun _ => c) σ := by
  set κ : ℂ := I * (l + ((σ : ℤ) : ℂ) * (a * π)) with hκ
  have hQ : EndLimit (fun p => dualFormRate a l h (pt p) - κ) (fun _ => 0) σ := by
    refine ((((endLimit_cot 0 σ).add (endLimit_cot h σ)).comp_contDiff
      (Φ := fun z : ℂ => I * l - a * (π / 2) * z - κ) (by fun_prop)).congr (T₀ := 0)
        fun p _ _ => rfl).congr_limit fun _ _ => ?_
    rw [hκ]
    ring
  obtain ⟨c, hc⟩ := exists_endLimit_of_fderivWithin (T₀ := |h| + 1)
    (f := fun p => logDualForm a l h (pt p) - κ * pt p) (fun p hp ht =>
      ((hasFDerivWithinAt_logDualForm (endRegion_subset_rectangleStrip σ
        ⟨hp, show |h| < _ by linarith⟩)).sub (hasFDerivWithinAt_comp_pt
          ((hasDerivAt_id (pt p)).const_mul κ))).congr_fderiv (by rw [mul_one, ← map_sub]))
    ((hQ.comp_contDiff dz.contDiff).congr_limit fun _ _ => by simp)
  refine ⟨cexp c, Complex.exp_ne_zero _, (hc.comp_contDiff Complex.contDiff_exp).congr (T₀ := 0)
    fun p _ _ => ?_⟩
  rw [edgeForm, ← Complex.exp_add]
  congr 1
  ring

/-- The cotangents in the coordinates of a marked point. -/
theorem endLimit_cot_corner (c k : ℝ) : EndLimit (fun q =>
    cot (π * (pt (cornerPoint q + (0, k)) - I * c) / 2) * cornerDerivative q)
      (fun _ => if c = k then -(2 * I) else 0) (-1) := by
  set r : ℂ := (Real.exp (π * (c - k)) : ℂ) with hr
  have hcot : ∀ q : ℝ × ℝ, q.2 < 0 → cot (π * (pt (cornerPoint q + (0, k)) - I * c) / 2) =
      ((1 - r) * (halfPlanePoint q)⁻¹ + (1 + r)) /
        (I * (1 + r) * (halfPlanePoint q)⁻¹ + I * (1 - r)) := fun q hq => by
    have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h1 := add_one_ne_zero hq
    have e : halfPlanePoint (cornerPoint q + (0, k)) * Real.exp (π * c) =
        (halfPlanePoint q - 1) / (halfPlanePoint q + 1) * r := by
      rw [← halfPlanePoint_cornerPoint hq, hr, halfPlanePoint, halfPlanePoint, ofReal_exp,
        ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast [Prod.fst_add, Prod.snd_add]
      linear_combination (π * k : ℂ) * I_sq
    have h2 : (1 + (halfPlanePoint q)⁻¹ : ℂ) ≠ 0 := fun h => h1 (by
      field_simp at h
      linear_combination h)
    refine Eq.trans ?_ (mul_div_mul_left _ _ (inv_ne_zero h2))
    rw [cot_eq, e]
    congr 1 <;> field_simp <;> ring
  have hder : EndLimit (fun q => 2 * (1 - (halfPlanePoint q)⁻¹ ^ 2)⁻¹) (fun _ => 2) (-1) :=
    (endLimit_inv_halfPlanePoint.comp (isOpen_univ.prod Metric.isOpen_ball)
      (Φ := fun a => 2 * (1 - a.2 ^ 2)⁻¹) (contDiffOn_inv_one_sub_sq.comp contDiffOn_snd
        fun a ha => ha.2.2) fun _ _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩).congr_limit
          fun _ _ => by simp
  have hc' : ∀ q : ℝ × ℝ, q.2 < 0 →
      cornerDerivative q = (halfPlanePoint q)⁻¹ * (2 * (1 - (halfPlanePoint q)⁻¹ ^ 2)⁻¹) :=
    fun q hq => by
      have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
      rw [cornerDerivative]
      field_simp
  split_ifs with hck
  · refine ((endLimit_mul (EndLimit.const (-I) (-1)) hder).congr (T₀ := 1) fun q _ ht => ?_)
      |>.congr_limit fun _ _ => by ring
    have hq : q.2 < 0 := by simp at ht; linarith
    have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have hr1 : r = 1 := by simp [hr, hck]
    rw [hcot q hq, hc' q hq, hr1]
    field_simp
    rw [I_sq]
    ring
  · have hr1 : I * (1 - r) ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.2 fun e => hck (by
      have h := (Real.exp_eq_one_iff _).1 (ofReal_eq_one.1 e.symm)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left Real.pi_ne_zero)))
    refine (endLimit_mul_zero (endLimit_quotient endLimit_inv_halfPlanePoint (α := 1 - r)
      (β := 1 + r) (γ := I * (1 + r)) hr1) (endLimit_mul hder endLimit_inv_halfPlanePoint
        |>.congr_limit fun _ _ => (mul_zero _).symm)).congr (T₀ := 1) fun q _ ht => ?_
    have hq : q.2 < 0 := by simp at ht; linarith
    rw [hcot q hq, hc' q hq]
    ring

/-- **The marked points.**  In their own coordinates the edge form is, up to a factor with a limit,
an exponential function. -/
theorem endLimit_edgeForm_corner (a l : ℝ) (hh : 0 < h) (hk : k = 0 ∨ k = h) : ∃ c : ℂ, c ≠ 0 ∧
    EndLimit (fun q => cexp (-(I * (a * π) * pt q)) * edgeForm a l h (cornerPoint q + (0, k)))
      (fun _ => c) (-1) := by
  obtain ⟨T, hT1, hT⟩ := exists_corner_mem hh hk
  have hc' : EndLimit cornerDerivative (fun _ => 0) (-1) := by
    refine (endLimit_mul_zero endLimit_cornerDerivative (endLimit_exp Real.pi_pos (-1))).congr
      (T₀ := 0) fun q _ _ => ?_
    rw [mul_right_comm, ← ofReal_mul, ← Real.exp_add]
    simp
  have hQ : EndLimit (fun q => dualFormRate a l h (pt (cornerPoint q + (0, k))) *
      cornerDerivative q - I * (a * π)) (fun _ => 0) (-1) := by
    have h1 := ((endLimit_cot_corner 0 k).add (endLimit_cot_corner h k)).congr_limit
      (m := fun _ => -(2 * I)) fun _ _ => by
        rcases hk with rfl | rfl
        · simp [hh.ne']
        · simp [hh.ne]
    refine (((hc'.comp_contDiff (Φ := fun z : ℂ => I * l * z) (by fun_prop)).add
      (h1.comp_contDiff (Φ := fun z : ℂ => -(a * (π / 2) * z) - I * (a * π))
        (by fun_prop))).congr (T₀ := 0) fun q _ _ => ?_).congr_limit fun _ _ => by ring
    rw [dualFormRate]
    ring
  obtain ⟨c, hc⟩ := exists_endLimit_of_fderivWithin (T₀ := T)
    (f := fun q => logDualForm a l h (pt (cornerPoint q + (0, k))) - I * (a * π) * pt q)
    (fun q hq ht => by
      obtain ⟨h1, h2⟩ := hT q hq (by simpa using ht)
      exact ((hasFDerivWithinAt_comp_cornerPoint h1 (hasFDerivWithinAt_logDualForm h2)).sub
        (hasFDerivWithinAt_comp_pt ((hasDerivAt_id (pt q)).const_mul _))).congr_fderiv (by
          rw [mul_one, ← map_sub]))
    ((hQ.comp_contDiff dz.contDiff).congr_limit fun _ _ => by simp)
  refine ⟨cexp c, Complex.exp_ne_zero _, (hc.comp_contDiff Complex.contDiff_exp).congr (T₀ := 0)
    fun q _ _ => ?_⟩
  rw [edgeForm, ← Complex.exp_add]
  congr 1
  ring

end Published5

end
