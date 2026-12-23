import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The closure of a long knot diagram

The diagram of a regular long knot is closed up through the point at infinity. Seen from a point
of the plane that lies off the diagram, it is a complex curve `ζ` without zeros, and `-1 / ζ` is a
closed curve through the origin: on the line of long knots, run through as the cotangent of half an
angle, it is a round circle. The map `z ↦ -1 / z` keeps the orientation of the plane, so the closed
curve is a plane diagram with the crossings of the long knot and with their signs.

## Main definitions

* `SharedLemmas.LongKnot.unroll`: the line, run through once around the circle.
* `SharedLemmas.LongKnot.closedDiagram`: the plane diagram of the closure of a regular long knot.

## Main results

* `SharedLemmas.LongKnot.unroll_of_closeUp_eq`: the double points of the closed curve are those of
  the long curve.
* `SharedLemmas.LongKnot.exists_planeDet_deriv`: the closed curve turns at a double point as the long
  curve does.
-/

open Set Filter Topology Real
open scoped ContDiff
open Knot Diagram

noncomputable section

namespace SharedLemmas.LongKnot

/-! ### The line on the circle -/

/-- The parameter of the line at the angle `t`, minus `h` times the cotangent of `t / 2`: it runs
through the line once while `t` goes once around the circle. -/
def unroll (h t : ℝ) : ℝ := -(h * cos (t / 2)) / sin (t / 2)

variable {h R s t : ℝ}

/-- The angles at infinity are the multiples of a full turn. -/
theorem sameParam_iff : SameParam (0 : Fin 1) 0 s t ↔ sin ((s - t) / 2) = 0 := by
  rw [sin_eq_zero_iff]
  exact (and_iff_right rfl).trans
    (exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩)

/-- The sine of half an angle changes sign after a full turn. -/
theorem sin_add_two_pi_half (t : ℝ) : sin ((t + 2 * π) / 2) = -sin (t / 2) := by
  rw [add_div, mul_div_cancel_left₀ _ two_ne_zero, sin_add_pi]

/-- The parameter on the line depends on the point of the circle alone. -/
theorem unroll_periodic (h : ℝ) : Function.Periodic (unroll h) (2 * π) := fun t => by
  rw [unroll, unroll, sin_add_two_pi_half, add_div, mul_div_cancel_left₀ _ two_ne_zero, cos_add_pi,
    mul_neg, neg_neg, div_neg, neg_div]

/-- The difference of the parameters at two angles. -/
theorem unroll_sub_unroll (hs : sin (s / 2) ≠ 0) (ht : sin (t / 2) ≠ 0) :
    unroll h t - unroll h s = h * sin ((t - s) / 2) / (sin (s / 2) * sin (t / 2)) := by
  rw [unroll, unroll, sub_div, sin_sub]
  field_simp
  ring

/-- The sine of half an angle inside the first turn is positive. -/
theorem sin_half_pos (ht : t ∈ Ioo 0 (2 * π)) : 0 < sin (t / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos ht.1) (by linarith [ht.2])

/-- The parameter on the line increases with the angle. -/
theorem unroll_lt_unroll (hh : 0 < h) (hs : 0 < s) (hst : s < t) (ht : t < 2 * π) :
    unroll h s < unroll h t := by
  have h1 := sin_half_pos ⟨hs, hst.trans ht⟩
  have h2 := sin_half_pos ⟨hs.trans hst, ht⟩
  have h3 := sin_half_pos ⟨sub_pos.2 hst, by linarith⟩
  rw [← sub_pos, unroll_sub_unroll h1.ne' h2.ne']
  positivity

/-- Every parameter of the line belongs to an angle. -/
theorem exists_unroll_eq (hh : 0 < h) (r : ℝ) : ∃ t ∈ Ioo 0 (2 * π), unroll h t = r := by
  have h1 := arctan_lt_pi_div_two (r / h)
  have h2 := neg_pi_div_two_lt_arctan (r / h)
  refine ⟨π + 2 * arctan (r / h), ⟨by linarith, by linarith⟩, ?_⟩
  have h3 : (π + 2 * arctan (r / h)) / 2 = arctan (r / h) + π / 2 := by ring
  rw [unroll, h3, cos_add_pi_div_two, sin_add_pi_div_two, mul_neg, neg_neg, mul_div_assoc,
    ← tan_eq_sin_div_cos, tan_arctan, mul_div_cancel₀ _ hh.ne']

/-- The velocity of the parameter on the line. -/
theorem hasDerivAt_unroll (ht : sin (t / 2) ≠ 0) :
    HasDerivAt (unroll h) (h / (2 * sin (t / 2) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  refine ((h1.cos.const_mul h).fun_neg.fun_div h1.sin ht).congr_deriv ?_
  field_simp
  linear_combination h * sin_sq_add_cos_sq (t / 2)

/-! ### Long curves closed up -/

/-- The closed curve `-1 / ζ` of a long curve `ζ` without zeros. -/
def closeUp (h : ℝ) (ζ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if sin (t / 2) = 0 then 0 else -(ζ (unroll h t))⁻¹

variable {ζ : ℝ → ℂ}

/-- Where the long curve is the line, the closed curve is a circle. -/
theorem closeUp_of_le (hh : 0 < h) (hζ : ∀ r, R ≤ |r| → ζ r = r - h * Complex.I)
    (ht : R * |sin (t / 2)| ≤ h * |cos (t / 2)|) :
    closeUp h ζ t = sin (t / 2) * (cos (t / 2) - sin (t / 2) * Complex.I) / h := by
  by_cases h0 : sin (t / 2) = 0
  · simp [closeUp, h0]
  have hR : R ≤ |unroll h t| := by
    rw [unroll, abs_div, abs_neg, abs_mul, abs_of_pos hh]
    exact (le_div_iff₀ (abs_pos.2 h0)).2 ht
  have h1 := sin_sq_add_cos_sq (t / 2)
  rw [closeUp, if_neg h0, hζ _ hR, ← inv_neg, unroll]
  refine inv_eq_of_mul_eq_one_right ?_
  generalize sin (t / 2) = s at *
  generalize cos (t / 2) = q at *
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast h0
  have h3 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h4 : (s : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  push_cast
  field_simp
  linear_combination h4 - (s : ℂ) ^ 2 * Complex.I_sq

/-- The closed curve near an angle of the line. -/
theorem closeUp_eventuallyEq_of_ne (ht : sin (t / 2) ≠ 0) :
    closeUp h ζ =ᶠ[𝓝 t] fun t => -(ζ (unroll h t))⁻¹ := by
  filter_upwards [(isOpen_ne_fun (f := fun t : ℝ => sin (t / 2)) (by fun_prop)
    continuous_const).mem_nhds ht] with x hx using if_neg hx

/-- The closed curve near an angle at infinity. -/
theorem closeUp_eventuallyEq_of_eq (hh : 0 < h) (hζ : ∀ r, R ≤ |r| → ζ r = r - h * Complex.I)
    (ht : sin (t / 2) = 0) : closeUp h ζ =ᶠ[𝓝 t] fun t =>
      sin (t / 2) * (cos (t / 2) - sin (t / 2) * Complex.I) / h := by
  have h1 : cos (t / 2) ≠ 0 := fun h1 => by simpa [ht, h1] using sin_sq_add_cos_sq (t / 2)
  have h2 : R * |sin (t / 2)| < h * |cos (t / 2)| := by rw [ht]; simpa using by positivity
  filter_upwards [(isOpen_lt (f := fun t : ℝ => R * |sin (t / 2)|)
    (g := fun t : ℝ => h * |cos (t / 2)|) (by fun_prop) (by fun_prop)).mem_nhds h2] with x hx
    using closeUp_of_le hh hζ hx.le

/-- The closed curve is smooth. -/
theorem contDiff_closeUp (hh : 0 < h) (hζ : ∀ r, R ≤ |r| → ζ r = r - h * Complex.I)
    (hs : ContDiff ℝ ∞ ζ) (h0 : ∀ r, ζ r ≠ 0) : ContDiff ℝ ∞ (closeUp h ζ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t / 2 := contDiff_id.div_const 2
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : sin (t / 2) = 0
  · have hsin := Complex.ofRealCLM.contDiff.comp h1.sin
    have hcos := Complex.ofRealCLM.contDiff.comp h1.cos
    exact ((hsin.mul (hcos.sub (hsin.mul contDiff_const))).div_const _).contDiffAt
      |>.congr_of_eventuallyEq (closeUp_eventuallyEq_of_eq hh hζ ht)
  · exact ((hs.contDiffAt.comp t ((contDiff_const.mul h1.cos).neg.contDiffAt.div h1.sin.contDiffAt
      ht)).inv (h0 _)).neg.congr_of_eventuallyEq (closeUp_eventuallyEq_of_ne ht)

/-- The velocity of the closed curve at an angle of the line. -/
theorem hasDerivAt_closeUp (hs : Differentiable ℝ ζ) (h0 : ∀ r, ζ r ≠ 0) (ht : sin (t / 2) ≠ 0) :
    HasDerivAt (closeUp h ζ)
      ((h / (2 * sin (t / 2) ^ 2)) • (deriv ζ (unroll h t) / ζ (unroll h t) ^ 2)) t := by
  have h1 := ((hs _).hasDerivAt.scomp t (hasDerivAt_unroll (h := h) ht)).inv (h0 _)
  refine (h1.neg.congr_deriv ?_).congr_of_eventuallyEq (closeUp_eventuallyEq_of_ne ht)
  rw [neg_div, neg_neg, smul_div_assoc]
  rfl

/-- The closed curve is immersed. -/
theorem deriv_closeUp_ne_zero (hh : 0 < h) (hζ : ∀ r, R ≤ |r| → ζ r = r - h * Complex.I)
    (hs : Differentiable ℝ ζ) (h0 : ∀ r, ζ r ≠ 0) (h1 : ∀ r, deriv ζ r ≠ 0) (t : ℝ) :
    deriv (closeUp h ζ) t ≠ 0 := by
  by_cases ht : sin (t / 2) = 0
  · have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h3 := (h2.sin.ofReal_comp.fun_mul (h2.cos.ofReal_comp.fun_sub
      (h2.sin.ofReal_comp.mul_const Complex.I))).div_const (h : ℂ)
    have h4 : cos (t / 2) ≠ 0 := fun h4 => by simpa [ht, h4] using sin_sq_add_cos_sq (t / 2)
    rw [(closeUp_eventuallyEq_of_eq hh hζ ht).deriv_eq, h3.deriv]
    generalize cos (t / 2) = q at *
    simp [ht, h4, hh.ne']
  · rw [(hasDerivAt_closeUp hs h0 ht).deriv]
    exact smul_ne_zero (by positivity) (div_ne_zero (h1 _) (pow_ne_zero 2 (h0 _)))

/-- Two angles at which the closed curve meets itself belong to two parameters at which the long
curve meets itself. -/
theorem unroll_of_closeUp_eq (hh : 0 < h) (h0 : ∀ r, ζ r ≠ 0)
    (hst : closeUp h ζ s = closeUp h ζ t) (hne : ¬ SameParam (0 : Fin 1) 0 s t) :
    sin (s / 2) ≠ 0 ∧ sin (t / 2) ≠ 0 ∧ ζ (unroll h s) = ζ (unroll h t) ∧
      unroll h s ≠ unroll h t := by
  rw [sameParam_iff] at hne
  by_cases hs : sin (s / 2) = 0 <;> by_cases ht : sin (t / 2) = 0
  · exact absurd (by rw [sub_div, sin_sub, hs, ht, zero_mul, mul_zero, sub_zero]) hne
  · simp [closeUp, hs, ht, h0] at hst
  · simp [closeUp, hs, ht, h0] at hst
  · refine ⟨hs, ht, by simpa [closeUp, hs, ht] using hst, fun h1 => ?_⟩
    have := unroll_sub_unroll (h := h) ht hs
    rw [h1, sub_self, eq_comm, div_eq_zero_iff] at this
    simp [hh.ne', hs, ht, hne] at this

/-! ### The diagram of the closure -/

/-- The complex line as the plane. -/
abbrev toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- Turning and stretching the plane, and rescaling two vectors, multiplies their determinant. -/
theorem planeDet_toPlane (a b : ℝ) (w : ℂ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (toPlane (a • (toPlane.symm u / w))) (toPlane (b • (toPlane.symm v / w))) =
      a * b * Complex.normSq w⁻¹ * planeDet u v := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  generalize w⁻¹ = w
  simp [planeDet, Complex.normSq_apply]
  ring

variable (K : LongKnot)

/-- The projection of a long knot as a complex curve, seen from the point at height `h`. -/
def longCurve (h r : ℝ) : ℂ := toPlane.symm (K.proj r) - h * Complex.I

/-- The projection of a long knot stays below some height. -/
theorem exists_longCurve_ne_zero : ∃ h, 0 < h ∧ ∀ r, longCurve K h r ≠ 0 := by
  obtain ⟨R, hR⟩ := K.eq_line'
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -R) (b := R)).image_of_continuousOn (f := fun r => K r 1)
    ((EuclideanSpace.proj 1).continuous.comp K.contDiff'.continuous).continuousOn).bddAbove
  refine ⟨max M 0 + 1, by positivity, fun r h0 => ?_⟩
  have h1 : K r 1 = max M 0 + 1 := by
    have := congrArg Complex.im h0
    simpa [longCurve, LongKnot.proj, vertProj, sub_eq_zero] using this
  rcases le_total R |r| with h2 | h2
  · have := le_max_right M 0
    simp [hR r h2, LongKnot.line] at h1
    linarith
  · linarith [le_max_left M 0, hM ⟨r, abs_le.1 h2, rfl⟩]

variable {K}

/-- Two points of the complex curve are equal exactly if those of the projection are. -/
theorem longCurve_eq_iff {r r' : ℝ} :
    longCurve K h r = longCurve K h r' ↔ K.proj r = K.proj r' :=
  sub_left_inj.trans toPlane.symm.injective.eq_iff

/-- Far out the complex curve is a horizontal line. -/
theorem exists_longCurve_eq (h : ℝ) : ∃ R, ∀ r, R ≤ |r| → longCurve K h r = r - h * Complex.I :=
  K.eq_line'.imp fun _ hR r hr => by
    simp [longCurve, LongKnot.proj, hR r hr, LongKnot.line, vertProj]

/-- The complex curve is smooth. -/
theorem contDiff_longCurve : ContDiff ℝ ∞ (longCurve K h) :=
  (toPlane.symm.contDiff.comp (vertProjL.contDiff.comp K.contDiff')).sub contDiff_const

/-- The velocity of the complex curve is that of the projection. -/
theorem hasDerivAt_longCurve (r : ℝ) :
    HasDerivAt (longCurve K h) (toPlane.symm (deriv K.proj r)) r :=
  (toPlane.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt r
    (vertProjL.hasFDerivAt.comp_hasDerivAt r
    (K.contDiff'.differentiable (by simp) r).hasDerivAt).differentiableAt.hasDerivAt).sub_const _

/-- The closed curve turns at a double point as the long curve does. -/
theorem exists_planeDet_deriv (hh : 0 < h) (h0 : ∀ r, longCurve K h r ≠ 0)
    (hs : sin (s / 2) ≠ 0) (ht : sin (t / 2) ≠ 0)
    (hst : longCurve K h (unroll h s) = longCurve K h (unroll h t)) :
    ∃ c, 0 < c ∧ planeDet (deriv (fun t => toPlane (closeUp h (longCurve K h) t)) s)
        (deriv (fun t => toPlane (closeUp h (longCurve K h) t)) t) =
      c * planeDet (deriv K.proj (unroll h s)) (deriv K.proj (unroll h t)) := by
  have key {u : ℝ} (hu : sin (u / 2) ≠ 0) := ((toPlane.toContinuousLinearEquiv.hasFDerivAt
    (x := closeUp h (longCurve K h) u)).comp_hasDerivAt u (hasDerivAt_closeUp
      (fun r => (hasDerivAt_longCurve (K := K) (h := h) r).differentiableAt) h0 hu)).deriv
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, (hasDerivAt_longCurve _).deriv] at key
  rw [key hs, key ht, hst, planeDet_toPlane]
  have := Complex.normSq_pos.2 (inv_ne_zero (pow_ne_zero 2 (h0 (unroll h t))))
  exact ⟨_, by positivity, rfl⟩

/-- Of two points over one point of the plane, the first is the upper one exactly if it lies above
some point. -/
theorem exists_lt_iff (hK : K.IsRegular) {r r' : ℝ} (hne : r ≠ r') (h : K.proj r = K.proj r') :
    (∃ x, K.proj r = K.proj x ∧ K x 2 < K r 2) ↔ K r' 2 < K r 2 := by
  refine ⟨fun ⟨x, hx, hlt⟩ => ?_, fun hlt => ⟨r', h, hlt⟩⟩
  rcases hK.2.2 r' r x h.symm hx with h1 | rfl | rfl
  exacts [absurd h1.symm hne, absurd hlt (lt_irrefl _), hlt]

/-- **The closure of a long knot diagram.** The plane diagram of a regular long knot, closed up
through the point at infinity. The overcrossings are those of the long knot. -/
def closedDiagram (hK : K.IsRegular) (hh : 0 < h) (h0 : ∀ r, longCurve K h r ≠ 0) :
    PlaneDiagram 1 where
  toFun _ t := toPlane (closeUp h (longCurve K h) t)
  contDiff' _ :=
    let ⟨_, hR⟩ := exists_longCurve_eq h
    toPlane.contDiff.comp (contDiff_closeUp hh hR contDiff_longCurve h0)
  periodic' _ t := by simp only [closeUp, sin_add_two_pi_half, neg_eq_zero, unroll_periodic h t]
  deriv_ne_zero' _ t := by
    obtain ⟨R, hR⟩ := exists_longCurve_eq h
    have h1 := (contDiff_closeUp hh hR contDiff_longCurve h0).differentiable (by simp) t
    refine (toPlane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      h1.hasDerivAt).deriv.trans_ne (toPlane.map_ne_zero_iff.2 (deriv_closeUp_ne_zero hh hR
        (fun r => (hasDerivAt_longCurve r).differentiableAt) h0 (fun r => ?_) t))
    rw [(hasDerivAt_longCurve r).deriv]
    exact toPlane.symm.map_ne_zero_iff.2 (hK.1 r)
  transversal' i j s t hst hne := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨hs, ht, h1, h2⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective hst) hne
    obtain ⟨c, hc, h3⟩ := exists_planeDet_deriv hh h0 hs ht h1
    exact linearIndependent_of_planeDet_ne_zero (h3 ▸ mul_ne_zero hc.ne'
      (planeDet_ne_zero_of_linearIndependent (hK.2.1 _ _ h2 (longCurve_eq_iff.1 h1))))
  no_triple' i j k s t u hst htu := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain rfl := Subsingleton.elim k 0
    by_contra! hne
    obtain ⟨-, -, h1, h2⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective hst) hne.1
    obtain ⟨-, -, h3, h4⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective htu) hne.2.1
    obtain ⟨-, -, -, h5⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective (hst.trans htu)) hne.2.2
    rcases hK.2.2 _ _ _ (longCurve_eq_iff.1 h1) (longCurve_eq_iff.1 h3) with h | h | h
    exacts [h2 h, h4 h, h5 h]
  IsOver _ t := sin (t / 2) ≠ 0 ∧ ∃ r, K.proj (unroll h t) = K.proj r ∧ K r 2 < K (unroll h t) 2
  isOver_periodic' _ t := by rw [sin_add_two_pi_half, neg_ne_zero, unroll_periodic h t]
  isOver_crossing' i s := by
    rintro ⟨hs, r, hr, hlt⟩
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨t, ht, rfl⟩ := exists_unroll_eq hh r
    have ht := (sin_half_pos ht).ne'
    refine ⟨0, t, by simp only [closeUp, if_neg hs, if_neg ht, longCurve_eq_iff.2 hr],
      fun hst => ?_⟩
    have := unroll_sub_unroll (h := h) ht hs
    rw [sameParam_iff.1 hst, mul_zero, zero_div, sub_eq_zero] at this
    exact hlt.ne (by rw [this])
  isOver_xor' i j s t hst hne := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    obtain ⟨hs, ht, h1, h2⟩ := unroll_of_closeUp_eq hh h0 (toPlane.injective hst) hne
    have h3 := longCurve_eq_iff.1 h1
    rw [and_iff_right hs, and_iff_right ht, exists_lt_iff hK h2 h3,
      exists_lt_iff hK h2.symm h3.symm, not_lt, le_iff_lt_or_eq,
      or_iff_left fun h4 => h2 (K.injective' (eq_of_vertProj_eq_of_apply_two_eq h3 h4.symm))]

end SharedLemmas.LongKnot
