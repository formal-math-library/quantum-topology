import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CrescentBand
import Canon.Other.Proofs.Manifold.Surgery.OrientedSlide

/-!
# A slide over a circle of odd framing

The outer of the two circles of the crescent band gets one full twist in its framing, away from
the band. The parallel copy follows the twist, and so does the crescent along its outer side.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.SurgeryExamples

open SpatialFramedLink

/-- One near the angle `π`, zero at angles within `π / 2` of zero. -/
def flank (τ : ℝ) : ℝ := smoothTransition (-2 * cos (2 * π * τ))

/-- An angle that climbs from `0` to `2 π` as the height of the point falls through zero. -/
def turn (τ : ℝ) : ℝ := 2 * π * smoothTransition (1 / 2 - 2 * sin (2 * π * τ))

/-- The radial part of the twisted normal. -/
def radialTurn (τ : ℝ) : ℝ := -(flank τ * sin (turn τ)) / 4

/-- The vertical part of the twisted normal. -/
def upTurn (τ : ℝ) : ℝ := 1 + flank τ * (cos (turn τ) - 1)

/-- The twisted normal of a horizontal circle. -/
def twistVec (τ : ℝ) : EuclideanSpace ℝ (Fin 3) := circle (radialTurn τ) (upTurn τ) τ

/-- The part of a vector along a horizontal circle at the parameter `τ`. -/
def angular (τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -sin (2 * π * τ) * v 0 + cos (2 * π * τ) * v 1

lemma angular_circle (r z τ : ℝ) : angular τ (circle r z τ) = 0 := by
  simp [angular, circle]
  ring

lemma flank_mul_turn_eq_zero {τ : ℝ} (h : -(9 / 10) < cos (2 * π * τ)) :
    flank τ * sin (turn τ) = 0 ∧ flank τ * (cos (turn τ) - 1) = 0 := by
  rcases le_or_gt 0 (cos (2 * π * τ)) with hc | hc
  · rw [flank, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · have hq := sin_sq_add_cos_sq (2 * π * τ)
    rcases le_total 0 (sin (2 * π * τ)) with hs | hs
    · have : 1 / 4 ≤ sin (2 * π * τ) := by nlinarith
      rw [turn, smoothTransition.zero_of_nonpos (by linarith)]
      simp
    · have : sin (2 * π * τ) ≤ -(1 / 4) := by nlinarith
      rw [turn, smoothTransition.one_of_one_le (by linarith)]
      simp

lemma upTurn_eq_one {τ : ℝ} (h : -(9 / 10) < cos (2 * π * τ)) : upTurn τ = 1 := by
  rw [upTurn, (flank_mul_turn_eq_zero h).2, add_zero]

lemma radialTurn_eq_zero {τ : ℝ} (h : -(9 / 10) < cos (2 * π * τ)) : radialTurn τ = 0 := by
  rw [radialTurn, (flank_mul_turn_eq_zero h).1]
  norm_num

lemma flank_eq_one {τ : ℝ} (h : cos (2 * π * τ) ≤ -(1 / 2)) : flank τ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma radialTurn_sq_add_upTurn_sq (τ : ℝ) : (4 * radialTurn τ) ^ 2 + upTurn τ ^ 2 = 1 := by
  rcases lt_or_ge (-(9 / 10)) (cos (2 * π * τ)) with h | h
  · rw [upTurn_eq_one h, radialTurn_eq_zero h]; ring
  · rw [radialTurn, upTurn, flank_eq_one (by linarith)]
    linear_combination sin_sq_add_cos_sq (turn τ)

lemma radialTurn_eq_zero_of_upTurn {τ : ℝ} (h : upTurn τ = 1) : radialTurn τ = 0 := by
  have := radialTurn_sq_add_upTurn_sq τ
  rw [h] at this
  nlinarith

lemma abs_radialTurn_le (τ : ℝ) : |radialTurn τ| ≤ 1 / 4 :=
  abs_le_of_sq_le_sq (by nlinarith [radialTurn_sq_add_upTurn_sq τ, sq_nonneg (upTurn τ)])
    (by norm_num)

lemma abs_upTurn_le (τ : ℝ) : |upTurn τ| ≤ 1 :=
  abs_le_of_sq_le_sq (by nlinarith [radialTurn_sq_add_upTurn_sq τ, sq_nonneg (4 * radialTurn τ)])
    zero_le_one

lemma radialTurn_mul_sin_nonpos (τ : ℝ) : radialTurn τ * sin (2 * π * τ) ≤ 0 := by
  have hp := pi_pos
  have h0 := smoothTransition.nonneg (-2 * cos (2 * π * τ))
  have hn := smoothTransition.nonneg (1 / 2 - 2 * sin (2 * π * τ))
  have hl := smoothTransition.le_one (1 / 2 - 2 * sin (2 * π * τ))
  rcases lt_trichotomy (sin (2 * π * τ)) 0 with hs | hs | hs
  · have : 1 / 2 < smoothTransition (1 / 2 - 2 * sin (2 * π * τ)) :=
      smoothTransition_gt_half (by linarith)
    have : 0 ≤ sin (turn τ - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold turn; nlinarith) (by unfold turn; nlinarith)
    rw [sin_sub_pi] at this
    have : 0 ≤ radialTurn τ := by unfold radialTurn flank; nlinarith
    nlinarith
  · simp [hs]
  · have : smoothTransition (1 / 2 - 2 * sin (2 * π * τ)) < 1 / 2 :=
      smoothTransition_lt_half (by linarith)
    have : 0 ≤ sin (turn τ) :=
      sin_nonneg_of_nonneg_of_le_pi (by unfold turn; nlinarith) (by unfold turn; nlinarith)
    have : radialTurn τ ≤ 0 := by unfold radialTurn flank; nlinarith
    nlinarith

lemma radialTurn_periodic : Function.Periodic radialTurn 1 := fun τ => by
  simp [radialTurn, flank, turn, mul_add]

lemma upTurn_periodic : Function.Periodic upTurn 1 := fun τ => by
  simp [upTurn, flank, turn, mul_add]

lemma periodic_add_int {α : Type*} {f : ℝ → α} (h : Function.Periodic f 1) (x : ℝ) (k : ℤ) :
    f (x + k) = f x := by
  simpa using h.int_mul k x

lemma contDiff_radialTurn : ContDiff ℝ ∞ radialTurn := by unfold radialTurn flank turn; fun_prop

lemma contDiff_upTurn : ContDiff ℝ ∞ upTurn := by unfold upTurn flank turn; fun_prop

lemma contDiff_circle_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r z g : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => circle (r x) (z x) (g x) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [circle] <;> fun_prop

lemma circle_periodic_comp {r z : ℝ → ℝ} (hr : Function.Periodic r 1)
    (hz : Function.Periodic z 1) : Function.Periodic (fun τ => circle (r τ) (z τ) τ) 1 :=
      fun τ => by
  show circle (r (τ + 1)) (z (τ + 1)) (τ + 1) = circle (r τ) (z τ) τ
  rw [hr, hz, circle_periodic]

lemma circle_add_smul (r z a b s τ : ℝ) :
    circle r z τ + s • circle a b τ = circle (r + s * a) (z + s * b) τ := by
  ext j
  fin_cases j <;> simp [circle] <;> ring

lemma angular_deriv {r z g : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    angular (g t) (deriv (fun u => circle (r u) (z u) (g u)) t) =
      r t * (deriv g t * (2 * π)) := by
  have hd := ((contDiff_circle_comp hr hz hg).differentiable (by simp) t).hasDerivAt
  have hl : HasDerivAt (fun u => 2 * π * g u) (2 * π * deriv g t) t :=
    ((hg.differentiable (by simp) t).hasDerivAt).const_mul _
  have hr' := (hr.differentiable (by simp) t).hasDerivAt
  have hc : ∀ j : Fin 3, HasDerivAt (fun u => circle (r u) (z u) (g u) j)
      (deriv (fun u => circle (r u) (z u) (g u)) t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have h0 := hc 0
  have h1 := hc 1
  simp [circle] at h0 h1
  rw [angular]
  show -sin (2 * π * g t) * deriv (fun u => circle (r u) (z u) (g u)) t 0 + _ = _
  simp only [circle]
  rw [h0.unique (hr'.mul hl.cos), h1.unique (hr'.mul hl.sin)]
  linear_combination r t * (deriv g t * (2 * π)) * sin_sq_add_cos_sq (2 * π * g t)

lemma twistVec_ne_zero (τ : ℝ) : twistVec τ ≠ 0 := fun h => by
  have h0 : radialTurn τ * cos (2 * π * τ) = 0 := by
    simpa [twistVec, circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : radialTurn τ * sin (2 * π * τ) = 0 := by
    simpa [twistVec, circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : upTurn τ = 0 := by
    simpa [twistVec, circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have := radialTurn_sq_add_upTurn_sq τ
  have : radialTurn τ = 0 := by
    have := sin_sq_add_cos_sq (2 * π * τ)
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linear_combination radialTurn τ * cos (2 * π * τ) * h0 + radialTurn τ * sin (2 * π * τ) * h1 -
      radialTurn τ ^ 2 * this
  simp_all

lemma twistVec_ne_smul_deriv {r z : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z)
    (h0 : ∀ τ, r τ ≠ 0) (τ c : ℝ) :
    twistVec τ ≠ c • deriv (fun u => circle (r u) (z u) u) τ := fun h => by
  have hc := congrArg (angular τ) h
  have e := angular_deriv hr hz contDiff_id τ
  simp only [id_eq, deriv_id, one_mul] at e
  rw [twistVec, angular_circle] at hc
  have : c * (r τ * (2 * π)) = 0 := by
    rw [← e, hc]
    simp [angular]
    ring
  rcases mul_eq_zero.1 this with rfl | h'
  · exact twistVec_ne_zero τ (by simpa using h)
  · exact mul_ne_zero (h0 τ) two_pi_pos.ne' h'

/-- The outer circle pushed along its twisted normal. -/
lemma outer_add_smul (s τ : ℝ) : circle (exp 1) (-3) τ + s • twistVec τ =
    circle (exp 1 + s * radialTurn τ) (-3 + s * upTurn τ) τ :=
  circle_add_smul ..

/-- The inner circle framed vertically and the outer one with a twist. -/
def twistedBefore : SpatialFramedLink where
  toLink := before.toLink
  framing := ![fun _ => ez, twistVec]
  isFraming := Fin.forall_fin_two.2 ⟨before.isFraming (0 : Fin 2),
    contDiff_circle_comp contDiff_radialTurn contDiff_upTurn contDiff_id,
    circle_periodic_comp radialTurn_periodic upTurn_periodic,
    fun t c => twistVec_ne_smul_deriv contDiff_const contDiff_const (fun _ => exp_ne_zero 1) t c⟩

lemma pushOff_twistedBefore (s τ : ℝ) : twistedBefore.pushOff (1 : Fin 2) s τ =
    circle (exp 1 + s * radialTurn τ) (-3 + s * upTurn τ) τ := outer_add_smul s τ

/-- Zero along the inner side of the crescent and one along the outer. -/
def outerPart (u : ℝ) : ℝ := smoothTransition (2 * cos (2 * π * u) + 1 / 2)

lemma crescentRadius_eq (u : ℝ) : crescentRadius u = exp (2 * outerPart u - 1) := rfl

/-- The angle of the crescent in turns. -/
def crescentTurn (u : ℝ) : ℝ := crescentAngle u / (2 * π)

lemma two_pi_mul_crescentTurn (u : ℝ) : 2 * π * crescentTurn u = crescentAngle u :=
  mul_div_cancel₀ _ two_pi_pos.ne'

lemma crescent_eq_circle (u : ℝ) : crescent u = circle (crescentRadius u) 0 (crescentTurn u) := by
  rw [crescentTurn, circle_eq_of_angle]; rfl

/-- The radial distance of the slid circle from the axis. -/
def slidRadius (u : ℝ) : ℝ :=
  crescentRadius u + 3 * (outerPart u * radialTurn (crescentTurn u))

/-- The height of the slid circle. -/
def slidHeight (u : ℝ) : ℝ := 3 * (outerPart u * (upTurn (crescentTurn u) - 1))

/-- The crescent following the twist along its outer side. -/
def twistedCrescent (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circle (slidRadius u) (slidHeight u) (crescentTurn u)

/-- The framing of the twisted crescent. -/
def twistedCrescentFraming (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circle (outerPart u * radialTurn (crescentTurn u))
    (1 + outerPart u * (upTurn (crescentTurn u) - 1)) (crescentTurn u)

lemma circle_zero_one (τ : ℝ) : circle 0 1 τ = ez := by
  ext j
  fin_cases j <;> simp [circle, ez]

/-- Where the twist does not reach, the twisted crescent is the crescent. -/
lemma twistedCrescent_eq {u : ℝ} (h : upTurn (crescentTurn u) = 1 ∨ outerPart u = 0) :
    twistedCrescent u = crescent u ∧ twistedCrescentFraming u = ez := by
  rw [twistedCrescent, twistedCrescentFraming, slidRadius, slidHeight, crescent_eq_circle]
  rcases h with h | h
  · rw [h, radialTurn_eq_zero_of_upTurn h]; simp [circle_zero_one]
  · rw [h]; simp [circle_zero_one]

/-- Along the outer side it is the parallel copy with its framing. -/
lemma twistedCrescent_eq_pushOff {u : ℝ} (h : outerPart u = 1) :
    twistedCrescent u = twistedBefore.pushOff (1 : Fin 2) 3 (crescentTurn u) ∧
      twistedCrescentFraming u = twistVec (crescentTurn u) := by
  rw [pushOff_twistedBefore, twistedCrescent, twistedCrescentFraming, slidRadius, slidHeight,
    crescentRadius_eq, h, twistVec]
  refine ⟨?_, by simp⟩
  norm_num
  ring_nf

/-- Between the two sides the crescent runs where the first coordinate is positive. -/
lemma cos_crescentTurn_pos {u : ℝ} (h : |cos (2 * π * u)| < 1 / 4) :
    0 < cos (2 * π * crescentTurn u) := by
  have hp := pi_pos
  rw [two_pi_mul_crescentTurn, crescentAngle, add_comm, cos_add_pi]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hq := sin_sq_add_cos_sq (2 * π * u)
  have b := abs_le.1 (abs_sin_le_one (2 * π * u))
  have : 15 / 16 < |sin (2 * π * u)| := by
    nlinarith [sq_abs (sin (2 * π * u)), abs_nonneg (sin (2 * π * u))]
  have hneg : cos (3 * π / 4 * |sin (2 * π * u)|) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by nlinarith)
      (by nlinarith [abs_sin_le_one (2 * π * u)])
  rcases abs_choice (sin (2 * π * u)) with e | e <;> rw [e] at hneg
  · linarith
  · rw [mul_neg, cos_neg] at hneg; linarith

/-- Between the two sides the crescent keeps clear of the twist. -/
lemma upTurn_crescentTurn {u : ℝ} (h : |cos (2 * π * u)| < 1 / 4) :
    upTurn (crescentTurn u) = 1 :=
  upTurn_eq_one (by linarith [cos_crescentTurn_pos h])

lemma twistedCrescent_cases (u : ℝ) :
    upTurn (crescentTurn u) = 1 ∨ outerPart u = 0 ∨ outerPart u = 1 := by
  rcases lt_or_ge |cos (2 * π * u)| (1 / 4) with h | h
  · exact .inl (upTurn_crescentTurn h)
  · rcases le_abs'.1 h with h | h
    · exact .inr (.inl (smoothTransition.zero_of_nonpos (by linarith)))
    · exact .inr (.inr (smoothTransition.one_of_one_le (by linarith)))

lemma exp_one_gt : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp one_ne_zero]

lemma exp_neg_one_lt : exp (-1) < 1 := exp_lt_one_iff.2 (by norm_num)

lemma pushOff_radius_gt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) (τ : ℝ) :
    1 < exp 1 + s * radialTurn τ := by
  have := abs_le.1 (abs_radialTurn_le τ)
  have := exp_one_gt
  nlinarith [hs.1, hs.2]

lemma slidRadius_pos (u : ℝ) : 0 < slidRadius u := by
  rcases twistedCrescent_cases u with h | h | h
  · simp [slidRadius, radialTurn_eq_zero_of_upTurn h, crescentRadius, exp_pos]
  · simp [slidRadius, h, crescentRadius, exp_pos]
  · rw [slidRadius, crescentRadius_eq, h]
    have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn u)
    norm_num
    linarith

lemma contDiff_crescentRadius : ContDiff ℝ ∞ crescentRadius :=
  contDiff_exp.comp (contDiff_step.comp (contDiff_cos.comp (contDiff_const.mul contDiff_id)))

lemma contDiff_crescentTurn : ContDiff ℝ ∞ crescentTurn := by
  unfold crescentTurn crescentAngle; fun_prop

lemma contDiff_outerPart : ContDiff ℝ ∞ outerPart := by unfold outerPart; fun_prop

lemma contDiff_slidRadius : ContDiff ℝ ∞ slidRadius :=
  contDiff_crescentRadius.add (contDiff_const.mul
    (contDiff_outerPart.mul (contDiff_radialTurn.comp contDiff_crescentTurn)))

lemma contDiff_slidHeight : ContDiff ℝ ∞ slidHeight :=
  contDiff_const.mul (contDiff_outerPart.mul
    ((contDiff_upTurn.comp contDiff_crescentTurn).sub contDiff_const))

lemma contDiff_twistedCrescent : ContDiff ℝ ∞ twistedCrescent :=
  contDiff_circle_comp contDiff_slidRadius contDiff_slidHeight contDiff_crescentTurn

lemma contDiff_twistedCrescentFraming : ContDiff ℝ ∞ twistedCrescentFraming :=
  contDiff_circle_comp (contDiff_outerPart.mul (contDiff_radialTurn.comp contDiff_crescentTurn))
    (contDiff_const.add (contDiff_outerPart.mul
      ((contDiff_upTurn.comp contDiff_crescentTurn).sub contDiff_const)))
    contDiff_crescentTurn

lemma deriv_crescentTurn (u : ℝ) :
    deriv crescentTurn u = 3 * π / 4 * cos (2 * π * u) := by
  have hl : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  refine (((hl.sin.const_mul (3 * π / 4)).const_add π).div_const (2 * π)).deriv.trans ?_
  field_simp

/-- At the turning points of the angle the curve is the crescent, vertically framed, nearby. -/
lemma eventuallyEq_crescent {u : ℝ} (h : cos (2 * π * u) = 0) :
    (twistedCrescent =ᶠ[𝓝 u] crescent) ∧ twistedCrescentFraming u = ez := by
  have hc : ContinuousAt (fun x => |cos (2 * π * x)|) u := by fun_prop
  refine ⟨?_, (twistedCrescent_eq (.inl (upTurn_crescentTurn (by simp [h])))).2⟩
  filter_upwards [hc.eventually_lt continuousAt_const (show |cos (2 * π * u)| < 1 / 4 by simp [h])]
    with x hx using (twistedCrescent_eq (.inl (upTurn_crescentTurn hx))).1

lemma twistedCrescent_dot (u : ℝ) :
    angular (crescentTurn u) (deriv twistedCrescent u) =
      slidRadius u * (3 * π / 4 * cos (2 * π * u) * (2 * π)) := by
  rw [← deriv_crescentTurn]
  exact angular_deriv contDiff_slidRadius contDiff_slidHeight contDiff_crescentTurn u

lemma deriv_twistedCrescent_ne_zero (u : ℝ) : deriv twistedCrescent u ≠ 0 := fun h => by
  have e := twistedCrescent_dot u
  rw [h] at e
  have hc : cos (2 * π * u) = 0 := by
    simpa [angular, (slidRadius_pos u).ne', pi_ne_zero] using e.symm
  exact deriv_crescent_ne_zero u ((eventuallyEq_crescent hc).1.deriv_eq ▸ h)

lemma twistedCrescentFraming_ne_zero (u : ℝ) : twistedCrescentFraming u ≠ 0 := by
  have hz : ez ≠ 0 := fun h => by
    simpa [ez] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  rcases twistedCrescent_cases u with h | h | h
  · rwa [(twistedCrescent_eq (.inl h)).2]
  · rwa [(twistedCrescent_eq (.inr h)).2]
  · rw [(twistedCrescent_eq_pushOff h).2]; exact twistVec_ne_zero _

lemma twistedCrescentFraming_ne_smul (u c : ℝ) :
    twistedCrescentFraming u ≠ c • deriv twistedCrescent u := fun h => by
  have e := congrArg (angular (crescentTurn u)) h
  rw [twistedCrescentFraming, angular_circle] at e
  have e' : c * (slidRadius u * (3 * π / 4 * cos (2 * π * u) * (2 * π))) = 0 := by
    rw [← twistedCrescent_dot, e]
    simp [angular]
    ring
  rcases mul_eq_zero.1 e' with rfl | e'
  · exact twistedCrescentFraming_ne_zero u (by simpa using h)
  · have hc : cos (2 * π * u) = 0 := by simpa [(slidRadius_pos u).ne', pi_ne_zero] using e'
    rw [(eventuallyEq_crescent hc).2, (eventuallyEq_crescent hc).1.deriv_eq] at h
    simpa [ez, deriv_crescent_two] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h

lemma crescentTurn_periodic : Function.Periodic crescentTurn 1 := fun u => by
  simp [crescentTurn, crescentAngle, mul_add]

lemma outerPart_periodic : Function.Periodic outerPart 1 := fun u => by simp [outerPart, mul_add]

lemma twistedCrescent_periodic : Function.Periodic twistedCrescent 1 := fun u => by
  simp [twistedCrescent, slidRadius, slidHeight, crescentRadius_eq, crescentTurn_periodic u,
    outerPart_periodic u]

lemma twistedCrescentFraming_periodic : Function.Periodic twistedCrescentFraming 1 := fun u => by
  simp [twistedCrescentFraming, crescentTurn_periodic u, outerPart_periodic u]

lemma twistedCrescent_eq_imp {s t : ℝ} (h : twistedCrescent s = twistedCrescent t) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨hr, -, k, hk⟩ := circle_eq_imp (slidRadius_pos s) (slidRadius_pos t) h
  refine crescent_eq_imp ?_
  have hu : upTurn (crescentTurn t) = upTurn (crescentTurn s) := by
    rw [hk, periodic_add_int upTurn_periodic]
  by_cases hone : upTurn (crescentTurn s) = 1
  · rw [← (twistedCrescent_eq (.inl hone)).1, h, (twistedCrescent_eq (.inl (hu.trans hone))).1]
  have hw : ∀ u, upTurn (crescentTurn u) ≠ 1 →
      (outerPart u = 0 ∧ slidRadius u = exp (-1)) ∨ (outerPart u = 1 ∧ 1 < slidRadius u) := by
    intro u hu
    rcases twistedCrescent_cases u with h | h | h
    · exact absurd h hu
    · exact .inl ⟨h, by simp [slidRadius, crescentRadius_eq, h]⟩
    · refine .inr ⟨h, ?_⟩
      have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn u)
      rw [slidRadius, crescentRadius_eq, h]
      norm_num
      linarith
  have := exp_neg_one_lt
  have hwe : outerPart s = outerPart t := by
    rcases hw s hone, hw t (hu ▸ hone) with ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨a', b'⟩ | ⟨a', b'⟩⟩ <;>
      first | exact a.trans a'.symm | linarith
  rw [crescent_eq_circle, crescent_eq_circle, crescentRadius_eq, crescentRadius_eq, hwe, hk]
  exact (periodic_add_int (circle_periodic _ _) _ k).symm

lemma twistedCrescent_ne_outer (u τ : ℝ) : twistedCrescent u ≠ circle (exp 1) (-3) τ := fun h => by
  rcases twistedCrescent_cases u with c | c | c
  · exact crescent_ne_circle u τ ((twistedCrescent_eq (.inl c)).1 ▸ h)
  · exact crescent_ne_circle u τ ((twistedCrescent_eq (.inr c)).1 ▸ h)
  · rw [(twistedCrescent_eq_pushOff c).1, pushOff_twistedBefore] at h
    obtain ⟨hr, hz, -⟩ := circle_eq_imp
      (zero_lt_one.trans (pushOff_radius_gt (by norm_num) _)) (exp_pos _) h
    have := radialTurn_sq_add_upTurn_sq (crescentTurn u)
    rw [show radialTurn (crescentTurn u) = 0 by linarith,
      show upTurn (crescentTurn u) = 0 by linarith] at this
    norm_num at this

/-- The two components after the twisted slide. -/
def twistedAfterCurve : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![twistedCrescent, circle (exp 1) (-3)]

lemma twistedAfterCurve_eq_imp : ∀ i j : Fin 2, ∀ s t,
    twistedAfterCurve i s = twistedAfterCurve j t → i = j ∧ ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun _ _ h => ⟨rfl, twistedCrescent_eq_imp h⟩,
      fun s t h => absurd h (twistedCrescent_ne_outer s t)⟩,
    Fin.forall_fin_two.2 ⟨fun s t h => absurd h.symm (twistedCrescent_ne_outer t s),
      fun _ _ h => ⟨rfl, (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2⟩⟩⟩

/-- The twisted crescent and the twisted outer circle. -/
def twistedAfter : SpatialFramedLink where
  numComponents := 2
  curve := twistedAfterCurve
  smooth := Fin.forall_fin_two.2 ⟨contDiff_twistedCrescent, contDiff_circle _ _⟩
  periodic := Fin.forall_fin_two.2 ⟨twistedCrescent_periodic, circle_periodic _ _⟩
  deriv_ne_zero := Fin.forall_fin_two.2
    ⟨deriv_twistedCrescent_ne_zero, deriv_circle_ne_zero (exp_ne_zero _) _⟩
  eq_imp := twistedAfterCurve_eq_imp
  framing := ![twistedCrescentFraming, twistVec]
  isFraming := Fin.forall_fin_two.2
    ⟨⟨contDiff_twistedCrescentFraming, twistedCrescentFraming_periodic,
      twistedCrescentFraming_ne_smul⟩, twistedBefore.isFraming (1 : Fin 2)⟩

lemma twistedBefore_isParallelWidth : twistedBefore.IsParallelWidth (1 : Fin 2) 3 := by
  refine ⟨by norm_num, fun s hs t => ?_, fun s hs r hr t u h => ?_, fun k hk s hs t u h => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have hd : twistedBefore.pushOff (1 : Fin 2) s =
        fun x => circle (exp 1 + s * radialTurn x) (-3 + s * upTurn x) x :=
      funext (pushOff_twistedBefore s)
    have hr' : ContDiff ℝ ∞ fun x => exp 1 + s * radialTurn x :=
      contDiff_const.add (contDiff_const.mul contDiff_radialTurn)
    have hz' : ContDiff ℝ ∞ fun x => -3 + s * upTurn x :=
      contDiff_const.add (contDiff_const.mul contDiff_upTurn)
    have e := angular_deriv hr' hz' contDiff_id t
    simp only [id_eq, deriv_id, one_mul] at e
    have h := congrArg (angular t) hab
    have ht : angular t (twistedBefore.framing (1 : Fin 2) t) = 0 := angular_circle _ _ t
    rw [hd] at hab h
    have : a * ((exp 1 + s * radialTurn t) * (2 * π)) = 0 := by
      rw [← e]
      simp only [angular] at ht h ⊢
      simp at h
      linear_combination h - b * ht
    obtain rfl : a = 0 := (mul_eq_zero.1 this).resolve_right
      (mul_ne_zero (zero_lt_one.trans (pushOff_radius_gt hs t)).ne' two_pi_pos.ne')
    have hb : b • twistVec t = 0 := by
      rw [zero_smul, zero_add] at hab
      exact hab
    exact ⟨rfl, (smul_eq_zero.1 hb).resolve_right (twistVec_ne_zero t)⟩
  · rw [pushOff_twistedBefore, pushOff_twistedBefore] at h
    obtain ⟨e1, e2, k, rfl⟩ := circle_eq_imp (zero_lt_one.trans (pushOff_radius_gt hs t))
      (zero_lt_one.trans (pushOff_radius_gt hr _)) h
    refine ⟨?_, k, rfl⟩
    rw [periodic_add_int radialTurn_periodic] at e1
    rw [periodic_add_int upTurn_periodic] at e2
    have := radialTurn_sq_add_upTurn_sq t
    have : (s - r) ^ 2 = 0 := by
      linear_combination 16 * (s - r) * radialTurn t * e1 + (s - r) * upTurn t * e2 -
        (s - r) ^ 2 * this
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  · obtain rfl : k = (0 : Fin 2) := (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) k hk
    rw [pushOff_twistedBefore] at h
    obtain ⟨hr, -⟩ := circle_eq_imp (zero_lt_one.trans (pushOff_radius_gt hs t)) (exp_pos _) h
    linarith [pushOff_radius_gt hs t, exp_neg_one_lt]

lemma chart_zero_pos (q : EuclideanSpace ℝ (Fin 3)) : 0 < chart q 0 := by
  simp [chart]
  exact mul_pos (exp_pos _) (cos_arctan_pos _)

/-- Where it is drawn in the chart, the twisted crescent is the crescent. -/
lemma twistedCrescent_of_chart {u : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : twistedCrescent u = chart q) :
    twistedCrescent u = crescent u ∧ twistedCrescentFraming u = ez := by
  refine twistedCrescent_eq (.inl (upTurn_eq_one ?_))
  have hx := chart_zero_pos q
  rw [← h] at hx
  simp [twistedCrescent, circle] at hx
  have := slidRadius_pos u
  nlinarith

/-- In the chart the parallel copy is the outer circle at height zero. -/
lemma pushOff_of_chart {τ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : circle (exp 1) 0 τ = chart q ∨ twistedBefore.pushOff (1 : Fin 2) 3 τ = chart q) :
    twistedBefore.pushOff (1 : Fin 2) 3 τ = circle (exp 1) 0 τ ∧ twistVec τ = ez := by
  have hx := chart_zero_pos q
  have hc : 0 < cos (2 * π * τ) := by
    rcases h with h | h <;> rw [← h] at hx
    · simp [circle] at hx
      nlinarith [exp_pos (1 : ℝ)]
    · rw [pushOff_twistedBefore] at hx
      simp [circle] at hx
      have := zero_lt_one.trans (pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) τ)
      nlinarith
  rw [pushOff_twistedBefore, twistVec, upTurn_eq_one (by linarith),
    radialTurn_eq_zero (by linarith)]
  exact ⟨by norm_num, circle_zero_one τ⟩

lemma range_twistedCrescent_diff :
    range twistedCrescent \ chart '' bandCube =
      (range (circle (exp (-1)) 0) ∪ range (twistedBefore.pushOff (1 : Fin 2) 3)) \
        chart '' bandCube := by
  ext p
  constructor
  · rintro ⟨⟨u, rfl⟩, hn⟩
    refine ⟨?_, hn⟩
    rcases twistedCrescent_cases u with c | c | c
    · rw [(twistedCrescent_eq (.inl c)).1] at hn ⊢
      rcases (crescent_range_diff.subset ⟨⟨u, rfl⟩, hn⟩).1 with h | ⟨s, hs⟩
      · exact .inl h
      · right
        obtain ⟨-, -, k, hk⟩ := circle_eq_imp (exp_pos _) (exp_pos _)
          (hs.trans (crescent_eq_circle u))
        refine ⟨crescentTurn u, ?_⟩
        rw [← hs, pushOff_twistedBefore, c, radialTurn_eq_zero_of_upTurn c, hk]
        norm_num
        exact periodic_add_int (circle_periodic _ _) s k
    · exact .inl ⟨crescentTurn u, by
        rw [(twistedCrescent_eq (.inr c)).1, crescent_eq_circle, crescentRadius_eq, c]; norm_num⟩
    · exact .inr ⟨crescentTurn u, (twistedCrescent_eq_pushOff c).1.symm⟩
  · rintro ⟨hp, hn⟩
    refine ⟨?_, hn⟩
    have hout : ∀ a τ, crescentRadius a = exp 1 → crescent a = circle (exp 1) 0 τ →
        twistedCrescent a = twistedBefore.pushOff (1 : Fin 2) 3 τ := fun a τ hr h => by
      have hw : outerPart a = 1 := by
        rw [crescentRadius_eq] at hr
        linarith [exp_injective hr]
      obtain ⟨-, -, k, rfl⟩ := circle_eq_imp (exp_pos _) (exp_pos _)
        ((crescent_eq_circle a ▸ h : circle (crescentRadius a) 0 (crescentTurn a) = _))
      rw [(twistedCrescent_eq_pushOff hw).1, pushOff_twistedBefore, pushOff_twistedBefore,
        periodic_add_int radialTurn_periodic, periodic_add_int upTurn_periodic,
        periodic_add_int (circle_periodic _ _)]
    rcases hp with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · obtain ⟨⟨u, hu⟩, -⟩ := crescent_range_diff.symm.subset ⟨.inl ⟨τ, rfl⟩, hn⟩
      have hr : exp (2 * outerPart u - 1) = exp (-1) :=
        (circle_eq_imp (exp_pos _) (exp_pos _) ((crescent_eq_circle u).symm.trans hu)).1
      exact ⟨u, (twistedCrescent_eq (.inr (by linarith [exp_injective hr]))).1.trans hu⟩
    · have hn' : circle (exp 1) 0 τ ∉ chart '' bandCube := fun ⟨q, hq, h⟩ =>
        hn ⟨q, hq, h.trans (pushOff_of_chart (.inl h.symm)).1.symm⟩
      obtain ⟨⟨u, hu⟩, -⟩ := crescent_range_diff.symm.subset ⟨.inr ⟨τ, rfl⟩, hn'⟩
      exact ⟨u, hout u τ (circle_eq_imp (exp_pos _) (exp_pos _)
        ((crescent_eq_circle u).symm.trans hu)).1 hu⟩

/-- The slide of the inner circle over the twisted one. -/
theorem twistedBefore_isBandedAlong : twistedBefore.IsBandedAlong twistedAfter
    (Equiv.refl (Fin 2)) (0 : Fin 2) (1 : Fin 2) 3 chart := by
  have h1 : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
  refine ⟨show (0 : Fin 2) ≠ 1 by decide, twistedBefore_isParallelWidth, contDiff_chart,
    Function.LeftInverse.injective unchart_chart, fderiv_chart_injective, fun k hk => ?_,
    fun k hk => ?_, preimage_circle (-1) (by norm_num), ?_, ?_, range_twistedCrescent_diff, ?_,
    isVertical _, ?_, ?_, ?_, ?_⟩
  · obtain rfl := h1 k hk
    exact ⟨rfl, rfl⟩
  · obtain rfl := h1 k hk
    rw [Set.disjoint_left]
    rintro - ⟨t, rfl⟩ ⟨q, hq, h⟩
    exact circle_outside (by norm_num) q hq t h.symm
  · rw [← preimage_circle 1 (by norm_num)]
    ext q
    refine and_congr_left fun _ => ⟨?_, ?_⟩ <;> rintro ⟨τ, h⟩
    · exact ⟨τ, (pushOff_of_chart (.inr h)).1.symm.trans h⟩
    · exact ⟨τ, (pushOff_of_chart (.inl h)).1.trans h⟩
  · intro r hr t q _ hq h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp only [pushOff_twistedBefore] at h2
    simp [chart, circle, hq] at h2
    have := abs_le.1 (abs_upTurn_le t)
    nlinarith [hr.1, hr.2]
  · rintro q ⟨⟨u, hu⟩, hq⟩
    have hu' : twistedCrescent u = chart q := hu
    exact crescent_inside ⟨⟨u, (twistedCrescent_of_chart hu').1.symm.trans hu'⟩, hq⟩
  · intro t q _ h
    exact ⟨1, one_pos, ((pushOff_of_chart (.inr h.symm)).2.trans (fderiv_chart_ez q).symm).trans
      (one_smul ℝ _).symm⟩
  · intro t q _ h
    have h' : twistedCrescent t = chart q := h.symm
    exact ⟨1, one_pos, ((twistedCrescent_of_chart h').2.trans (fderiv_chart_ez q).symm).trans
      (one_smul ℝ _).symm⟩
  · intro t s _ h
    have h' : twistedCrescent t = circle (exp (-1)) 0 s := h
    refine ⟨1, one_pos, (one_smul ℝ ez).symm ▸ ?_⟩
    rcases twistedCrescent_cases t with c | c | c
    · exact (twistedCrescent_eq (.inl c)).2
    · exact (twistedCrescent_eq (.inr c)).2
    · rw [(twistedCrescent_eq_pushOff c).1, pushOff_twistedBefore] at h'
      have hr := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn t)
      obtain ⟨e, -⟩ := circle_eq_imp (zero_lt_one.trans hr) (exp_pos _) h'
      linarith [exp_neg_one_lt]
  · intro t s _ h
    have h' : twistedCrescent t = _ := h.trans (pushOff_twistedBefore 3 s)
    refine ⟨1, one_pos, (one_smul ℝ (twistVec s)).symm ▸ ?_⟩
    show twistedCrescentFraming t = twistVec s
    have hr := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num)
    obtain ⟨e, -, k, rfl⟩ := circle_eq_imp (slidRadius_pos t) (zero_lt_one.trans (hr s)) h'
    have hv : twistVec (crescentTurn t + k) = twistVec (crescentTurn t) :=
      periodic_add_int (circle_periodic_comp radialTurn_periodic upTurn_periodic) (crescentTurn t) k
    rw [hv]
    rcases twistedCrescent_cases t with c | c | c
    · rw [(twistedCrescent_eq (.inl c)).2, twistVec, c, radialTurn_eq_zero_of_upTurn c,
        circle_zero_one]
    · have := hr (crescentTurn t + k)
      simp [slidRadius, crescentRadius_eq, c] at e
      linarith [exp_neg_one_lt]
    · exact (twistedCrescent_eq_pushOff c).2

/-- The twisted slide is a handle slide. -/
theorem twistedBefore_isHandleSlide : twistedBefore.IsHandleSlide twistedAfter :=
  ⟨twistedBefore, twistedAfter, isIsotopicUnoriented_refl _,
    ⟨Equiv.refl (Fin 2), (0 : Fin 2), (1 : Fin 2), 3, chart, twistedBefore_isBandedAlong⟩,
    isIsotopicUnoriented_refl _⟩

/-- The radius of the circle on the way from the unit circle to the outer one. -/
def familyRadius (r : ℝ) : ℝ := 1 + smoothTransition r * (exp 1 - 1)

lemma one_le_familyRadius (r : ℝ) : 1 ≤ familyRadius r := by
  have := exp_one_gt
  have := smoothTransition.nonneg r
  unfold familyRadius
  nlinarith

/-- The height of the circle on that way. -/
def familyHeight (r : ℝ) : ℝ := -3 * smoothTransition r

/-- On that way the once twisted normal is turned a quarter. -/
def turnedField (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circle (cos (2 * π * t + π / 2 * smoothTransition r))
    (sin (2 * π * t + π / 2 * smoothTransition r)) t

/-- Then it is carried to the twisted normal. -/
def blendedField (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circle ((1 - smoothTransition r) * -sin (2 * π * t) + smoothTransition r * radialTurn t)
    ((1 - smoothTransition r) * cos (2 * π * t) + smoothTransition r * upTurn t) t

lemma blended_ne_zero (r t : ℝ)
    (h0 : (1 - smoothTransition r) * -sin (2 * π * t) + smoothTransition r * radialTurn t = 0)
    (h1 : (1 - smoothTransition r) * cos (2 * π * t) + smoothTransition r * upTurn t = 0) :
    False := by
  have hp := pi_pos
  have hn := smoothTransition.nonneg r
  have hl := smoothTransition.le_one r
  rcases hl.lt_or_eq with hl | hl
  · have hs : sin (2 * π * t) = 0 := by
      have hm := mul_nonpos_of_nonneg_of_nonpos hn (radialTurn_mul_sin_nonpos t)
      have hsq : (1 - smoothTransition r) * sin (2 * π * t) ^ 2 =
          smoothTransition r * (radialTurn t * sin (2 * π * t)) := by
        linear_combination -sin (2 * π * t) * h0
      by_contra hne
      have := mul_pos (sub_pos.2 hl) (sq_pos_of_ne_zero hne)
      linarith
    rcases (sin_eq_zero_iff_cos_eq).1 hs with hc | hc
    · rw [hc, upTurn_eq_one (by rw [hc]; norm_num)] at h1
      linarith
    · have hu : upTurn t = -1 := by
        rw [upTurn, flank_eq_one (by rw [hc]; norm_num), turn, hs]
        rw [show smoothTransition (1 / 2 - 2 * 0) = 1 / 2 by
          rw [smoothTransition, mul_zero, sub_zero]
          norm_num
          have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
          field_simp
          ring]
        rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
        norm_num
      rw [hc, hu] at h1
      linarith
  · rw [hl] at h0 h1
    have := radialTurn_sq_add_upTurn_sq t
    simp at h0 h1
    rw [h0, h1] at this
    norm_num at this

lemma isFraming_circle {r : ℝ} (hr : 0 < r) (z : ℝ) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hap : Function.Periodic a 1)
    (hbp : Function.Periodic b 1) (hne : ∀ t, a t = 0 → b t = 0 → False) :
    IsFraming (circle r z) fun t => circle (a t) (b t) t where
  smooth := contDiff_circle_comp ha hb contDiff_id
  periodic := circle_periodic_comp hap hbp
  ne_smul_deriv t c h := by
    have hc := congrArg (angular t) h
    rw [angular_circle] at hc
    have e := angular_deriv (r := fun _ => r) (z := fun _ => z) contDiff_const contDiff_const
      contDiff_id t
    simp only [id_eq, deriv_id, one_mul] at e
    have : c * (r * (2 * π)) = 0 := by
      rw [← e, hc]
      simp [angular]
      ring
    obtain rfl : c = 0 := (mul_eq_zero.1 this).resolve_right (by positivity)
    have h0 : a t * cos (2 * π * t) = 0 := by
      simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 : a t * sin (2 * π * t) = 0 := by
      simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    refine hne t ?_ (by simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linear_combination a t * cos (2 * π * t) * h0 + a t * sin (2 * π * t) * h1 -
      a t ^ 2 * sin_sq_add_cos_sq (2 * π * t)

/-- The twisted outer circle has framing number `-1`. -/
theorem framingNumber_twistedBefore : twistedBefore.framingNumber (1 : Fin 2) = -1 := by
  refine twistedBefore.framingNumber_eq_of_hasPushOffLinking (1 : Fin 2) ?_
  have h0 : HasPushOffLinking (circle (familyRadius 0) (familyHeight 0)) (turnedField 0) (-1) := by
    have e1 : circle (familyRadius 0) (familyHeight 0) = HopfPair.horizontalCircle := by
      funext t
      ext j
      fin_cases j <;> simp [circle, familyRadius, familyHeight, HopfPair.horizontalCircle]
    have e2 : turnedField 0 = CircleFraming.twistField := by
      funext t
      ext j
      (fin_cases j <;> simp [turnedField, circle, CircleFraming.twistField]); ring
    rw [e1, e2]
    exact CircleFraming.hasPushOffLinking_twistField
  have h1 := HasPushOffLinking.of_family
    (Γ := fun r => circle (familyRadius r) (familyHeight r)) (W := turnedField)
    (contDiff_circle_comp (by unfold familyRadius; fun_prop) (by unfold familyHeight; fun_prop)
      contDiff_snd)
    (contDiff_circle_comp (by fun_prop) (by fun_prop) contDiff_snd)
    (fun r => circle_periodic _ _)
    (fun r s t h => (circle_eq_imp (zero_lt_one.trans_le (one_le_familyRadius r))
      (zero_lt_one.trans_le (one_le_familyRadius r)) h).2.2)
    (fun r t => deriv_circle_ne_zero (zero_lt_one.trans_le (one_le_familyRadius r)).ne' _ t)
    (fun r => isFraming_circle (zero_lt_one.trans_le (one_le_familyRadius r)) _
      (by fun_prop) (by fun_prop)
      (fun t => by rw [show 2 * π * (t + 1) + π / 2 * smoothTransition r =
        2 * π * t + π / 2 * smoothTransition r + 2 * π by ring, cos_add_two_pi])
      (fun t => by rw [show 2 * π * (t + 1) + π / 2 * smoothTransition r =
        2 * π * t + π / 2 * smoothTransition r + 2 * π by ring, sin_add_two_pi])
      fun t a b => by
        have := sin_sq_add_cos_sq (2 * π * t + π / 2 * smoothTransition r)
        rw [a, b] at this
        norm_num at this) h0
  have e : turnedField 1 = blendedField 0 := by
    funext t
    simp [turnedField, blendedField, cos_add_pi_div_two, sin_add_pi_div_two]
  have e' : circle (familyRadius 1) (familyHeight 1) = circle (exp 1) (-3) := by
    simp [familyRadius, familyHeight]
  rw [e, e'] at h1
  have h2 := HasPushOffLinking.of_family
    (Γ := fun _ => circle (exp 1) (-3)) (W := blendedField)
    (contDiff_circle_comp contDiff_const contDiff_const contDiff_snd)
    (contDiff_circle_comp
      (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul (by fun_prop)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_radialTurn.comp contDiff_snd)))
      (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul (by fun_prop)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_upTurn.comp contDiff_snd)))
      contDiff_snd)
    (fun _ => circle_periodic _ _)
    (fun _ s t h => (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2)
    (fun _ t => deriv_circle_ne_zero (exp_ne_zero _) _ t)
    (fun r => isFraming_circle (exp_pos _) _
      ((contDiff_const.mul (by fun_prop)).add (contDiff_const.mul contDiff_radialTurn))
      ((contDiff_const.mul (by fun_prop)).add (contDiff_const.mul contDiff_upTurn))
      (fun t => by simp [radialTurn_periodic t, mul_add])
      (fun t => by simp [upTurn_periodic t, mul_add])
      (blended_ne_zero r)) h1
  have e2 : blendedField 1 = twistVec := by
    funext t
    simp [blendedField, twistVec]
  rwa [e2] at h2

/-- Reversing the slid component leaves the band as it is. -/
lemma isBandedAlong_reverseComponents {L L' : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {i j : Fin L.numComponents} {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : L.IsBandedAlong L' e i j ε φ)
    (r : Fin L'.numComponents → Bool) (hr : ∀ k, k ≠ i → r (e k) = false) :
    L.IsBandedAlong (L'.reverseComponents r) e i j ε φ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇⟩ := h
  set f : ℝ → ℝ := fun t => if r (e i) then -t else t
  have hc : (L'.reverseComponents r).curve (e i) = L'.curve (e i) ∘ f := funext fun t => by
    cases hb : r (e i) <;>
      simp [SpatialFramedLink.reverseComponents, Link.reverseComponents, f, hb]
  have hf : (L'.reverseComponents r).framing (e i) = L'.framing (e i) ∘ f := funext fun t => by
    cases hb : r (e i) <;> simp [SpatialFramedLink.reverseComponents, f, hb]
  have hrange : Set.range ((L'.reverseComponents r).curve (e i)) = Set.range (L'.curve (e i)) := by
    refine hc ▸ Function.Surjective.range_comp (fun t => ?_) _
    cases hb : r (e i)
    · exact ⟨t, by simp [f, hb]⟩
    · exact ⟨-t, by simp [f, hb]⟩
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun k hk => ?_, h₇, h₈, h₉, h₁₀, hrange ▸ h₁₁, hrange ▸ h₁₂, h₁₃,
    h₁₄, fun t q hq hqt => ?_, fun t s hn ht => ?_, fun t s hn ht => ?_⟩
  · obtain ⟨a, b⟩ := h₆ k hk
    refine ⟨Eq.trans (funext fun t => ?_) a, Eq.trans (funext fun t => ?_) b⟩
    · show (if r (e k) then L'.curve (e k) (-t) else L'.curve (e k) t) = _
      rw [if_neg (by simp [hr k hk])]
    · show (if r (e k) then L'.framing (e k) (-t) else L'.framing (e k) t) = _
      rw [if_neg (by simp [hr k hk])]
  · obtain ⟨c, hc', hd⟩ := h₁₅ (f t) q hq (hqt.trans (congrFun hc t))
    exact ⟨c, hc', (congrFun hf t).trans hd⟩
  · obtain ⟨c, hc', hd⟩ := h₁₆ (f t) s (fun hm => hn ((congrFun hc t).symm ▸ hm))
      ((congrFun hc t).symm.trans ht)
    exact ⟨c, hc', (congrFun hf t).trans hd⟩
  · obtain ⟨c, hc', hd⟩ := h₁₇ (f t) s (fun hm => hn ((congrFun hc t).symm ▸ hm))
      ((congrFun hc t).symm.trans ht)
    exact ⟨c, hc', (congrFun hf t).trans hd⟩

/-- The twisted crescent with its direction reversed and the twisted outer circle. -/
def twistedReversed : SpatialFramedLink := twistedAfter.reverseComponents ![true, false]

/-- Reversed, the twisted crescent is still banded from the inner circle. -/
theorem twistedBefore_isBandedAlong_reversed : twistedBefore.IsBandedAlong twistedReversed
    (Equiv.refl (Fin 2)) (0 : Fin 2) (1 : Fin 2) 3 chart :=
  isBandedAlong_reverseComponents twistedBefore_isBandedAlong ![true, false] fun k hk => by
    obtain rfl : k = (1 : Fin 2) := (by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) k hk
    rfl

/-- With directions, the inner circle slides over the twisted one to give the reversed crescent. -/
theorem twistedBefore_isOrientedBandSlide : twistedBefore.IsOrientedBandSlide twistedReversed
    (Equiv.refl (Fin 2)) (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨3, chart, twistedBefore_isBandedAlong_reversed, fun t s _ h => ?_⟩
  have hcurve : twistedReversed.curve (0 : Fin 2) = fun t => twistedCrescent (-t) := rfl
  show ∃ c : ℝ, 0 < c ∧
    deriv (twistedReversed.curve (0 : Fin 2)) t = c • deriv (circle (exp (-1)) 0) s
  rw [hcurve]
  have h' : twistedCrescent (-t) = circle (exp (-1)) 0 s := h
  have hne : outerPart (-t) ≠ 1 := fun c => by
    obtain ⟨e, -⟩ := circle_eq_imp (slidRadius_pos _) (exp_pos _) h'
    have := pushOff_radius_gt (show (3 : ℝ) ∈ Icc (0 : ℝ) 3 by norm_num) (crescentTurn (-t))
    rw [slidRadius, crescentRadius_eq, c] at e
    norm_num at e
    linarith [exp_neg_one_lt]
  have he : twistedCrescent (-t) = crescent (-t) := by
    rcases twistedCrescent_cases (-t) with c | c | c
    · exact (twistedCrescent_eq (.inl c)).1
    · exact (twistedCrescent_eq (.inr c)).1
    · exact absurd c hne
  rw [he] at h'
  have hw : outerPart (-t) = 0 := by
    obtain ⟨e, -⟩ := circle_eq_imp (exp_pos _) (exp_pos _)
      ((crescent_eq_circle (-t)).symm.trans h')
    have := exp_injective e
    unfold step at this
    unfold outerPart
    linarith
  have hcos : cos (2 * π * -t) < 1 / 4 := by
    by_contra hc
    exact (smoothTransition.pos_of_pos
      (show 0 < 2 * cos (2 * π * -t) + 1 / 2 by linarith)).ne' hw
  have hev : twistedCrescent =ᶠ[𝓝 (-t)] crescent := by
    have hcont : ContinuousAt (fun x => cos (2 * π * x)) (-t) := by fun_prop
    filter_upwards [hcont.eventually_lt continuousAt_const hcos] with x hx
    rcases le_or_gt (cos (2 * π * x)) (-(1 / 4)) with hx' | hx'
    · exact (twistedCrescent_eq (.inr (smoothTransition.zero_of_nonpos (by linarith)))).1
    · exact (twistedCrescent_eq (.inl (upTurn_crescentTurn (abs_lt.2 ⟨hx', hx⟩)))).1
  obtain ⟨c, hc, hd⟩ := deriv_reversed_crescent h'
  refine ⟨c, hc, ?_⟩
  rw [← hd, neg_neg, deriv_comp_neg, deriv_comp_neg, hev.deriv_eq]

end Canon.SurgeryExamples

end
