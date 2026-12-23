import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame

/-!
# Twisted coordinates about the round circle

Linear coordinates about the horizontal unit circle, with radii `a` and `b` outwards and downwards,
turned `m` times on the way round. For `m = ±1` the field along which they leave the axis gives
the circle the framing number `m`.

## Main definitions

* `Canon.circleLab`: the untwisted coordinates.
* `Canon.circleTubeCoords`: the coordinates turned `m` times.
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point over the angle `t`, moved outwards by `a • w.re` and downwards by `b • w.im`. -/
def circleLab (a b t : ℝ) (w : ℂ) : E :=
  !₂[(1 + a * w.re) * cos (2 * π * t), (1 + a * w.re) * sin (2 * π * t), -(b * w.im)]

/-- The rotation of the plane by `m` turns in a unit of time. -/
def planeSpin (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((2 * π * (m * t) : ℝ) * Complex.I)

/-- The untwisted coordinates, with the plane turned `m` times. -/
def circleTubeCoords (a b : ℝ) (m : ℤ) (t : ℝ) (w : ℂ) : E := circleLab a b t (planeSpin m t * w)

variable {a b : ℝ} {m : ℤ}

@[simp] lemma planeSpin_re (t : ℝ) : (planeSpin m t).re = cos (2 * π * (m * t)) :=
  Complex.exp_ofReal_mul_I_re _

@[simp] lemma planeSpin_im (t : ℝ) : (planeSpin m t).im = sin (2 * π * (m * t)) :=
  Complex.exp_ofReal_mul_I_im _

lemma norm_planeSpin (t : ℝ) : ‖planeSpin m t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma planeSpin_ne_zero (t : ℝ) : planeSpin m t ≠ 0 := Complex.exp_ne_zero _

lemma contDiff_planeSpin : ContDiff ℝ ∞ (planeSpin m) :=
  ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp

lemma planeSpin_add_int (t : ℝ) (k : ℤ) : planeSpin m (t + k) = planeSpin m t := by
  refine Complex.ext ?_ ?_ <;>
    simp only [planeSpin_re, planeSpin_im,
      show 2 * π * ((m : ℝ) * (t + k)) = 2 * π * (m * t) + (m * k : ℤ) * (2 * π) by
        push_cast; ring, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma circleLab_add_int (t : ℝ) (k : ℤ) (w : ℂ) : circleLab a b (t + k) w = circleLab a b t w := by
  simp only [circleLab, show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma circleTubeCoords_add_int (t : ℝ) (k : ℤ) (w : ℂ) :
    circleTubeCoords a b m (t + k) w = circleTubeCoords a b m t w := by
  rw [circleTubeCoords, circleTubeCoords, planeSpin_add_int, circleLab_add_int]

lemma contDiff_circleLab : ContDiff ℝ ∞ (uncurry (circleLab a b)) :=
  contDiff_euclidean.2 fun j => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    fin_cases j <;> simp [circleLab, uncurry] <;> fun_prop

/-- The differential of the untwisted coordinates. -/
lemma fderiv_circleLab (t : ℝ) (w : ℂ) (v : ℝ × ℂ) :
    fderiv ℝ (uncurry (circleLab a b)) (t, w) v =
      !₂[a * v.2.re * cos (2 * π * t) - (1 + a * w.re) * (2 * π * v.1 * sin (2 * π * t)),
        a * v.2.re * sin (2 * π * t) + (1 + a * w.re) * (2 * π * v.1 * cos (2 * π * t)),
        -(b * v.2.im)] := by
  have hl : HasDerivAt (fun s : ℝ => (t + s * v.1, w + s • v.2)) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add w)
  have h := ((contDiff_circleLab.differentiable (by simp) (t, w)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp) :
      HasDerivAt (uncurry (circleLab a b) ∘ fun s : ℝ => (t + s * v.1, w + s • v.2))
        (fderiv ℝ (uncurry (circleLab a b)) (t, w) v) 0)
  have hθ : HasDerivAt (fun s : ℝ => 2 * π * (t + s * v.1)) (2 * π * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t).const_mul (2 * π)
  have hr : HasDerivAt (fun s : ℝ => 1 + a * (w.re + s * v.2.re)) (a * v.2.re) 0 := by
    simpa using ((((hasDerivAt_id
        (0 : ℝ)).mul_const v.2.re).const_add w.re).const_mul a).const_add 1
  have hi : HasDerivAt (fun s : ℝ => -(b * (w.im + s * v.2.im))) (-(b * v.2.im)) 0 := by
    simpa [Pi.neg_def] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add w.im).const_mul b).neg
  ext j
  refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 h).unique ?_
  fin_cases j
  · refine ((hr.mul hθ.cos).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
    · simp [circleLab, uncurry]
  · refine ((hr.mul hθ.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
    · simp [circleLab, uncurry]
  · refine (hi.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp
    · simp [circleLab, uncurry]

/-- The untwisted coordinates are immersed off the vertical axis. -/
lemma injective_fderiv_circleLab (ha : a ≠ 0) (hb : b ≠ 0) {t : ℝ} {w : ℂ}
    (hw : 1 + a * w.re ≠ 0) : Injective (fderiv ℝ (uncurry (circleLab a b)) (t, w)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_circleLab] at hv
  have e0 := congrArg (fun p : E => p 0) hv
  have e1 := congrArg (fun p : E => p 1) hv
  have e2 := congrArg (fun p : E => p 2) hv
  simp at e0 e1 e2
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have h1 : a * v.2.re = 0 := by
    linear_combination cos (2 * π * t) * e0 + sin (2 * π * t) * e1 - a * v.2.re * hcs
  have h2 : (1 + a * w.re) * (2 * π) * v.1 = 0 := by
    linear_combination -sin (2 * π * t) * e0 + cos (2 * π * t) * e1
      - (1 + a * w.re) * (2 * π) * v.1 * hcs
  refine Prod.ext ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero hw (by positivity)))
    (Complex.ext ((mul_eq_zero.1 h1).resolve_left ha) ?_)
  rcases e2 with e2 | e2
  exacts [absurd e2 hb, e2]

lemma contDiff_circleTubeCoords : ContDiff ℝ ∞ (uncurry (circleTubeCoords a b m)) :=
  contDiff_circleLab.comp
    (contDiff_fst.prodMk ((contDiff_planeSpin.comp contDiff_fst).mul contDiff_snd))

/-- The differential of the turned coordinates on a plane. -/
lemma fderiv_circleTubeCoords_plane (t : ℝ) (w v : ℂ) :
    fderiv ℝ (uncurry (circleTubeCoords a b m)) (t, w) (0, v) =
      fderiv ℝ (uncurry (circleLab a b)) (t, planeSpin m t * w) (0, planeSpin m t * v) := by
  have hl : HasDerivAt (fun s : ℝ => (t, w + s • v)) ((0 : ℝ), v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w)
  have hr : HasDerivAt (fun s : ℝ => (t, planeSpin m t * (w + s • v)))
      ((0 : ℝ), planeSpin m t * v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) t).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w).const_mul (planeSpin m t))
  have h1 := (contDiff_circleTubeCoords (a := a) (b := b) (m := m) |>.differentiable (by simp)
    (t, w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := (contDiff_circleLab (a := a) (b := b) |>.differentiable (by simp)
    (t, planeSpin m t * w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)
  exact h1.unique h2

lemma circleTubeCoords_axis (t : ℝ) : circleTubeCoords a b m t 0 = HopfPair.horizontalCircle t := by
  simp [circleTubeCoords, circleLab, HopfPair.horizontalCircle]

lemma frameField_circleTubeCoords (t : ℝ) :
    frameField (circleTubeCoords a b m) t =
      !₂[a * cos (2 * π * (m * t)) * cos (2 * π * t), a * cos (2 * π * (m * t)) * sin (2 * π * t),
        -(b * sin (2 * π * (m * t)))] := by
  rw [frameField, fderiv_circleTubeCoords_plane, fderiv_circleLab]
  simp

/-- The untwisted coordinates are injective up to periods off the vertical axis. -/
lemma circleLab_injective (ha : a ≠ 0) (hb : b ≠ 0) {t t' : ℝ} {w w' : ℂ}
    (hw : 0 < 1 + a * w.re) (hw' : 0 < 1 + a * w'.re)
    (h : circleLab a b t w = circleLab a b t' w') : w' = w ∧ ∃ k : ℤ, t' = t + k := by
  have e0 := congrArg (fun p : E => p 0) h
  have e1 := congrArg (fun p : E => p 1) h
  have e2 := congrArg (fun p : E => p 2) h
  simp [circleLab] at e0 e1 e2
  have hs : (1 + a * w.re) ^ 2 = (1 + a * w'.re) ^ 2 := by
    linear_combination
      ((1 + a * w.re) * cos (2 * π * t) + (1 + a * w'.re) * cos (2 * π * t')) * e0 +
      ((1 + a * w.re) * sin (2 * π * t) + (1 + a * w'.re) * sin (2 * π * t')) * e1 -
      (1 + a * w.re) ^ 2 * sin_sq_add_cos_sq (2 * π * t) +
      (1 + a * w'.re) ^ 2 * sin_sq_add_cos_sq (2 * π * t')
  have hre := (pow_left_inj₀ hw.le hw'.le two_ne_zero).1 hs
  refine ⟨Complex.ext (mul_left_cancel₀ ha (by linarith)) (e2.resolve_right hb).symm, ?_⟩
  have hc : cos (2 * π * t') = cos (2 * π * t) :=
    mul_left_cancel₀ hw.ne' (by rw [← hre] at e0; exact e0.symm)
  have hsn : sin (2 * π * t') = sin (2 * π * t) :=
    mul_left_cancel₀ hw.ne' (by rw [← hre] at e1; exact e1.symm)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := 2 * π * t') (ψ := 2 * π * t) hc hsn)
  exact ⟨k, mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by linarith)⟩

/-- The turned coordinates are embedded on the tube of radius `R` if `a * R ≤ 1`. -/
lemma isEmbeddedNear_circleTubeCoords (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : a * R ≤ 1) :
    IsEmbeddedNear (circleTubeCoords a b m) {p | ‖p.2‖ < R} := by
  have hpos : ∀ p : ℝ × ℂ, ‖p.2‖ < R → 0 < 1 + a * (planeSpin m p.1 * p.2).re := fun p hp => by
    have h1 := abs_le.1 (Complex.abs_re_le_norm (planeSpin m p.1 * p.2))
    rw [norm_mul, norm_planeSpin, one_mul] at h1
    nlinarith
  refine ⟨fun p hp p' hp' h => ?_, fun p hp => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · obtain ⟨hw, k, hk⟩ := circleLab_injective ha.ne' hb.ne' (hpos p hp) (hpos p' hp') h
    rw [hk, planeSpin_add_int] at hw
    exact ⟨k, Prod.ext hk (by simpa using mul_left_cancel₀ (planeSpin_ne_zero _) hw)⟩
  · have hd : HasFDerivAt (fun q : ℝ × ℂ => planeSpin m q.1 * q.2)
        (fderiv ℝ (fun q : ℝ × ℂ => planeSpin m q.1 * q.2) p) p :=
      (((contDiff_planeSpin.comp contDiff_fst).mul contDiff_snd).differentiable
          (by simp) p).hasFDerivAt
    have hc := ((contDiff_circleLab (a := a) (b := b)).differentiable
        (by simp) _).hasFDerivAt.comp p
      (hasFDerivAt_fst.prodMk hd)
    have e : fderiv ℝ (uncurry (circleTubeCoords a b m)) p v =
        fderiv ℝ (uncurry (circleLab a b)) (p.1, planeSpin m p.1 * p.2)
          (v.1, fderiv ℝ (fun q : ℝ × ℂ => planeSpin m q.1 * q.2) p v) :=
      DFunLike.congr_fun hc.fderiv v
    rw [e] at hv
    have h0 := injective_fderiv_circleLab ha.ne' hb.ne' (hpos p hp).ne'
      (hv.trans (map_zero _).symm)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = 0 := h0.1
    have : fderiv ℝ (uncurry (circleTubeCoords a b m)) (p.1, p.2) (0, v₂) = 0 := by rw [e]; exact hv
    rw [fderiv_circleTubeCoords_plane] at this
    have h2 := injective_fderiv_circleLab ha.ne' hb.ne' (hpos p hp).ne'
      (this.trans (map_zero _).symm)
    simpa [planeSpin_ne_zero] using h2

/-- The turned coordinates are a frame map. -/
theorem isFrameMap_circleTubeCoords (ha : 0 < a) (hb : 0 < b)
    : IsFrameMap (circleTubeCoords a b m) := by
  refine ⟨contDiff_circleTubeCoords, fun t w => by simpa using circleTubeCoords_add_int t 1 w,
    fun t t' h => ?_, fun t => ?_⟩
  · obtain ⟨-, k, hk⟩ := circleLab_injective (w := 0) (w' := 0) ha.ne' hb.ne' (by simp) (by simp)
      (by simpa [circleTubeCoords] using h)
    exact ⟨k, hk⟩
  · have h1 : fderiv ℝ (uncurry (circleTubeCoords a b m)) (t, 0) (1, 0) =
        deriv HopfPair.horizontalCircle t := by
      have h := ((contDiff_circleTubeCoords (a := a) (b := b) (m := m)).differentiable (by simp)
        (t, 0)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t
            (0 : ℂ)))
      rw [← h.deriv]
      exact congrArg (deriv · t) (funext fun s => circleTubeCoords_axis s)
    rw [h1, HopfPair.deriv_horizontalCircle, fderiv_circleTubeCoords_plane,
        fderiv_circleTubeCoords_plane,
      fderiv_circleLab, fderiv_circleLab]
    simp [triple_def]
    have hab : 0 < 2 * π * (a * b) := by positivity
    have hS := sin_sq_add_cos_sq (2 * π * t)
    have hC := sin_sq_add_cos_sq (2 * π * (m * t))
    nlinarith [congrArg₂ (fun x y : ℝ => 2 * π * (a * b) * x * y) hS hC]

lemma scaled_circleTubeCoords (r : ℝ) (t : ℝ) (w : ℂ) :
    circleTubeCoords a b m t (r • w) = circleTubeCoords (r * a) (r * b) m t w := by
  ext j
  fin_cases j <;> simp [circleTubeCoords, circleLab, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff] <;> ring

set_option linter.unnecessarySeqFocus false in
lemma frameField_circleTubeCoords_one :
    frameField (circleTubeCoords 1 1 1) = CircleFraming.untwistedField := funext fun t => by
  rw [frameField_circleTubeCoords]
  ext j
  fin_cases j <;>
    simp [CircleFraming.untwistedField, CircleFraming.twistField, Link.zReflection] <;> ring

set_option linter.unnecessarySeqFocus false in
lemma frameField_circleTubeCoords_neg_one :
    frameField (circleTubeCoords 1 1 (-1)) = CircleFraming.twistField := funext fun t => by
  rw [frameField_circleTubeCoords]
  ext j
  fin_cases j <;> simp [CircleFraming.twistField] <;> ring

end Canon
