import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Model

/-!
# The model pretzel knot turned round the inner circle

The radius `sin πt` of the model knot gets an imaginary part `-(τ / 2) cos πt`. For `τ = 1` the
knot misses the inner circle and turns strictly round it. A rotation of the sphere then makes
that circle the vertical axis of space.

## Main definitions

* `Canon.PretzelTwoThree.deformedVector`
* `Canon.PretzelTwoThree.turningCurve`

## Main results

* `Canon.PretzelTwoThree.exists_knot_turningCurve`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A closed curve in the three-sphere off the pole of projection, regular and traversed once in
a unit of time. -/
structure IsSphereCurve (c : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  smooth : ContDiff ℝ ∞ c
  periodic : Periodic c 1
  sq_sum : ∀ t, c t 0 ^ 2 + c t 1 ^ 2 + c t 2 ^ 2 + c t 3 ^ 2 = 1
  three_ne : ∀ t, c t 3 ≠ 1
  regular : ∀ t, ¬ ∀ i, HasDerivAt (fun s => c s i) 0 t
  eq_imp : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k

/-- The stereographic projection from the last axis, on the whole of four-space. -/
def project (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 / (1 - q 3), q 1 / (1 - q 3), q 2 / (1 - q 3)]

namespace IsSphereCurve

variable {c : ℝ → EuclideanSpace ℝ (Fin 4)}

lemma toSphereThree_project (hc : IsSphereCurve c) (t : ℝ) :
    (toSphereThree (project (c t))).1 = c t := by
  have h : SphereThree.mk' (c t) (hc.sq_sum t) ≠ SphereThree.northPole := by
    rw [Ne, SphereThree.eq_northPole_iff]
    exact hc.three_ne t
  exact congrArg Subtype.val (toSphereThree_ofSphereThree h)

lemma contDiff_project (hc : IsSphereCurve c) : ContDiff ℝ ∞ fun t => project (c t) := by
  have hv := contDiff_euclidean.1 hc.smooth
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [project] <;>
    exact (hv _).div (contDiff_const.sub (hv 3)) fun t => sub_ne_zero.2 (Ne.symm (hc.three_ne t))

/-- The knot in space of a curve in the sphere. -/
theorem exists_knot (hc : IsSphereCurve c) :
    ∃ K : Knot, ∀ i, K.1.curve i = fun t => project (c t) := by
  refine ⟨⟨{ numComponents := 1
             curve := fun _ t => project (c t)
             smooth := fun _ => hc.contDiff_project
             periodic := fun _ t => by show project _ = project _; rw [hc.periodic t]
             deriv_ne_zero := fun _ t h => hc.regular t fun i => ?_
             eq_imp := fun i j s t h => ⟨Subsingleton.elim _ _, hc.eq_imp s t ?_⟩ }, rfl⟩,
    fun _ => rfl⟩
  · have hd : HasDerivAt (fun s => project (c s)) 0 t :=
      h ▸ (hc.contDiff_project.differentiable (by simp) t).hasDerivAt
    have hφ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).1 i := by
      have hne : ∀ p : EuclideanSpace ℝ (Fin 3), sqLength p + 1 ≠ 0 :=
        fun p => (sqLength_add_one_pos p).ne'
      have hsq : ContDiff ℝ ∞ sqLength := by unfold sqLength; fun_prop
      fin_cases i <;> simp [toSphereThree, SphereThree.mk'] <;>
        exact ContDiff.div (by fun_prop) (hsq.add contDiff_const) hne
    have hcomp := (hφ.differentiable (by simp) (project (c t))).hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp only [comp_apply, hc.toSphereThree_project])
  · rw [← hc.toSphereThree_project s, ← hc.toSphereThree_project t]
    exact congrArg (fun p => (toSphereThree p).1) h

/-- Sphere curves joined by a smooth family of sphere curves give isotopic knots. -/
theorem isIsotopic_of_family {C : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, IsSphereCurve (C u))
    (hs : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => C x.1 x.2 i)
    (hpole : ∀ u t, C u t 3 ≠ 1) {K K' : Knot}
    (hK : ∀ i, K.1.curve i = fun t => project (C 0 t))
    (hK' : ∀ i, K'.1.curve i = fun t => project (C 1 t)) : K.1.IsIsotopic K'.1 := by
  refine Link.isIsotopic_of_family (n := 1) (H := fun _ u t => project (C u t)) (a := 0) (b := 1)
    (fun _ => ?_) (fun u hu => ?_) (finCongr K.2.symm) (fun i => hK _) (finCongr K'.2.symm)
    fun i => hK' _
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [project, uncurry] <;>
      exact (hs _).div (contDiff_const.sub (hs 3)) fun x => sub_ne_zero.2 (Ne.symm (hpole _ _))
  · obtain ⟨L, hL⟩ := (hC u (by rwa [uIcc_of_le zero_le_one] at hu)).exists_knot
    exact ⟨L.1, finCongr L.2.symm, fun _ => hL _⟩

end IsSphereCurve

/-- The angle along the inner circle, continued to all times. -/
def longExt (n : ℤ) (t : ℝ) : ℝ := longAngle n (Int.fract t) + (1 + n) * ⌊t⌋

/-- The angle around the inner circle, continued to all times. -/
def shortExt (t : ℝ) : ℝ := shortAngle (Int.fract t) + 5 / 2 * ⌊t⌋

lemma longExt_add_one (n : ℤ) (t : ℝ) : longExt n (t + 1) = longExt n t + (1 + n) := by
  simp only [longExt, Int.fract_add_one, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

lemma shortExt_add_one (t : ℝ) : shortExt (t + 1) = shortExt t + 5 / 2 := by
  simp only [shortExt, Int.fract_add_one, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

lemma shortAngle_of_le {t : ℝ} (h : t ≤ 26 / 100) : shortAngle t = 1 / 4 := by
  simp only [shortAngle, capShare]
  rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith),
    step_of_le (by norm_num) (by linarith)]
  ring

lemma shortAngle_of_ge {t : ℝ} (h : 55 / 100 ≤ t) : shortAngle t = 11 / 4 := by
  simp only [shortAngle, capShare]
  rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
    step_of_ge (by norm_num) (by linarith)]
  ring

lemma longAngle_add_one (n : ℤ) {t : ℝ} (h : |t| ≤ 1 / 40) :
    longAngle n (t + 1) = longAngle n t + (1 + n) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hr := abs_knotRadius_le_of_abs_le h
  simp only [longAngle, knotRadius_add_one, chordShift_neg, chordShift_of_abs_le hr]
  rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
    step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith)]
  ring

/-- Near a time the continued angles are those of one period, translated. -/
lemma eventually_ext_eq (n : ℤ) (t : ℝ) : ∀ᶠ s in 𝓝 t,
    longExt n s = longAngle n (s - ⌊t⌋) + (1 + n) * ⌊t⌋ ∧
      shortExt s = shortAngle (s - ⌊t⌋) + 5 / 2 * ⌊t⌋ := by
  rcases (Int.fract_nonneg t).eq_or_lt with h | h
  · have ht : t = ⌊t⌋ := by have := Int.fract_add_floor t; linarith
    filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 40 by norm_num)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rcases le_or_gt (⌊t⌋ : ℝ) s with hle | hlt
    · simp only [longExt, shortExt, Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith⟩, and_self]
    · simp only [longExt, shortExt, Int.fract, Int.floor_eq_iff.2
        (show ((⌊t⌋ - 1 : ℤ) : ℝ) ≤ s ∧ _ from ⟨by push_cast; linarith, by push_cast; linarith⟩)]
      rw [show s - ((⌊t⌋ - 1 : ℤ) : ℝ) = s - ⌊t⌋ + 1 by push_cast; ring,
        longAngle_add_one n (abs_le.2 ⟨by linarith, by linarith⟩),
        shortAngle_of_le (t := s - ⌊t⌋) (by linarith),
        shortAngle_of_ge (t := s - ⌊t⌋ + 1) (by linarith)]
      push_cast
      constructor <;> ring
  · have hI : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
      ⟨by have := Int.fract_add_floor t; linarith, Int.lt_floor_add_one _⟩
    filter_upwards [isOpen_Ioo.mem_nhds hI] with s hs
    simp only [longExt, shortExt, Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩, and_self]

lemma contDiff_longExt (n : ℤ) : ContDiff ℝ ∞ (longExt n) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (((contDiff_longAngle n).comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt.congr_of_eventuallyEq
      ((eventually_ext_eq n t).mono fun _ h => h.1)

lemma contDiff_shortExt : ContDiff ℝ ∞ shortExt :=
  contDiff_iff_contDiffAt.2 fun t =>
    ((contDiff_shortAngle.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt.congr_of_eventuallyEq
      ((eventually_ext_eq 0 t).mono fun _ h => h.2)

lemma monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun x y hxy =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

lemma monotone_shortAngle : Monotone shortAngle := fun x y hxy => by
  have h₁ := monotone_step (show (26 : ℝ) / 100 < 29 / 100 by norm_num) hxy
  have h₂ := monotone_step (show (34 : ℝ) / 100 < 37 / 100 by norm_num) hxy
  have h₃ := monotone_step (show (9 : ℝ) / 20 < 11 / 20 by norm_num) hxy
  simp only [shortAngle, capShare]
  linarith

lemma monotone_shortExt : Monotone shortExt := fun x y hxy => by
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hx' := Int.fract_lt_one x
  rcases (Int.floor_le_floor hxy).eq_or_lt with h | h
  · simp only [shortExt, h]
    have : Int.fract x ≤ Int.fract y := by simp only [Int.fract, h]; linarith
    linarith [monotone_shortAngle this]
  · have h' : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    have a := monotone_shortAngle hx'.le
    have b := monotone_shortAngle hy
    rw [shortAngle_of_ge (t := 1) (by norm_num)] at a
    rw [shortAngle_of_le (t := 0) (by norm_num)] at b
    simp only [shortExt]
    linarith

lemma deriv_shortExt_nonneg (t : ℝ) : 0 ≤ deriv shortExt t := monotone_shortExt.deriv_nonneg

lemma deriv_shortExt_half (k : ℤ) : deriv shortExt (k + 1 / 2) = 10 := by
  have hd := hasDerivAt_shortAngle_half
  rw [deriv_step_half] at hd
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun s => shortAngle (s - k) + 5 / 2 * k)
    ((HasDerivAt.comp_sub_const _ (k : ℝ) ((by simpa using hd) :
      HasDerivAt shortAngle (20 / 2) ((k : ℝ) + 1 / 2 - k))).add_const _) ?_).deriv.trans
    (by norm_num)
  have hk : ⌊(k : ℝ) + 1 / 2⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  filter_upwards [eventually_ext_eq 0 ((k : ℝ) + 1 / 2)] with s hs
  rw [hs.2, hk]

/-- The real part `ρ` of the coordinate across the inner circle at the time `t`. -/
def crossReal (τ t : ℝ) : ℝ := 19 / 20 * (cos (2 * π * shortExt t) * sin (π * t) +
  τ / 2 * sin (2 * π * shortExt t) * cos (π * t))

/-- The imaginary part of the coordinate across the inner circle at the time `t`. -/
def crossImag (τ t : ℝ) : ℝ := 19 / 20 * (sin (2 * π * shortExt t) * sin (π * t) -
  τ / 2 * cos (2 * π * shortExt t) * cos (π * t))

/-- The square of the distance from the inner circle. -/
def crossSq (τ t : ℝ) : ℝ := (19 / 20) ^ 2 * (sin (π * t) ^ 2 + τ ^ 2 / 4 * cos (π * t) ^ 2)

/-- The deformed model knot in four-space. -/
def deformedVector (n : ℤ) (τ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - crossSq τ t) * cos (2 * π * longExt n t),
    √(1 - crossSq τ t) * sin (2 * π * longExt n t), crossReal τ t, crossImag τ t]

lemma crossReal_sq_add_crossImag_sq (τ t : ℝ) :
    crossReal τ t ^ 2 + crossImag τ t ^ 2 = crossSq τ t := by
  have h := sin_sq_add_cos_sq (2 * π * shortExt t)
  simp only [crossReal, crossImag, crossSq]
  linear_combination (19 / 20) ^ 2 * (sin (π * t) ^ 2 + τ ^ 2 / 4 * cos (π * t) ^ 2) * h

lemma crossSq_le {τ : ℝ} (hτ : τ ^ 2 ≤ 4) (t : ℝ) : crossSq τ t ≤ (19 / 20) ^ 2 := by
  have h := sin_sq_add_cos_sq (π * t)
  unfold crossSq
  nlinarith [sq_nonneg (cos (π * t))]

lemma one_sub_crossSq_pos {τ : ℝ} (hτ : τ ^ 2 ≤ 4) (t : ℝ) : 0 < 1 - crossSq τ t := by
  linarith [crossSq_le hτ t]

lemma crossSq_pos {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) : 0 < crossSq τ t := by
  have h := sin_sq_add_cos_sq (π * t)
  have hτ2 : 0 < τ ^ 2 := by positivity
  unfold crossSq
  rcases eq_or_ne (sin (π * t)) 0 with e | e
  · rw [e] at h ⊢
    nlinarith
  · have : 0 < sin (π * t) ^ 2 := by positivity
    positivity

lemma sq_sum_deformedVector (n : ℤ) {τ : ℝ} (hτ : τ ^ 2 ≤ 4) (t : ℝ) :
    deformedVector n τ t 0 ^ 2 + deformedVector n τ t 1 ^ 2 + deformedVector n τ t 2 ^ 2 +
      deformedVector n τ t 3 ^ 2 = 1 := by
  have h := Real.sq_sqrt (one_sub_crossSq_pos hτ t).le
  have hu := sin_sq_add_cos_sq (2 * π * longExt n t)
  have hc := crossReal_sq_add_crossImag_sq τ t
  simp only [deformedVector, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination h + √(1 - crossSq τ t) ^ 2 * hu + hc

lemma periodic_crossSq (τ : ℝ) : Periodic (crossSq τ) 1 := fun t => by
  simp [crossSq, mul_add, sin_add_pi, cos_add_pi]

lemma periodic_deformedVector (n : ℤ) (τ : ℝ) : Periodic (deformedVector n τ) 1 := fun t => by
  have hu : 2 * π * longExt n (t + 1) = 2 * π * longExt n t + ((1 + n : ℤ) : ℝ) * (2 * π) := by
    rw [longExt_add_one]; push_cast; ring
  have hw : 2 * π * shortExt (t + 1) = 2 * π * shortExt t + π + (2 : ℤ) * (2 * π) := by
    rw [shortExt_add_one]; push_cast; ring
  simp only [deformedVector, periodic_crossSq τ t, crossReal, crossImag, hu, hw,
    cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, sin_add_pi, cos_add_pi, mul_add π t 1,
    mul_one, mul_neg, neg_mul, neg_neg]

lemma deformedVector_zero (n : ℤ) (t : ℝ) :
    deformedVector n 0 t = modelVector n (Int.fract t) := by
  rw [← (periodic_deformedVector n 0).sub_int_mul_eq ⌊t⌋, mul_one]
  show deformedVector n 0 (Int.fract t) = _
  have h0 : ⌊Int.fract t⌋ = 0 := Int.floor_fract t
  ext i
  fin_cases i <;> simp [deformedVector, modelVector, torusVector, crossSq, crossReal, crossImag,
    knotRadius, longExt, shortExt, h0] <;> ring_nf <;> simp

/-- The deformed knot has velocity zero nowhere, seen across the inner circle. -/
lemma regular_deformedVector (n : ℤ) {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ)
    (h₂ : HasDerivAt (fun s => deformedVector n τ s 2) 0 t)
    (h₃ : HasDerivAt (fun s => deformedVector n τ s 3) 0 t) : False := by
  have hw := ((contDiff_shortExt.differentiable (by simp)) t).hasDerivAt
  set d := deriv shortExt t with hd
  have hd0 : 0 ≤ d := deriv_shortExt_nonneg t
  have ha : HasDerivAt (fun s => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
  have hC := (hw.const_mul (2 * π)).cos
  have hS := (hw.const_mul (2 * π)).sin
  have hr : HasDerivAt (crossReal τ) _ t :=
    ((hC.mul ha.sin).add ((hS.const_mul (τ / 2)).mul ha.cos)).const_mul (19 / 20)
  have hi : HasDerivAt (crossImag τ) _ t :=
    ((hS.mul ha.sin).sub ((hC.const_mul (τ / 2)).mul ha.cos)).const_mul (19 / 20)
  have e₁ := hr.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [deformedVector]))
  have e₂ := hi.unique (h₃.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    simp [deformedVector]))
  have hu := sin_sq_add_cos_sq (2 * π * shortExt t)
  have hv := sin_sq_add_cos_sq (π * t)
  have eP : cos (π * t) * (π + d * (2 * π) * (τ / 2)) = 0 := by
    linear_combination (20 / 19) * cos (2 * π * shortExt t) * e₁ +
      (20 / 19) * sin (2 * π * shortExt t) * e₂ -
      cos (π * t) * (π + d * (2 * π) * (τ / 2)) * hu
  have hc : cos (π * t) = 0 := (mul_eq_zero.1 eP).resolve_right (by positivity)
  have eQ : sin (π * t) * (π * (τ / 2) + d * (2 * π)) = 0 := by
    linear_combination (20 / 19) * cos (2 * π * shortExt t) * e₂ -
      (20 / 19) * sin (2 * π * shortExt t) * e₁ -
      sin (π * t) * (π * (τ / 2) + d * (2 * π)) * hu
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hc
  have ht : t = k + 1 / 2 := mul_left_cancel₀ pi_ne_zero (by rw [hk]; ring)
  have hd10 : d = 10 := by rw [hd, ht]; exact deriv_shortExt_half k
  rcases mul_eq_zero.1 eQ with e | e
  · rw [e, hc] at hv; norm_num at hv
  · rw [hd10] at e; nlinarith [pi_pos]

/-- Different times in a period give different points of the deformed knot. -/
lemma deformedVector_ne {n : ℤ} {τ s : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ^ 2 ≤ 4) (h0 : 0 < s)
    (h : s < 1 / 2) : deformedVector n τ s ≠ deformedVector n τ (1 - s) := by
  intro he
  have hsq : crossSq τ (1 - s) = crossSq τ s := by
    simp [crossSq, mul_sub, sin_pi_sub, cos_pi_sub]
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) he
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) he
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  simp only [deformedVector, PiLp.toLp_apply, Matrix.cons_val, hsq, crossReal, crossImag,
    mul_sub, mul_one, sin_pi_sub, cos_pi_sub] at e0 e1 e2 e3
  have hsn : 0 < sin (π * s) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (mul_lt_of_lt_one_right pi_pos (by linarith))
  have hcn : 0 < cos (π * s) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hfs : ∀ x : ℝ, x ∈ Ico (0 : ℝ) 1 → shortExt x = shortAngle x ∧
      longExt n x = longAngle n x := fun x hx => by
    simp [shortExt, longExt, Int.floor_eq_zero_iff.2 hx, Int.fract_eq_self.2 hx]
  obtain ⟨ws, us⟩ := hfs s ⟨h0.le, by linarith⟩
  obtain ⟨wt, ut⟩ := hfs (1 - s) ⟨by linarith, by linarith⟩
  rw [ws, wt] at e2 e3
  rw [us, ut] at e0 e1
  set A := 2 * π * shortAngle s
  set B := 2 * π * shortAngle (1 - s)
  have hA := sin_sq_add_cos_sq A
  -- the turn from one side to the other
  have hI : sin (B - A) * sin (π * s) + cos (B - A) * (τ / 2 * cos (π * s)) +
      τ / 2 * cos (π * s) = 0 := by
    rw [sin_sub, cos_sub]
    linear_combination (20 / 19) * sin A * e2 - (20 / 19) * cos A * e3 -
      τ / 2 * cos (π * s) * hA
  have hR : cos (B - A) * sin (π * s) - sin (B - A) * (τ / 2 * cos (π * s)) = sin (π * s) := by
    rw [sin_sub, cos_sub]
    linear_combination -(20 / 19) * cos A * e2 - (20 / 19) * sin A * e3 + sin (π * s) * hA
  have hhalf : ∀ m : ℤ, ((m : ℝ)) + 1 / 2 ≠ 0 := fun m hm => by
    have h1 : ((2 * m + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h1
    omega
  have turn : ∀ m : ℤ, shortAngle (1 - s) - shortAngle s = m + 1 / 2 → False := fun m hm => by
    have hBA : B - A = π + m * (2 * π) := by
      show 2 * π * _ - 2 * π * _ = _
      linear_combination (2 * π) * hm
    rw [hBA, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_pi, sin_pi] at hR
    linarith
  have side : ∀ m : ℤ, longAngle n (1 - s) - longAngle n s = m + 1 / 2 → False := fun m hm => by
    have hr := Real.sqrt_pos.2 (one_sub_crossSq_pos hτ' s)
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hr.ne' e0)
      (mul_left_cancel₀ hr.ne' e1)
    exact hhalf (m + k) (by push_cast; linarith)
  have hR1 : knotRadius (1 - s) = knotRadius s := by
    rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]
  rcases le_or_gt s (9 / 20) with hs | hs
  · have c0 : capShare s = 0 := step_of_le (by norm_num) hs
    have w' : shortAngle (1 - s) = 11 / 4 := shortAngle_of_ge (by linarith)
    have huq : 26 / 100 < s → s ≤ 29 / 100 ∨ 34 / 100 < s ∧ s ≤ 37 / 100 →
        ∃ m : ℤ, longAngle n (1 - s) - longAngle n s = m + 1 / 2 := fun a b => by
      have hq : chordShift (knotRadius s) = 1 / 4 := chordShift_of_ge (by
        rw [knotRadius]
        nlinarith [Real.mul_le_sin (by positivity : 0 ≤ π * s)
          (by nlinarith [pi_pos] : π * s ≤ π / 2),
          show 2 / π * (π * s) = 2 * s by field_simp])
      have c1 : capShare (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
      simp only [longAngle, hR1, hq, c0, c1]
      rw [step_of_ge (t := 1 - s) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith),
        step_of_ge (t := 1 - s) (by norm_num : (30 : ℝ) / 100 < 33 / 100) (by linarith),
        step_of_ge (t := s) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith)]
      rcases b with b | b
      · exact ⟨n - 1, by rw [step_of_le (by norm_num) (by linarith)]; push_cast; ring⟩
      · exact ⟨-1, by rw [step_of_ge (by norm_num) (by linarith)]; push_cast; ring⟩
    rcases le_or_gt s (26 / 100) with a | a
    · exact turn 2 (by rw [w', shortAngle_of_le a]; norm_num)
    rcases le_or_gt s (29 / 100) with b | b
    · exact (huq a (.inl b)).elim side
    rcases le_or_gt s (34 / 100) with c | c
    · refine turn 1 ?_
      rw [w']
      simp only [shortAngle, c0]
      rw [step_of_ge (by norm_num) b.le, step_of_le (by norm_num) c]
      norm_num
    rcases le_or_gt s (37 / 100) with d | d
    · exact (huq a (.inr ⟨c, d⟩)).elim side
    · refine turn 0 ?_
      rw [w']
      simp only [shortAngle, c0]
      rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith)]
      norm_num
  · have hdiff : shortAngle (1 - s) - shortAngle s = (capShare (1 - s) - capShare s) / 2 := by
      simp only [shortAngle]
      rw [step_of_ge (t := s) (by norm_num : (26 : ℝ) / 100 < 29 / 100) (by linarith),
        step_of_ge (t := s) (by norm_num : (34 : ℝ) / 100 < 37 / 100) (by linarith),
        step_of_ge (t := 1 - s) (by norm_num : (26 : ℝ) / 100 < 29 / 100) (by linarith),
        step_of_ge (t := 1 - s) (by norm_num : (34 : ℝ) / 100 < 37 / 100) (by linarith)]
      ring
    have hlt : capShare s < capShare (1 - s) :=
      step_strictMonoOn (by norm_num) ⟨hs.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hpos : 0 < capShare s := step_pos (by norm_num) hs
    have h2 : capShare (1 - s) ≤ 1 := step_le_one _ _ _
    have hD : 0 < sin (B - A) := sin_pos_of_pos_of_lt_pi
      (by show 0 < 2 * π * _ - 2 * π * _
          linarith [mul_lt_mul_of_pos_left (show shortAngle s < shortAngle (1 - s) by linarith)
            two_pi_pos])
      (by show 2 * π * _ - 2 * π * _ < π
          linarith [mul_lt_mul_of_pos_left
            (show shortAngle (1 - s) - shortAngle s < 1 / 2 by linarith) two_pi_pos])
    have h₁ := mul_pos hD hsn
    have h₂ : 0 ≤ (cos (B - A) + 1) * (τ / 2 * cos (π * s)) :=
      mul_nonneg (by linarith [neg_one_le_cos (B - A)]) (mul_nonneg (by linarith) hcn.le)
    refine (add_pos_of_pos_of_nonneg h₁ h₂).ne' ?_
    linear_combination hI

/-- Two times with one point on the deformed knot differ by a whole number of periods. -/
lemma eq_imp_deformedVector {n : ℤ} {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ^ 2 < 4) (s t : ℝ)
    (h : deformedVector n τ s = deformedVector n τ t) : ∃ k : ℤ, t = s + k := by
  refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
  have hper : ∀ r, deformedVector n τ (Int.fract r) = deformedVector n τ r := fun r => by
    have := (periodic_deformedVector n τ).sub_int_mul_eq (x := r) ⌊r⌋
    rw [mul_one] at this
    exact this
  suffices Int.fract s = Int.fract t by
    simp only [Int.fract] at this; push_cast; linarith
  rw [← hper s, ← hper t] at h
  generalize hx : Int.fract s = x at h
  generalize hy : Int.fract t = y at h
  obtain ⟨hx0, hx1⟩ : 0 ≤ x ∧ x < 1 := hx ▸ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  obtain ⟨hy0, hy1⟩ : 0 ≤ y ∧ y < 1 := hy ▸ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hsq : crossSq τ x = crossSq τ y := by
    rw [← crossReal_sq_add_crossImag_sq, ← crossReal_sq_add_crossImag_sq]
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simp only [deformedVector, PiLp.toLp_apply, Matrix.cons_val] at e2 e3
    rw [e2, e3]
  have hp : 0 ≤ sin (π * x) ∧ 0 ≤ sin (π * y) :=
    ⟨sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le hx1.le),
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le hy1.le)⟩
  have hsin : sin (π * x) = sin (π * y) := by
    refine (sq_eq_sq₀ hp.1 hp.2).1 ?_
    have hx' := sin_sq_add_cos_sq (π * x)
    have hy' := sin_sq_add_cos_sq (π * y)
    refine mul_left_cancel₀ (show (1 - τ ^ 2 / 4) ≠ 0 by linarith) ?_
    simp only [crossSq] at hsq
    linear_combination (400 / 361) * hsq - τ ^ 2 / 4 * hx' + τ ^ 2 / 4 * hy'
  have hcase : x = y ∨ x = 1 - y := by
    rcases le_or_gt x (1 / 2) with a | a <;> rcases le_or_gt y (1 / 2) with b | b
    all_goals
      have key : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 / 2 → 0 ≤ q → q ≤ 1 / 2 →
          sin (π * p) = sin (π * q) → p = q := fun {p q} p0 p1 q0 q1 e =>
        mul_left_cancel₀ pi_ne_zero (Real.strictMonoOn_sin.injOn
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ e)
    · exact .inl (key hx0 a hy0 b hsin)
    · exact .inr (key hx0 a (by linarith) (by linarith)
        (by rw [hsin, mul_sub, mul_one, sin_pi_sub]))
    · have := key (show 0 ≤ 1 - x by linarith) (by linarith) hy0 b
        (by rw [mul_sub, mul_one, sin_pi_sub, hsin])
      exact .inr (by linarith)
    · have := key (show 0 ≤ 1 - x by linarith) (by linarith) (show 0 ≤ 1 - y by linarith)
        (by linarith) (by rw [mul_sub, mul_one, sin_pi_sub, hsin, mul_sub, mul_one, sin_pi_sub])
      exact .inl (by linarith)
  refine hcase.elim id fun hxy => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact deformedVector_ne hτ hτ'.le (by linarith) (by linarith)
      (by rw [h, show (1 : ℝ) - x = y by linarith] : deformedVector n τ x = deformedVector n τ _)
  · exact deformedVector_ne hτ hτ'.le (show 0 < y by linarith) (by linarith)
      (by rw [← h, show (1 : ℝ) - y = x by linarith] : deformedVector n τ y = deformedVector n τ _)

/-- The turning knot never meets the arc from the pole of projection to the inner circle. -/
lemma crossImag_ne_zero_or (n : ℤ) (t : ℝ) (hu : cos (2 * π * longExt n t) = 1) :
    crossImag 1 t ≠ 0 ∨ crossReal 1 t ≤ 0 := by
  obtain ⟨j, hj⟩ := (cos_eq_one_iff _).1 hu
  have hj' : longExt n t = j := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  simp only [longExt] at hj'
  set x := Int.fract t with hx
  have hx0 : 0 ≤ x := Int.fract_nonneg t
  have hx1 : x < 1 := Int.fract_lt_one t
  obtain ⟨k, hk⟩ : ∃ k : ℤ, longAngle n x = k := ⟨j - (1 + n) * ⌊t⌋, by push_cast; linarith⟩
  have between : ∀ a : ℤ, (a : ℝ) < longAngle n x → longAngle n x < a + 1 → False :=
    fun a p q => by
      rw [hk] at p q
      have : (k : ℝ) < ((a + 1 : ℤ) : ℝ) := by push_cast; exact q
      have := Int.cast_lt.1 this
      have := Int.cast_lt.1 p
      omega
  have hr : 0 ≤ knotRadius x := mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le hx0) (mul_le_of_le_one_right pi_pos.le hx1.le))
  have hshift : 0 ≤ chordShift (knotRadius x) ∧ chordShift (knotRadius x) ≤ 1 / 4 := by
    rw [chordShift, step_of_le (t := -knotRadius x) (by norm_num) (by linarith), sub_zero]
    exact ⟨div_nonneg (step_nonneg _ _ _) (by norm_num),
      div_le_div_of_nonneg_right (step_le_one _ _ _) (by norm_num)⟩
  have hcap : 0 ≤ capShare x ∧ capShare x ≤ 1 := ⟨step_nonneg _ _ _, step_le_one _ _ _⟩
  have hprod : |chordShift (knotRadius x) * (1 - 2 * capShare x)| ≤ 1 / 4 := by
    rw [abs_mul]
    calc _ ≤ 1 / 4 * (1 : ℝ) := mul_le_mul (abs_le.2 ⟨by linarith, hshift.2⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  obtain ⟨hp1, hp2⟩ := abs_le.1 hprod
  simp only [longAngle] at between
  -- outside the turns along the inner circle the long angle is not whole
  have hw : 22 / 100 < x ∧ x < 25 / 100 ∨ 30 / 100 < x ∧ x < 33 / 100 := by
    by_contra hno
    rw [not_or, not_and', not_and'] at hno
    rcases le_or_gt x (22 / 100) with a | a
    · refine between 0 ?_ ?_ <;>
        rw [step_of_le (by norm_num) a, step_of_le (by norm_num) (by linarith)] <;>
        push_cast <;> linarith
    have b : 25 / 100 ≤ x := not_lt.1 fun c => hno.1 c a
    rcases le_or_gt x (30 / 100) with c | c
    · refine between 1 ?_ ?_ <;>
        rw [step_of_ge (by norm_num) b, step_of_le (by norm_num) c] <;> push_cast <;> linarith
    have d : 33 / 100 ≤ x := not_lt.1 fun e => hno.2 e c
    refine between (1 + n) ?_ ?_ <;>
      rw [step_of_ge (by norm_num) b, step_of_ge (by norm_num) d] <;> push_cast <;> linarith
  left
  rw [show crossImag 1 t = crossImag 1 x from by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3)
      ((periodic_deformedVector n 1).sub_int_mul_eq (x := t) ⌊t⌋)
    simp only [mul_one] at this
    exact this.symm]
  have hxf : shortExt x = shortAngle x := by
    simp [shortExt, Int.floor_eq_zero_iff.2 ⟨hx0, hx1⟩, Int.fract_eq_self.2 ⟨hx0, hx1⟩]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, shortAngle x = 1 / 4 + m := by
    rcases hw with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨0, by rw [shortAngle_of_le (by linarith)]; simp⟩
    · refine ⟨1, ?_⟩
      simp only [shortAngle, capShare]
      rw [step_of_ge (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
        step_of_le (by norm_num) (by linarith)]
      norm_num
  have hang : 2 * π * shortExt x = π / 2 + m * (2 * π) := by rw [hxf, hm]; ring
  rw [crossImag, hang, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, sin_pi_div_two,
    cos_pi_div_two]
  simp only [one_mul, mul_zero, zero_mul, sub_zero]
  have hx2 : 0 < x := by rcases hw with h | h <;> linarith [h.1]
  have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx2) (mul_lt_of_lt_one_right pi_pos hx1)
  positivity

/-- The rotation by the angle `a` in the plane across the inner circle, after which the plane of
the first and the last axes is turned by the angle `b`. -/
def rotated (a b : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos b * q 0 - sin b * (sin a * q 2 + cos a * q 3), q 1, cos a * q 2 - sin a * q 3,
    sin b * q 0 + cos b * (sin a * q 2 + cos a * q 3)]

/-- A rotated deformed knot off the pole is a sphere curve. -/
lemma isSphereCurve_rotated (n : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (a b : ℝ)
    (hpole : ∀ t, rotated a b (deformedVector n τ t) 3 ≠ 1) :
    IsSphereCurve fun t => rotated a b (deformedVector n τ t) := by
  have hτ2 : τ ^ 2 < 4 := by nlinarith [hτ.1, hτ.2]
  have hv : ∀ i, ContDiff ℝ ∞ fun t => deformedVector n τ t i := by
    have hw := contDiff_shortExt
    have hu := contDiff_longExt n
    have hs : ContDiff ℝ ∞ fun t => √(1 - crossSq τ t) :=
      (by unfold crossSq; fun_prop : ContDiff ℝ ∞ fun t => 1 - crossSq τ t).sqrt
        fun t => (one_sub_crossSq_pos hτ2.le t).ne'
    intro i
    fin_cases i <;> simp [deformedVector, crossReal, crossImag] <;> fun_prop
  refine ⟨?_, fun t => ?_, fun t => ?_, hpole, fun t ht => ?_, fun s t h => ?_⟩
  · have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    have h3 := hv 3
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [rotated] <;> fun_prop
  · show rotated a b _ = rotated a b _
    rw [periodic_deformedVector n τ t]
  · have ha := sin_sq_add_cos_sq a
    have hb := sin_sq_add_cos_sq b
    have h := sq_sum_deformedVector n hτ2.le t
    simp only [rotated, PiLp.toLp_apply, Matrix.cons_val]
    linear_combination h + (deformedVector n τ t 0 ^ 2 +
      (sin a * deformedVector n τ t 2 + cos a * deformedVector n τ t 3) ^ 2) * hb +
      (deformedVector n τ t 2 ^ 2 + deformedVector n τ t 3 ^ 2) * ha
  · simp only [rotated, PiLp.toLp_apply] at ht
    have e0 := ht 0
    have e2 := ht 2
    have e3 := ht 3
    simp only [Matrix.cons_val] at e0 e2 e3
    have hm : HasDerivAt (fun s => sin a * deformedVector n τ s 2 +
        cos a * deformedVector n τ s 3) 0 t := by
      refine (((e3.const_mul (cos b)).sub (e0.const_mul (sin b))).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]
      linear_combination -(sin a * deformedVector n τ s 2 + cos a * deformedVector n τ s 3) *
        sin_sq_add_cos_sq b
    refine regular_deformedVector n hτ.1 t ?_ ?_
    · refine (((e2.const_mul (cos a)).add (hm.const_mul (sin a))).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [Pi.add_apply]
      linear_combination -deformedVector n τ s 2 * sin_sq_add_cos_sq a
    · refine (((hm.const_mul (cos a)).sub (e2.const_mul (sin a))).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]
      linear_combination -deformedVector n τ s 3 * sin_sq_add_cos_sq a
  · have e : ∀ i, rotated a b (deformedVector n τ s) i = rotated a b (deformedVector n τ t) i :=
      fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp only [rotated, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2 e3
    have ha := sin_sq_add_cos_sq a
    have hb := sin_sq_add_cos_sq b
    refine eq_imp_deformedVector (n := n) hτ.1 hτ2 s t ?_
    set p := deformedVector n τ s
    set q := deformedVector n τ t
    have em : sin a * p 2 + cos a * p 3 = sin a * q 2 + cos a * q 3 := by
      linear_combination cos b * e3 - sin b * e0 -
        (sin a * p 2 + cos a * p 3 - (sin a * q 2 + cos a * q 3)) * hb
    ext i
    fin_cases i
    · show p 0 = q 0
      linear_combination cos b * e0 + sin b * e3 - (p 0 - q 0) * hb
    · exact e1
    · show p 2 = q 2
      linear_combination cos a * e2 + sin a * em - (p 2 - q 2) * ha
    · show p 3 = q 3
      linear_combination cos a * em - sin a * e2 - (p 3 - q 3) * ha

/-- The turning knot in space, the inner circle as the vertical axis. -/
def turningCurve (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let q := deformedVector n 1 t
  !₂[q 2 / (1 - q 0), q 3 / (1 - q 0), -q 1 / (1 - q 0)]

lemma contDiff_deformedVector_family (n : ℤ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h2 : ∀ x, f x ^ 2 ≤ 4) (i : Fin 4) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => deformedVector n (f x) x.2 i := by
  have hw := contDiff_shortExt.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hu := (contDiff_longExt n).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  simp only [comp_def] at hw hu
  have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => √(1 - crossSq (f x) x.2) :=
    (by unfold crossSq; fun_prop :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - crossSq (f x) x.2).sqrt
      fun x => (one_sub_crossSq_pos (h2 x) _).ne'
  fin_cases i <;> simp [deformedVector, crossReal, crossImag] <;> fun_prop

/-- The first step of the rotation does not meet the pole. -/
lemma rotated_zero_ne_one (n : ℤ) {τ : ℝ} (hτ : τ ^ 2 ≤ 4) (a t : ℝ) :
    rotated a 0 (deformedVector n τ t) 3 ≠ 1 := fun h => by
  simp only [rotated, PiLp.toLp_apply, Matrix.cons_val, sin_zero, cos_zero, zero_mul, one_mul,
    zero_add] at h
  have hc := crossReal_sq_add_crossImag_sq τ t
  have hle := crossSq_le hτ t
  simp only [deformedVector, PiLp.toLp_apply, Matrix.cons_val] at h
  nlinarith [sq_nonneg (cos a * crossReal τ t - sin a * crossImag τ t), sin_sq_add_cos_sq a]

/-- The second step of the rotation does not meet the pole. -/
lemma rotated_half_ne_one (n : ℤ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) (t : ℝ) :
    rotated (π / 2) b (deformedVector n 1 t) 3 ≠ 1 := fun h => by
  have hsum := sq_sum_deformedVector n (show (1 : ℝ) ^ 2 ≤ 4 by norm_num) t
  have hsb := sin_sq_add_cos_sq b
  simp only [rotated, PiLp.toLp_apply, Matrix.cons_val, sin_pi_div_two, cos_pi_div_two,
    one_mul, zero_mul, add_zero] at h
  have hpos := crossSq_pos one_ne_zero t
  have hlt := one_sub_crossSq_pos (show (1 : ℝ) ^ 2 ≤ 4 by norm_num) t
  have hcs := crossReal_sq_add_crossImag_sq 1 t
  simp only [deformedVector, PiLp.toLp_apply, Matrix.cons_val] at h hsum
  have hr := Real.sq_sqrt hlt.le
  set r := √(1 - crossSq 1 t)
  set C := cos (2 * π * longExt n t)
  set S := sin (2 * π * longExt n t)
  have hsq : (r * C - sin b) ^ 2 + (r * S) ^ 2 + (crossReal 1 t - cos b) ^ 2 +
      crossImag 1 t ^ 2 = 0 := by linear_combination hsum + hsb - 2 * h
  have q0 := sq_nonneg (r * C - sin b)
  have q1 := sq_nonneg (r * S)
  have q2 := sq_nonneg (crossReal 1 t - cos b)
  have q3 := sq_nonneg (crossImag 1 t)
  have z0 : r * C = sin b := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) q0))
  have z1 : r * S = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) q1)
  have z2 : crossReal 1 t = cos b :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) q2))
  have z3 : crossImag 1 t = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) q3)
  have hr0 : 0 < r := Real.sqrt_pos.2 hlt
  have hS : S = 0 := (mul_eq_zero.1 z1).resolve_left hr0.ne'
  have hC : 0 ≤ C := by
    by_contra hneg
    have := sin_nonneg_of_nonneg_of_le_pi hb (by linarith [pi_pos])
    nlinarith
  have hC1 : C = 1 := by
    have hu := sin_sq_add_cos_sq (2 * π * longExt n t)
    change S ^ 2 + C ^ 2 = 1 at hu
    rw [hS] at hu
    nlinarith
  rcases crossImag_ne_zero_or n t hC1 with h' | h'
  · exact h' z3
  · have hb0 : 0 ≤ cos b := cos_nonneg_of_mem_Icc ⟨by linarith, hb'⟩
    rw [z3, z2, show cos b = 0 by linarith] at hcs
    linarith

/-- A knot in space traced by the turning curve is isotopic to the model knot. -/
theorem exists_knot_turningCurve (n : ℤ) :
    ∃ K : Knot, (∀ i, K.1.curve i = turningCurve n) ∧ (modelKnot n).1.IsIsotopic K.1 := by
  have hmem : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hsq : ∀ u, smoothTransition u ^ 2 ≤ 4 := fun u => by nlinarith [(hmem u).1, (hmem u).2]
  have hrot : ∀ {f g e : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ e →
      (∀ x, e x ^ 2 ≤ 4) → ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        rotated (f x) (g x) (deformedVector n (e x) x.2) i := fun hf hg he h2 i => by
    have h0 := contDiff_deformedVector_family n he h2 0
    have h1 := contDiff_deformedVector_family n he h2 1
    have h2' := contDiff_deformedVector_family n he h2 2
    have h3 := contDiff_deformedVector_family n he h2 3
    fin_cases i <;> simp [rotated] <;> fun_prop
  -- deform
  obtain ⟨K₁, hK₁⟩ := (isSphereCurve_rotated n (τ := 1) ⟨zero_le_one, le_rfl⟩ 0 0
    (rotated_zero_ne_one n (by norm_num) 0)).exists_knot
  have s₁ : (modelKnot n).1.IsIsotopic K₁.1 := by
    refine IsSphereCurve.isIsotopic_of_family
      (C := fun u t => rotated 0 0 (deformedVector n (smoothTransition u) t))
      (fun u _ => isSphereCurve_rotated n (hmem u) 0 0 (rotated_zero_ne_one n (hsq u) 0))
      (hrot contDiff_const contDiff_const (smoothTransition.contDiff.comp contDiff_fst)
        fun x => hsq _)
      (fun u t => rotated_zero_ne_one n (hsq u) 0 t) (fun i => funext fun t => ?_)
      (by simpa using hK₁)
    show modelCurve n t = _
    rw [smoothTransition.zero, deformedVector_zero]
    ext j
    fin_cases j <;> simp [modelCurve, modelPoint, ofSphereThree, project, rotated, SphereThree.mk']
  -- turn the plane across the inner circle
  obtain ⟨K₂, hK₂⟩ := (isSphereCurve_rotated n (τ := 1) ⟨zero_le_one, le_rfl⟩ (π / 2) 0
    (rotated_zero_ne_one n (by norm_num) _)).exists_knot
  have s₂ : K₁.1.IsIsotopic K₂.1 := by
    refine IsSphereCurve.isIsotopic_of_family
      (C := fun u t => rotated (π / 2 * u) 0 (deformedVector n 1 t))
      (fun u _ => isSphereCurve_rotated n ⟨zero_le_one, le_rfl⟩ _ 0
        (rotated_zero_ne_one n (by norm_num) _))
      (hrot (by fun_prop) contDiff_const contDiff_const fun _ => by norm_num)
      (fun u t => rotated_zero_ne_one n (by norm_num) _ t) (by simpa using hK₁)
      (by simpa using hK₂)
  -- turn the pole onto the inner circle
  have hb : ∀ u, π / 2 * smoothTransition u ∈ Icc 0 (π / 2) := fun u =>
    ⟨mul_nonneg (by positivity) (hmem u).1, mul_le_of_le_one_right (by positivity) (hmem u).2⟩
  obtain ⟨K₃, hK₃⟩ := (isSphereCurve_rotated n (τ := 1) ⟨zero_le_one, le_rfl⟩ (π / 2) (π / 2)
    (rotated_half_ne_one n (by positivity) le_rfl)).exists_knot
  have s₃ : K₂.1.IsIsotopic K₃.1 := by
    refine IsSphereCurve.isIsotopic_of_family
      (C := fun u t => rotated (π / 2) (π / 2 * smoothTransition u) (deformedVector n 1 t))
      (fun u _ => isSphereCurve_rotated n ⟨zero_le_one, le_rfl⟩ _ _
        (rotated_half_ne_one n (hb u).1 (hb u).2))
      (hrot contDiff_const (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst))
        contDiff_const fun _ => by norm_num)
      (fun u t => rotated_half_ne_one n (hb u).1 (hb u).2 t) (by simpa using hK₂)
      (by simpa using hK₃)
  -- turn space
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => !₂[-p 0, -p 2, -p 1]
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [Φ] <;> fun_prop
  have hΦΦ : Function.LeftInverse Φ Φ := fun p => by
    ext i; fin_cases i <;> simp [Φ]
  have hlin : ∃ l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (⇑l = Φ) ∧ 0 < LinearMap.det l := by
    refine ⟨Matrix.toEuclideanLin !![-1, 0, 0; 0, 0, -1; 0, -1, 0], funext fun p => ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [Φ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
      simp [Matrix.det_fin_three]
  obtain ⟨l, hl, hdet⟩ := hlin
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos hΦ hΦ hΦΦ hΦΦ (by
    rw [← hl, show (⇑l : EuclideanSpace ℝ (Fin 3) → _) = ⇑(LinearMap.toContinuousLinearMap l)
      from rfl, ContinuousLinearMap.fderiv]
    exact hdet)
  refine ⟨⟨{ numComponents := 1
             curve := fun _ t => Φ (project (rotated (π / 2) (π / 2) (deformedVector n 1 t)))
             smooth := fun _ => hΦ.comp (K₃.1.smooth (finCongr K₃.2.symm 0) |> fun h => by
               simpa [hK₃] using h)
             periodic := fun _ t => by
               show Φ (project (rotated _ _ _)) = _
               rw [periodic_deformedVector n 1 t]
             deriv_ne_zero := fun _ t h => ?_
             eq_imp := fun i j s t h => ⟨Subsingleton.elim _ _, ?_⟩ }, rfl⟩,
    fun _ => ?_, ((s₁.trans s₂).trans s₃).trans
      ⟨finCongr K₃.2, ψ, fun _ => .id, fun i t => by rw [hK₃, hψ]; rfl⟩⟩
  · have hne := K₃.1.deriv_ne_zero (finCongr K₃.2.symm 0) t
    rw [hK₃] at hne
    have hd := (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hΦ.comp (K₃.1.smooth (finCongr K₃.2.symm 0) |> fun h => by
        simpa [hK₃] using h)).differentiable (by simp) t).hasDerivAt
    simp only [comp_def, hΦΦ _, h, map_zero] at hd
    exact hne hd.deriv
  · exact (K₃.1.eq_imp (finCongr K₃.2.symm 0) (finCongr K₃.2.symm 0) s t
      (by rw [hK₃]; exact hΦΦ.injective h)).2
  · funext t
    ext j
    fin_cases j <;> simp [Φ, turningCurve, project, rotated] <;> ring

end Canon.PretzelTwoThree

end
