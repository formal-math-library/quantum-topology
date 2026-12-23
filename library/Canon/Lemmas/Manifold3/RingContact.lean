/-
A contact form of the product of a circle and a two-sphere that is not isotopic to its negative.
-/
import Canon.Lemmas.EulerStructure.ScalingTwistObstruction
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.Manifold3.TwistedContact

/-!
# A contact form that is not isotopic to its negative

Let `A` be the vector of `TwistedContact`.  The form `⟪A (y / |y|), dy⟫ / |y|` of punctured space is
invariant under scalings, so it is a form of their quotient, which is `S¹ × S²`.  It is positive
contact, and so is its negative.  As a map of the sphere to the vectors that are not zero, `A` is
homotopic to a rotation and `-A` to a reflection, so the two contact structures are not isotopic.

## Main results

* `Manifold3.RingContact.isContactForm_form`: the form is positive contact.
* `Manifold3.RingContact.isContactForm_neg`: the negative of a contact form is one.
* `Manifold3.RingContact.not_isContactIsotopic_neg`: it is not isotopic to its negative.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Filter Manifold ScalingQuotient Manifold3.RadialForm

noncomputable section

namespace Manifold3.RingContact

/-- The coefficients of the invariant form. -/
def coeff (i : Fin 3) (p : Space3) : ℝ := ‖p‖⁻¹ * TwistedContact.field (‖p‖⁻¹ • p) i

/-- The coefficients as polynomials in the coordinates and the inverse length. -/
theorem coeff_eq (p : Space3) :
    coeff 0 p = ‖p‖⁻¹ ^ 4 * (TwistedContact.weight p * p 0) - ‖p‖⁻¹ ^ 3 * (p 2 * p 1) ∧
      coeff 1 p = ‖p‖⁻¹ ^ 4 * (TwistedContact.weight p * p 1) + ‖p‖⁻¹ ^ 3 * (p 2 * p 0) ∧
      coeff 2 p = ‖p‖⁻¹ ^ 4 * (TwistedContact.weight p * p 2) := by
  simp only [coeff, TwistedContact.field_apply, TwistedContact.weight, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The coefficients scale with the inverse. -/
theorem coeff_smul {c : ℝ} (hc : 0 < c) (i : Fin 3) (p : Space3) :
    coeff i (c • p) = c⁻¹ * coeff i p := by
  rw [coeff, coeff, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_assoc,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- The inverse length is differentiable off the origin. -/
theorem hasFDerivAt_inv_norm {p : Space3} (hp : p ≠ 0) :
    HasFDerivAt (fun q : Space3 => ‖q‖⁻¹) (-(‖p‖⁻¹ ^ 3) • innerSL ℝ p) p := by
  have h0 := norm_ne_zero_iff.2 hp
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt p
    (((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sqrt (pow_ne_zero 2 h0)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (Real.sqrt_sq (norm_nonneg q)).symm))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Real.sqrt_sq]
  field_simp

/-- The square of the inverse length. -/
theorem inv_norm_sq_mul {p : Space3} (hp : p ≠ 0) :
    ‖p‖⁻¹ ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = 1 := by
  have h := EuclideanSpace.norm_sq_eq p
  rw [Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [← h, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), one_pow]

/-- The exterior derivative of the invariant form. -/
theorem extDeriv_coeff {p : Space3} (hp : p ≠ 0) (u v : Space3) :
    _root_.extDeriv (RadialForm.form coeff) p ![u, v] =
      ((3 * ‖p‖⁻¹ ^ 5 * p 2 ^ 2 - ‖p‖⁻¹ ^ 3) * p 0 - 2 * ‖p‖⁻¹ ^ 4 * p 2 * p 1) *
          (u 1 * v 2 - u 2 * v 1) +
        ((3 * ‖p‖⁻¹ ^ 5 * p 2 ^ 2 - ‖p‖⁻¹ ^ 3) * p 1 + 2 * ‖p‖⁻¹ ^ 4 * p 2 * p 0) *
          (u 2 * v 0 - u 0 * v 2) +
        (3 * ‖p‖⁻¹ ^ 5 * p 2 ^ 2 - ‖p‖⁻¹ ^ 3) * p 2 * (u 0 * v 1 - u 1 * v 0) := by
  have hx : ∀ i : Fin 3, HasFDerivAt (fun p : Space3 => p i)
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hq : HasFDerivAt TwistedContact.weight _ p :=
    (((((hx 2).pow 2).const_mul 3).fun_sub ((hx 0).pow 2)).fun_sub ((hx 1).pow 2)).mul_const
      (1 / 4 : ℝ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [TwistedContact.weight]; ring)
  have hs := hasFDerivAt_inv_norm hp
  have hc0 := ((hs.pow 4).mul (hq.mul (hx 0))).fun_sub ((hs.pow 3).mul ((hx 2).mul (hx 1)))
  have hc1 := ((hs.pow 4).mul (hq.mul (hx 1))).fun_add ((hs.pow 3).mul ((hx 2).mul (hx 0)))
  have hc2 := (hs.pow 4).mul (hq.mul (hx 2))
  have h : HasFDerivAt (RadialForm.form coeff) _ p :=
    (((hc0.smul_const (dx 0)).fun_add (hc1.smul_const (dx 1))).fun_add
      (hc2.smul_const (dx 2))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp [RadialForm.form, Fin.sum_univ_three, coeff_eq])
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  have hr := inv_norm_sq_mul hp
  generalize ‖p‖⁻¹ = s at *
  simp [dx_apply, TwistedContact.weight, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (-3 * s ^ 3 * p 2 * (u 0 * v 1 - u 1 * v 0)) * hr

/-- The product of the invariant form and its exterior derivative. -/
theorem wedge_coeff {p : Space3} (hp : p ≠ 0) (u v w : Space3) :
    RadialForm.form coeff p ![u] * _root_.extDeriv (RadialForm.form coeff) p ![v, w] -
        RadialForm.form coeff p ![v] * _root_.extDeriv (RadialForm.form coeff) p ![u, w] +
        RadialForm.form coeff p ![w] * _root_.extDeriv (RadialForm.form coeff) p ![u, v] =
      ‖p‖⁻¹ ^ 7 *
          ((6 * p 2 ^ 4 + 3 * p 2 ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + (p 0 ^ 2 + p 1 ^ 2) ^ 2) / 4) *
        (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
          u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  have hr := inv_norm_sq_mul hp
  simp only [extDeriv_coeff hp, form_apply, coeff_eq, TwistedContact.weight]
  generalize ‖p‖⁻¹ = s at *
  linear_combination (3 * s ^ 7 * p 2 ^ 2 * ((3 * p 2 ^ 2 - p 0 ^ 2 - p 1 ^ 2) / 4) *
    (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0))) * hr

/-- The invariant form is smooth off the origin. -/
theorem contDiffOn_coeff : ContDiffOn ℝ ∞ (RadialForm.form coeff) {0}ᶜ := by
  have hs : ContDiffOn ℝ ∞ (fun q : Space3 => ‖q‖⁻¹) {0}ᶜ := fun p hp =>
    ((contDiffAt_norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).contDiffWithinAt
  refine ContDiffOn.sum fun i _ => ContDiffOn.smul (f := fun q : Space3 => coeff i q)
    (g := fun _ : Space3 => dx i) ?_ contDiffOn_const
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (coeff_eq _).1,
    (coeff_eq _).2.1, (coeff_eq _).2.2, TwistedContact.weight]
  · exact ((hs.pow 4).mul (by fun_prop)).sub ((hs.pow 3).mul (by fun_prop))
  · exact ((hs.pow 4).mul (by fun_prop)).add ((hs.pow 3).mul (by fun_prop))
  · exact (hs.pow 4).mul (by fun_prop)

/-! ### The form of the quotient -/

/-- The standard orientation of the quotient. -/
def orientation : Manifold.Orientation (𝓡 3) Space where
  toFun _ := (Orientation.euclidean 3).toFun 0
  locally_const x₀ := by
    filter_upwards [(chart x₀).open_source.mem_nhds (mem_chart_source x₀)] with x hx
    have hc : 0 < ‖chart x₀ x‖ / ‖chart x x‖ := div_pos (norm_pos_iff.2 (chart_apply hx).1)
      (norm_pos_iff.2 (chart_apply (mem_chart_source x)).1)
    let A : Space3 ≃ₗ[ℝ] Space3 := LinearEquiv.smulOfNeZero ℝ Space3 _ hc.ne'
    have hdet : 0 < LinearMap.det (A : Space3 →ₗ[ℝ] Space3) := by
      rw [show (A : Space3 →ₗ[ℝ] Space3) = (‖chart x₀ x‖ / ‖chart x x‖) • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id]
      positivity
    have hmap : ∀ o : _root_.Orientation ℝ Space3 (Fin (finrank ℝ Space3)),
        _root_.Orientation.map _ A o = o := fun o =>
      (_root_.Orientation.map_eq_iff_det_pos o _ (by simp)).2 hdet
    exact ⟨A, fun v => (tangentCoordChange_eq (mem_chart_source x) hx v).symm, hmap _⟩

/-- The form of the quotient. -/
def form (z : Space) : TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ := RadialForm.form coeff (lift z)

/-- The chart at a point reads forms after a scaling. -/
theorem formInChart_chart (η : (z : Space) → TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ) {x₀ z : Space}
    (hz : z ∈ (chart x₀).source) (v : Fin 1 → Space3) :
    formInChartB (𝓡 3) x₀ η (chart x₀ z) v =
      η z fun i => (‖lift z‖ / ‖chart x₀ z‖) • (show Space3 from v i) := by
  refine (formInChart_apply _ _ _ _).trans ?_
  have key : ∀ w, w = z → η w (fun i => tangentCoordChange (𝓡 3) x₀ w w (v i)) =
      η z fun i => (‖lift z‖ / ‖chart x₀ z‖) • (show Space3 from v i) := by
    rintro _ rfl
    exact congrArg (η _) (funext fun i => by
      rw [tangentCoordChange_eq hz (mem_chart_source _), chart_self])
  exact key _ ((chart x₀).left_inv hz)

/-- Charts read the form as the invariant form. -/
theorem formInChart_form {x₀ : Space} {b : Space3} (hb : b ∈ (chart x₀).target) :
    formInChartB (𝓡 3) x₀ form b = RadialForm.form coeff b := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (chart x₀).source, chart x₀ z = b :=
    ⟨_, (chart x₀).map_target hb, (chart x₀).right_inv hb⟩
  refine ContinuousAlternatingMap.ext fun v => (formInChart_chart form hz v).trans ?_
  have hc : 0 < ‖lift z‖ / ‖chart x₀ z‖ :=
    div_pos (norm_pos_iff.2 (lift_ne_zero z)) (norm_pos_iff.2 (chart_apply hz).1)
  have hl := (eventuallyEq_change hz (mem_chart_source z)).self_of_nhds
  simp only [(chart x₀).left_inv hz, chart_self] at hl
  show RadialForm.form coeff (lift z) _ = _
  generalize ‖lift z‖ / ‖chart x₀ z‖ = c at *
  simp only [hl, RadialForm.form, coeff_smul hc, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dx_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- The form is smooth. -/
theorem isSmoothForm_form : IsSmoothForm (𝓡 3) form := fun x₀ => by
  have ht : (extChartAt (𝓡 3) x₀).target = (chart x₀).target := by simp [extChartAt, chartAt]; rfl
  rw [ht]
  refine (contDiffOn_coeff.mono fun b hb => ?_).congr fun b hb => formInChart_form hb
  rw [← (chart x₀).right_inv hb]
  exact (chart_apply ((chart x₀).map_target hb)).1

/-- The exterior derivative of the form. -/
theorem extDeriv_form (z : Space) :
    Manifold.extDeriv (𝓡 3) form z = _root_.extDeriv (RadialForm.form coeff) (lift z) := by
  have ht : chart z z ∈ (chart z).target := (chart z).map_source (mem_chart_source z)
  have h : formInChartB (𝓡 3) z form =ᶠ[𝓝 (chart z z)] RadialForm.form coeff := by
    filter_upwards [(chart z).open_target.mem_nhds ht] with b hb
    exact formInChart_form hb
  have h2 := h.extDeriv_eq
  rw [← extDerivWithin_univ] at h2
  rw [← chart_self]
  refine Eq.trans ?_ h2
  show extDerivWithin (formInChartB (𝓡 3) z form) (range (𝓡 3)) (chart z z) = _
  rw [modelWithCornersSelf_coe, range_id]

/-- **The form is positive contact.** -/
theorem isContactForm_form : IsContactForm orientation form := by
  refine ⟨isSmoothForm_form, fun z b hb => ?_⟩
  let B : Fin 3 → Space3 := fun i => b (finCongr finrank_euclideanSpace_fin.symm i)
  have hdet := (orientation_eq_euclidean_iff b (0 : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  have hp := lift_ne_zero z
  have hB : B = ![B 0, B 1, B 2] := by funext i; fin_cases i <;> rfl
  have hw := wedgeOne_apply_two (I := 𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
    (Manifold.extDeriv (𝓡 3) form) z (B 0) (B 1) (B 2)
  rw [extDeriv_form] at hw
  refine lt_of_lt_of_eq (mul_pos (mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 hp)) 7) ?_)
    (lt_of_lt_of_eq hdet ?_)) ((hw.trans (wedge_coeff hp (B 0) (B 1) (B 2))).symm.trans
      (congrArg (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
        (Manifold.extDeriv (𝓡 3) form) z) hB.symm))
  · generalize lift z = p at *
    rcases eq_or_ne (p 2) 0 with hz | hz
    · have h := inv_norm_sq_mul hp
      have : 0 < p 0 ^ 2 + p 1 ^ 2 := by
        refine lt_of_le_of_ne (by positivity) fun h0 => ?_
        rw [← h0, hz] at h
        norm_num at h
      rw [hz]
      positivity
    · positivity
  · simp only [Matrix.of_apply]
    show B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 2 1 * B 1 2 - B 1 0 * B 0 1 * B 2 2 +
      B 1 0 * B 2 1 * B 0 2 + B 2 0 * B 0 1 * B 1 2 - B 2 0 * B 1 1 * B 0 2 = _
    ring

/-- The negative of a contact form is one. -/
theorem isContactForm_neg {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsContactForm o α) :
    IsContactForm o (-α) := by
  refine ⟨h.1.neg, fun x b hb => lt_of_lt_of_eq (h.2 x b hb) ?_⟩
  have hd : Manifold.extDeriv (𝓡 3) (-α) = -Manifold.extDeriv (𝓡 3) α := by
    rw [← neg_one_smul ℝ α, Manifold.extDeriv_smul, neg_one_smul]
  rw [hd, wedgeOne_apply, wedgeOne_apply]
  exact Finset.sum_congr rfl fun i _ => by simp

/-! ### The plane field -/

/-- The value of the form on the vector with the coordinate `a`. -/
theorem form_vector (z : Space) (a : Space3) : form z (fun _ => vector z a) =
    ∑ i, TwistedContact.field (axis z).1 i * a i := by
  have h0 : 0 < ‖lift z‖ := norm_pos_iff.2 (lift_ne_zero z)
  have hz : ‖lift z‖⁻¹ • lift z = (axis z).1 := by
    rw [lift, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      inv_smul_smul₀ (Real.exp_pos _).ne']
  show RadialForm.form coeff (lift z) (fun _ => ‖lift z‖ • a) = _
  simp only [RadialForm.form, coeff, hz, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, dx_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- The vector of the form, as a map of the sphere. -/
def normal : C(S2, E3) :=
  ⟨fun n => TwistedContact.field n.1, TwistedContact.continuous_field.comp continuous_subtype_val⟩

/-- It has no zeros. -/
theorem normal_ne_zero (n : S2) : normal n ≠ 0 :=
  TwistedContact.field_ne_zero (ne_zero_of_mem_unit_sphere n)

/-- The half turn of the sphere about the vertical axis. -/
def halfTurn : C(S2, S2) :=
  ⟨fun n => ⟨!₂[-n.1 0, -n.1 1, n.1 2], by
    have h := norm_eq_of_mem_sphere n
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simpa using h⟩, by fun_prop⟩

/-- Between the half turn and the vector of the form there are no zeros. -/
theorem segment_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : S2) :
    (1 - t) • (halfTurn n).1 + t • normal n ≠ 0 := by
  intro h
  obtain ⟨e0, e1, e2⟩ := TwistedContact.field_apply n.1
  have hn := EuclideanSpace.norm_sq_eq n.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [halfTurn, normal, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, e0, e1, e2, TwistedContact.weight] at h0 h1 h2
  simp at h0 h1 h2
  generalize n.1 0 = x at *
  generalize n.1 1 = y at *
  generalize n.1 2 = z at *
  have hb : t * z * (x ^ 2 + y ^ 2) = 0 := by linear_combination x * h1 - y * h0
  have ha : (t * ((3 * z ^ 2 - x ^ 2 - y ^ 2) / 4) - (1 - t)) * (x ^ 2 + y ^ 2) = 0 := by
    linear_combination x * h0 + y * h1
  have ht1 := ht.2
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · have h3 : (1 - t / 4) * z ^ 2 = 0 := by linear_combination z * h2 + t * z ^ 2 * (3 / 4 * hn + h)
    nlinarith
  · have ha := (mul_eq_zero.1 ha).resolve_right h
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right h) with rfl | rfl
    · norm_num at ha
    · have h3 : 3 * t = 4 := by linear_combination 4 * ha - t * hn
      linarith

/-- The vector of the form is homotopic to the half turn. -/
theorem halfTurn_homotopic_normal :
    (ScalingQuotient.inclusion.comp halfTurn).Homotopic (toPunctured normal normal_ne_zero) :=
  ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (halfTurn p.2).1 + (p.1 : ℝ) • normal p.2,
      segment_ne_zero p.1.2 p.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun n => Subtype.ext (by simp [ScalingQuotient.inclusion])
    map_one_left := fun n => Subtype.ext (by simp [toPunctured]) }⟩

/-- The opposite of the vector of the form. -/
theorem neg_normal_ne_zero (n : S2) : (-normal) n ≠ 0 := neg_ne_zero.2 (normal_ne_zero n)

/-- The vector of the form is not homotopic to its opposite. -/
theorem not_homotopic_neg_normal : ¬(toPunctured normal normal_ne_zero).Homotopic
    (toPunctured (-normal) neg_normal_ne_zero) := by
  intro h
  let N : C(Punctured, Punctured) := ⟨fun v => ⟨-v.1, neg_ne_zero.2 v.2⟩, by fun_prop⟩
  have h1 := ContinuousMap.Homotopic.comp (.refl N) halfTurn_homotopic_normal
  have h2 : (ScalingQuotient.inclusion.comp halfTurn).Homotopic
      ((toPunctured radial radial_ne_zero).comp halfTurn) :=
    (halfTurn_homotopic_normal.trans h).trans h1.symm
  have h3 := ContinuousMap.Homotopic.comp h2 (.refl halfTurn)
  refine not_homotopic_inclusion_radial ?_
  have h4 : halfTurn.comp halfTurn = ContinuousMap.id S2 := by
    ext n i
    fin_cases i <;> simp [halfTurn]
  rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h4, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at h3

/-- A smooth family of forms is continuous on vectors with a constant coordinate. -/
theorem continuous_family_vector {A : ℝ → (z : Space) → TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ∀ x₀ : Space, ContDiffOn ℝ ∞
      (fun p : ℝ × Space3 => formInChartB (𝓡 3) x₀ (A p.1) p.2)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) (a : Space3) :
    Continuous fun p : ℝ × Space => A p.1 p.2 fun _ => vector p.2 a := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_
  have hs : (chart x₀).source ∈ 𝓝 x₀ := (chart x₀).open_source.mem_nhds (mem_chart_source x₀)
  have hc : ContinuousAt (fun p : ℝ × Space => chart x₀ p.2) (t₀, x₀) :=
    ((chart x₀).continuousAt (mem_chart_source x₀)).comp continuousAt_snd
  have h1 := ((hA x₀).continuousOn.continuousAt (prod_mem_nhds univ_mem
    (extChartAt_target_mem_nhds x₀))).comp (f := fun p : ℝ × Space => (p.1, chart x₀ p.2))
      (x := (t₀, x₀)) (continuousAt_fst.prodMk hc)
  refine (h1.eval (continuousAt_pi.2 fun _ : Fin 1 =>
    hc.norm.smul (continuousAt_const (y := a)))).congr ?_
  filter_upwards [continuousAt_snd.eventually_mem hs] with p hp
  refine (formInChart_chart (A p.1) hp _).trans (congrArg (A p.1 p.2) (funext fun _ => ?_))
  show (‖lift p.2‖ / ‖chart x₀ p.2‖) • ‖chart x₀ p.2‖ • a = ‖lift p.2‖ • a
  rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (chart_apply hp).1)]

/-- The coefficients of a form at a point of the quotient. -/
def coordinates {z : Space} (η : TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ) : E3 :=
  WithLp.toLp 2 fun i => η fun _ => vector z (EuclideanSpace.single i 1)

/-- A contact form has no zeros. -/
theorem coordinates_ne_zero {o : Manifold.Orientation (𝓡 3) Space}
    {α : (z : Space) → TangentSpace (𝓡 3) z [⋀^Fin 1]→L[ℝ] ℝ} (h : IsContactForm o α) (z : Space) :
    coordinates (α z) ≠ 0 := by
  intro h0
  obtain ⟨v, hv, -⟩ := Reeb.existsUnique_isReebVector h z
  let L : E3 →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1)).symm (α z)
  have hL : L = 0 := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
    have h1 : L (‖lift z‖ • EuclideanSpace.single i 1) = 0 := congrArg (fun v : E3 => v i) h0
    simpa [lift_ne_zero] using h1
  have h1 : L v = 1 := hv.1
  simp [hL] at h1

/-- The coefficients of the form are those of its vector. -/
theorem coordinates_form (z : Space) : coordinates (form z) = normal (axis z) := by
  refine PiLp.ext fun i => (form_vector z _).trans ?_
  simp [normal]

/-- **The form is not isotopic to its negative.** -/
theorem not_isContactIsotopic_neg : ¬IsContactIsotopic orientation form (-form) := by
  rintro ⟨-, -, A, hA, hc, h0, h1⟩
  have hp : ∀ n : S2, axis (proj n.1) = n := fun n => by
    have h := proj_exp_smul 0 n
    rw [Real.exp_zero, one_smul] at h
    rw [h]
    rfl
  have hproj : Continuous fun n : S2 => proj n.1 := continuous_iff_continuousAt.2 fun n =>
    (continuousAt_proj (ne_zero_of_mem_unit_sphere n)).comp continuous_subtype_val.continuousAt
  have hcont : Continuous fun p : unitInterval × S2 => coordinates (A p.1 (proj p.2.1)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_family_vector hA _).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hproj.comp continuous_snd)))
  have e0 : ∀ n : S2, coordinates (A ((0 : unitInterval) : ℝ) (proj n.1)) = normal n := fun n => by
    rw [Icc.coe_zero, h0, coordinates_form, hp]
  have e1 : ∀ n : S2, coordinates (A ((1 : unitInterval) : ℝ) (proj n.1)) = -normal n := fun n => by
    rw [Icc.coe_one, h1, ← hp n, ← coordinates_form, hp]
    exact PiLp.ext fun i => rfl
  exact not_homotopic_neg_normal ⟨{
    toFun := fun p => ⟨coordinates (A p.1 (proj p.2.1)), coordinates_ne_zero (hc p.1) _⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun n => Subtype.ext (e0 n)
    map_one_left := fun n => Subtype.ext (e1 n) }⟩

end Manifold3.RingContact
