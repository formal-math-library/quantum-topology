/-
Space with the metric of a capped cylinder, and with the Euclidean metric.
-/
import Canon.Lemmas.Manifold.LeviCivita.ModelSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The capped cylinder

The scalar product divided by the square of the norm is the metric of a cylinder over the unit
sphere, on which the logarithm of the norm is the length.  Changed in the unit ball it becomes a
metric on the whole space.

## Main definitions

* `Published3.Links.CappedCylinder.metric`, `Published3.Links.CappedCylinder.length`.
* `Published3.Links.CappedCylinder.flatMetric`: the Euclidean metric.

## Main results

* `Published3.Links.CappedCylinder.leviCivita_metric`: the gradient of the length is parallel.
-/

set_option maxSynthPendingDepth 3

open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Published3.Links.CappedCylinder

/-- A positive smooth function which is the identity on the numbers `s ≥ 1` and at most `1` on the
others. -/
def cap (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1) * (s - 1 / 2) + 1 / 2

theorem contDiff_cap : ContDiff ℝ ∞ cap :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul (contDiff_id.sub contDiff_const)).add contDiff_const

theorem cap_of_le {s : ℝ} (hs : 1 ≤ s) : cap s = s := by
  rw [cap, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem cap_le_one {s : ℝ} (hs : s ≤ 1) : cap s ≤ 1 := by
  rcases le_total s (1 / 2) with h | h
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have := mul_le_of_le_one_left (show 0 ≤ s - 1 / 2 by linarith)
      (Real.smoothTransition.le_one (2 * s - 1))
    rw [cap]
    linarith

theorem cap_pos (s : ℝ) : 0 < cap s := by
  rcases le_total s (1 / 2) with h | h
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · have := mul_nonneg (Real.smoothTransition.nonneg (2 * s - 1)) (show 0 ≤ s - 1 / 2 by linarith)
    rw [cap]
    linarith

variable {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}

/-- The length, which is the logarithm of the norm outside the unit ball. -/
def length (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.log (cap (‖x‖ ^ 2)) / 2

/-- The scalar product divided by the square of the norm, changed in the unit ball. -/
def form (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (cap (‖x‖ ^ 2))⁻¹ • innerSL ℝ

theorem contDiff_form : ContDiff ℝ ∞ (form (n := n)) :=
  ((contDiff_cap.comp (contDiff_norm_sq ℝ)).inv fun _ => (cap_pos _).ne').smul contDiff_const

theorem form_symm (x u v : EuclideanSpace ℝ (Fin n)) : form x u v = form x v u :=
  congrArg (_ * ·) (real_inner_comm v u)

theorem form_pos (x u : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) : 0 < form x u u :=
  mul_pos (inv_pos.2 (cap_pos _)) (real_inner_self_pos.2 hu)

variable (n) in
/-- The metric of the capped cylinder on space. -/
def metric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
  coordinateMetric contDiff_form form_symm form_pos

theorem contDiff_length : ContDiff ℝ ∞ (length (n := n)) :=
  ((contDiff_cap.comp (contDiff_norm_sq ℝ)).log fun _ => (cap_pos _).ne').div_const 2

theorem length_pos_iff : 0 < length x ↔ 1 < ‖x‖ ^ 2 := by
  rw [length, div_pos_iff_of_pos_right two_pos, Real.log_pos_iff (cap_pos _).le]
  exact ⟨fun h => not_le.1 fun h' => (cap_le_one h').not_gt h, fun h => by rwa [cap_of_le h.le]⟩

theorem length_eq (hx : 1 < ‖x‖ ^ 2) : length x = Real.log ‖x‖ := by
  rw [length, cap_of_le hx.le, Real.log_pow]
  push_cast
  ring

theorem inner_metric (hx : 1 < ‖x‖ ^ 2) (u v : EuclideanSpace ℝ (Fin n)) :
    (metric n).inner x u v = ⟪u, v⟫ / ‖x‖ ^ 2 := by
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
    L u v) (coordinateMetric_inner contDiff_form form_symm form_pos x)).trans ?_
  show (cap (‖x‖ ^ 2))⁻¹ * ⟪u, v⟫ = _
  rw [cap_of_le hx.le, div_eq_inv_mul]

/-- The parts of the cylinder up to any length are compact. -/
theorem isCompact_length_le (R : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | length x ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le contDiff_length.continuous
    continuous_const) ((Metric.isBounded_closedBall (x := 0) (r := max 1 (Real.exp R))).subset
      fun x hx => ?_)
  rw [mem_closedBall_zero_iff]
  by_contra! h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  have h3 : length x ≤ R := hx
  rw [length_eq (one_lt_pow₀ h1 two_ne_zero), Real.log_le_iff_le_exp (by linarith)] at h3
  linarith

/-- Outside the unit ball a function of the norm may be read without the cap. -/
theorem eventuallyEq_cap {V : Type*} (f : ℝ → V) (hx : 1 < ‖x‖ ^ 2) :
    (fun y : EuclideanSpace ℝ (Fin n) => f (cap (‖y‖ ^ 2))) =ᶠ[𝓝 x] fun y => f (‖y‖ ^ 2) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hx] with y hy
  exact congrArg f (cap_of_le (le_of_lt hy))

/-- The derivative of the metric outside the unit ball. -/
theorem fderiv_form (hx : 1 < ‖x‖ ^ 2) (a u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ form x a u v = -(2 * ⟪x, a⟫ / (‖x‖ ^ 2) ^ 2) * ⟪u, v⟫ := by
  have h : HasFDerivAt (fun y => (‖y‖ ^ 2)⁻¹ • innerSL ℝ) _ x :=
    HasFDerivAt.smul_const ((hasDerivAt_inv (by linarith)).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L a u v)
      ((eventuallyEq_cap (fun s => s⁻¹ • innerSL ℝ) hx).fderiv_eq.trans h.fderiv)).trans ?_
  show -((‖x‖ ^ 2) ^ 2)⁻¹ * (2 • ⟪x, a⟫) * ⟪u, v⟫ = _
  rw [two_smul]
  ring

/-- The derivative of the length outside the unit ball. -/
theorem fderiv_length (hx : 1 < ‖x‖ ^ 2) (a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ length x a = ⟪x, a⟫ / ‖x‖ ^ 2 := by
  have h : HasFDerivAt (fun y => Real.log (‖y‖ ^ 2) / 2) _ x :=
    ((Real.hasDerivAt_log (by linarith)).div_const 2).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L a)
    ((eventuallyEq_cap (fun s => Real.log s / 2) hx).fderiv_eq.trans h.fderiv)).trans ?_
  show (‖x‖ ^ 2)⁻¹ / 2 * (2 • ⟪x, a⟫) = _
  rw [two_smul]
  ring

theorem christoffel_form (hx : 1 < ‖x‖ ^ 2) (v : EuclideanSpace ℝ (Fin n)) :
    Riemannian.christoffel form x v x = -v := by
  refine (ContinuousLinearMap.IsInvertible.inverse_apply_eq
    (Riemannian.isInvertible_of_pos (form x) (form_pos x))).2 ?_
  ext w
  rw [Riemannian.christoffelLower_eq, fderiv_form hx, fderiv_form hx, fderiv_form hx,
    map_neg, real_inner_self_eq_norm_sq, real_inner_comm x v]
  show _ = -((cap (‖x‖ ^ 2))⁻¹ * ⟪v, w⟫)
  have h : ‖x‖ ^ 2 ≠ 0 := by linarith
  rw [cap_of_le hx.le]
  generalize ‖x‖ ^ 2 = s at h ⊢
  field_simp
  ring

/-- The radial field, which is the gradient of the length, is parallel outside the unit ball. -/
theorem leviCivita_metric (hx : 1 < ‖x‖ ^ 2) (v : TangentSpace (𝓡 n) x) :
    leviCivita (metric n) (fun x => x) x v = 0 := by
  have h (v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => x) x v +
      Riemannian.christoffel form x v x = 0 := by
    simp [christoffel_form hx]
  exact (leviCivita_coordinateMetric _ _ _ (fun x => x) x v).trans (h v)

variable (n) in
/-- The Euclidean metric. -/
def flatMetric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
  coordinateMetric (G := fun _ => innerSL ℝ) contDiff_const (fun _ u v => real_inner_comm v u)
    fun _ _ hu => real_inner_self_pos.2 hu

theorem inner_flatMetric (x u v : EuclideanSpace ℝ (Fin n)) :
    (flatMetric n).inner x u v = ⟪u, v⟫ :=
  congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L u v)
    (coordinateMetric_inner contDiff_const (fun _ u v => real_inner_comm v u)
      (fun _ _ hu => real_inner_self_pos.2 hu) x)

theorem leviCivita_flatMetric (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) : leviCivita (flatMetric n) f x v = fderiv ℝ f x v := by
  refine (leviCivita_coordinateMetric _ _ _ f x v).trans ?_
  rw [christoffel_constForm, add_zero]

end Published3.Links.CappedCylinder
