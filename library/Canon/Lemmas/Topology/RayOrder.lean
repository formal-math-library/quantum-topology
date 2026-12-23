/-
Maps of the plane which permute finitely many rays.
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.HoleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.WellFounded

/-!
# Rays and orientation

A map of the plane which preserves orientation at the origin and permutes finitely many rays from
there keeps their cyclic order.  So it keeps each of them if it keeps one.

## Main results

* `Circle.eq_of_lift`: lifts of maps of degree one which permute finitely many points.
* `IsOrientationPreservingAt.eq_of_rays`: maps of the plane.
-/

open Set Metric

/-- An increasing map of a finite set of real numbers to itself is the identity. -/
theorem StrictMonoOn.eqOn_id_of_finite {f : ℝ → ℝ} {s : Set ℝ} (hs : s.Finite)
    (hf : StrictMonoOn f s) (hm : MapsTo f s s) : EqOn f id s := fun x hx => by
  have := hs.to_subtype
  have h : StrictMono (hm.restrict f s s) := fun y z hyz => hf y.2 z.2 hyz
  exact congrArg Subtype.val (le_antisymm (h.apply_le (x := ⟨x, hx⟩)) h.le_apply)

/-- **Lifts of maps of degree one.**  Let a map of the circle of degree one keep a point of a finite
set and carry exactly one point to each point of a set with as many points.  Then it keeps them
all. -/
theorem Circle.eq_of_lift {W : Set Circle} (hW : W.Finite) {σ : Circle → Circle}
    (hσ : MapsTo σ W W) {F : ℝ → ℝ} (hF : Continuous F) (h0 : F 0 = 0)
    (h1 : F (2 * Real.pi) = 2 * Real.pi) {w₀ : Circle} (hw₀ : w₀ ∈ W)
    (h : ∀ w ∈ W, ∀ t, w₀ * Circle.exp (F t) = σ w ↔ w₀ * Circle.exp t = w) {w : Circle}
    (hw : w ∈ W) : σ w = w := by
  have hpi := Real.two_pi_pos
  have hinj : ∀ s ∈ Ico 0 (2 * Real.pi), ∀ t ∈ Ico 0 (2 * Real.pi),
      w₀ * Circle.exp s = w₀ * Circle.exp t → s = t := fun s hs t ht e =>
    Circle.exp_injOn_Ico (sub_zero (2 * Real.pi)).le hs ht (mul_left_cancel e)
  have hσ₀ : σ w₀ = w₀ := by
    have := (h w₀ hw₀ 0).2 (by simp)
    rw [h0, Circle.exp_zero, mul_one] at this
    exact this.symm
  -- the lift keeps the open interval of one turn
  have hne : ∀ t ∈ Ioo 0 (2 * Real.pi), F t ≠ 0 ∧ F t ≠ 2 * Real.pi := by
    have key : ∀ t ∈ Ioo 0 (2 * Real.pi), Circle.exp (F t) ≠ 1 := fun t ht e => by
      have := (h w₀ hw₀ t).1 (by rw [e, mul_one, hσ₀])
      exact ht.1.ne' (hinj t ⟨ht.1.le, ht.2⟩ 0 ⟨le_rfl, hpi⟩
        (by rw [this, Circle.exp_zero, mul_one]))
    exact fun t ht => ⟨fun e => key t ht (by rw [e, Circle.exp_zero]),
      fun e => key t ht (by rw [e, Circle.exp_two_pi])⟩
  have hmem : ∀ t ∈ Ioo 0 (2 * Real.pi), F t ∈ Ioo 0 (2 * Real.pi) := fun t ht => by
    refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.2.le hF.continuousOn
        ⟨hle, hpi.le.trans_eq h1.symm⟩
      exact (hne s ⟨ht.1.trans_le hs.1, hs.2.lt_of_ne fun e =>
        hpi.ne' (by rw [← h1, ← e, hs0])⟩).1 hs0
    · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1.le hF.continuousOn
        ⟨h0.trans_le hpi.le, hle⟩
      exact (hne s ⟨hs.1.lt_of_ne fun e => hpi.ne (by rw [← h0, e, hs0]),
        hs.2.trans_lt ht.2⟩).2 hs0
  -- it increases on the angles of the points
  let Θ : Set ℝ := {t ∈ Ico 0 (2 * Real.pi) | w₀ * Circle.exp t ∈ W}
  have hΘ : Θ.Finite := Finite.of_finite_image (f := fun t => w₀ * Circle.exp t)
    (hW.subset (image_subset_iff.2 fun t ht => ht.2)) fun s hs t ht => hinj s hs.1 t ht.1
  have hm : MapsTo F Θ Θ := fun t ht => by
    refine ⟨?_, ?_⟩
    · rcases ht.1.1.eq_or_lt with e | hlt
      · rw [← e, h0]
        exact ⟨le_rfl, hpi⟩
      · exact Ioo_subset_Ico_self (hmem t ⟨hlt, ht.1.2⟩)
    · rw [(h _ ht.2 t).2 rfl]
      exact hσ ht.2
  have hmono : StrictMonoOn F Θ := fun s hs t ht hst => by
    have ht' := hmem t ⟨hs.1.1.trans_lt hst, ht.1.2⟩
    by_contra hle
    obtain ⟨u, hu, hut⟩ := intermediate_value_Icc hs.1.1 hF.continuousOn
      ⟨h0.trans_le ht'.1.le, not_lt.1 hle⟩
    have := (h _ ht.2 u).1 (hut ▸ (h _ ht.2 t).2 rfl)
    linarith [hinj u ⟨hu.1, hu.2.trans_lt hs.1.2⟩ t ht.1 this, hu.2]
  obtain ⟨t, ht, hwt⟩ := Circle.periodic_exp.exists_mem_Ico₀ hpi (w₀⁻¹ * w : Circle).1.arg
  rw [Circle.exp_arg] at hwt
  have hwt' : w₀ * Circle.exp t = w := by rw [← hwt, mul_inv_cancel_left]
  rw [← (h w hw t).2 hwt', hmono.eqOn_id_of_finite hΘ hm ⟨ht, hwt' ▸ hw⟩]
  exact hwt'

/-- **Rays and orientation.**  Let a map of the plane preserve orientation at the origin and permute
finitely many rays from there.  If it keeps one of them, then it keeps them all. -/
theorem IsOrientationPreservingAt.eq_of_rays {g : ℂ → ℂ} (ho : IsOrientationPreservingAt g 0)
    (h0 : g 0 = 0) {W : Set Circle} (hW : W.Finite) {σ : Circle → Circle} (hσ : MapsTo σ W W)
    {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ w ∈ W, ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → (g z = ‖g z‖ * σ w ↔ z = ‖z‖ * w)) {w₀ : Circle}
    (hw₀ : w₀ ∈ W) (h₀ : σ w₀ = w₀) {w : Circle} (hw : w ∈ W) : σ w = w := by
  obtain ⟨ε, hε, hlog⟩ := FurtherNotions.LegoGraph.exists_hasLogOn_div ho
  obtain ⟨r, hr, hrm⟩ := exists_between (lt_min hε hδ)
  obtain ⟨l, hl, hle⟩ := hlog r ⟨hr, hrm.trans_le (min_le_left _ _)⟩
  -- a point which runs once around the origin
  let c : ℝ → ℂ := fun t => r * ((w₀ * Circle.exp t : Circle) : ℂ)
  have hcn : ∀ t, ‖c t‖ = r := fun t => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hcc : Continuous c := by fun_prop
  have hcs : ∀ t, c t ∈ sphere (0 : ℂ) r := fun t => mem_sphere_zero_iff_norm.2 (hcn t)
  have hlc : Continuous fun t => l (c t) := hl.comp_continuous hcc hcs
  have hdiv : ∀ t, g (c t) = Complex.exp (l (c t)) * c t := fun t => by
    have : (g (c t) - g 0) / c t = Complex.exp (l (c t)) := hle _ (hcs t)
    rwa [h0, sub_zero, div_eq_iff (norm_pos_iff.1 (hcn t ▸ hr))] at this
  have hgn : ∀ t, (‖g (c t)‖ : ℂ) ≠ 0 := fun t => by
    rw [hdiv, norm_mul, hcn, Complex.ofReal_ne_zero]
    exact mul_ne_zero (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) hr.ne'
  -- the angle of its image
  have hgc : ∀ t, g (c t) = ‖g (c t)‖ * ((w₀ * Circle.exp (t + (l (c t)).im) : Circle) : ℂ) := by
    intro t
    rw [hdiv, norm_mul, Complex.norm_exp, hcn]
    conv_lhs => rw [← Complex.re_add_im (l (c t)), Complex.exp_add]
    simp only [c, Circle.coe_mul, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have key : ∀ v ∈ W, ∀ t, w₀ * Circle.exp (t + (l (c t)).im) = σ v ↔ w₀ * Circle.exp t = v := by
    intro v hv t
    have := hg v hv (c t) (hcn t ▸ hr) (hcn t ▸ hrm.trans_le (min_le_right _ _))
    rw [hcn] at this
    rw [← Circle.coe_inj, ← Circle.coe_inj (x := w₀ * Circle.exp t),
      ← mul_right_inj' (hgn t), ← hgc, this]
    exact mul_right_inj' (Complex.ofReal_ne_zero.2 hr.ne')
  have h₁ : Circle.exp (l (c 0)).im = 1 := by
    have := (key w₀ hw₀ 0).2 (by simp)
    rwa [h₀, zero_add, mul_eq_left] at this
  refine Circle.eq_of_lift hW hσ (F := fun t => t + (l (c t)).im - (l (c 0)).im)
    ((continuous_id.add (Complex.continuous_im.comp hlc)).sub continuous_const) (by simp) ?_ hw₀
    (fun v hv t => ?_) hw
  · have : c (2 * Real.pi) = c 0 := by simp [c]
    simp [this]
  · rw [← key v hv t, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h₁, inv_one, mul_one]
