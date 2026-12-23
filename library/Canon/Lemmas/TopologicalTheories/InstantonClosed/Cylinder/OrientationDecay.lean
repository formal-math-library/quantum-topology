/-
Solutions with the weights of orientation sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightFactor
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm

/-!
# Solutions with the weights of orientation sections

The orientation sections decay at some rate late and grow more slowly than every exponential
early.  At an end with a gap around `g`, to which the operator converges exponentially, a solution
with one weight of the gap has every weight of the gap that its right hand side has.  So with a
gap reaching to the decaying weights late and a gap around `γ` of radius `γ` early, a slightly
growing solution of a right hand side with the weights of orientation sections has them too.

## Main results

* `FarTopology.InstantonClosed.Cylinder.mem_weightedBounded_weightExponent_iff`: the weights.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_le_exp_of_gap_atTop`,
  `FarTopology.InstantonClosed.Cylinder.exists_norm_le_exp_of_gap_atBot`: weights at one end.
* `FarTopology.InstantonClosed.Cylinder.exists_orientation_decay`: the decay.
* `FarTopology.InstantonClosed.Cylinder.exists_orientation_decay_path`: along a moving equation
  that rests at both ends.
-/

open Set Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Bounded after the weight means a bound by the exponential of each rate on its half of the
times. -/
theorem mem_weightedBounded_weightExponent_iff {a b : ℝ} {v : ℝ → H} :
    v ∈ weightedBounded (weightExponent a b) ↔ Continuous v ∧
      (∃ C, ∀ t, t ≤ 0 → ‖v t‖ ≤ C * exp (-a * t)) ∧
        ∃ C, ∀ t, 0 ≤ t → ‖v t‖ ≤ C * exp (-b * t) := by
  have hmul : ∀ t, ‖exp (weightExponent a b t) • v t‖ = exp (weightExponent a b t) * ‖v t‖ :=
    fun t => by rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  have hone : ∀ x : ℝ, exp x * exp (-x) = 1 := fun x => by rw [← exp_add]; simp
  constructor
  · rintro ⟨hv, C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have key : ∀ t c D, |weightExponent a b t - c * t| ≤ D →
        ‖v t‖ ≤ C * exp D * exp (-c * t) := fun t c D h => by
      refine (le_mul_of_one_le_right (norm_nonneg _) (hone (weightExponent a b t)).ge).trans ?_
      rw [← mul_assoc, mul_comm ‖v t‖, ← hmul, mul_assoc C, ← exp_add]
      exact mul_le_mul (hC t) (exp_le_exp.2 (by linarith [(abs_le.1 h).1])) (exp_pos _).le hC0
    exact ⟨hv, ⟨_, fun t ht => key t a _ (abs_weightExponent_sub_le_of_nonpos ht)⟩,
      ⟨_, fun t ht => key t b _ (abs_weightExponent_sub_le_of_nonneg ht)⟩⟩
  · rintro ⟨hv, ⟨C, hC⟩, ⟨D, hD⟩⟩
    refine ⟨hv, max (|C| * exp |a|) (|D| * exp |b|), fun t => ?_⟩
    rw [hmul]
    have key : ∀ c K, ‖v t‖ ≤ K * exp (-c * t) → |weightExponent a b t - c * t| ≤ |c| →
        exp (weightExponent a b t) * ‖v t‖ ≤ |K| * exp |c| := fun c K h h' => by
      refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        (exp_pos _).le)) (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 h').2])) (abs_nonneg K)
    rcases le_total t 0 with ht | ht
    · exact (key a C (hC t ht) (abs_weightExponent_sub_le_of_nonpos ht)).trans (le_max_left _ _)
    · exact (key b D (hD t ht) (abs_weightExponent_sub_le_of_nonneg ht)).trans (le_max_right _ _)

variable {i A : S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H} {f x : ℝ → H}

/-- A bound after multiplication by `exp (g t)`. -/
theorem norm_exp_smul_le {v : H} {g c C t : ℝ} (h : ‖v‖ ≤ C * exp (-c * t)) :
    ‖exp (g * t) • v‖ ≤ |C| * exp (-(c - g) * t) := by
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (exp_pos _).le)) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add]
  ring_nf

/-- The bound before the multiplication by `exp (g t)`. -/
theorem norm_le_of_norm_exp_smul_le {v : H} {g c C t : ℝ}
    (h : ‖exp (g * t) • v‖ ≤ C * exp (-(c - g) * t)) : ‖v‖ ≤ |C| * exp (-c * t) := by
  have h' := norm_exp_smul_le (g := -g) (c := c - g) h
  rw [smul_smul, ← exp_add, show -g * t + g * t = 0 by ring, exp_zero, one_smul] at h'
  simpa using h'

variable {B₀ : H →L[ℝ] H} {g μ κ K s r C D : ℝ}
  (hg : IsEndGap i A (B₀ - g • ContinuousLinearMap.id ℝ H) μ) (hκ : 0 < κ) (hB : Continuous B)
  (hx : IsWeak i A B f x) (hfc : Continuous f) (hxc : Continuous x) (hs : |s - g| < μ)
  (hr : |r - g| < μ)

include hg hκ hB hx hfc hxc hs hr in
/-- **Weights at `∞`.**  A solution with a weight of the gap has the one of its right hand side. -/
theorem exists_norm_le_exp_of_gap_atTop (hK : ∀ t, 0 ≤ t → ‖B t - B₀‖ ≤ K * exp (-κ * t))
    (hxs : ∀ t, 0 ≤ t → ‖x t‖ ≤ C * exp (-s * t))
    (hfr : ∀ t, 0 ≤ t → ‖f t‖ ≤ D * exp (-r * t)) :
    ∃ C', ∀ t, 0 ≤ t → ‖x t‖ ≤ C' * exp (-r * t) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hxs 0 le_rfl)
  rcases le_total r s with h | h
  · exact ⟨C, fun t ht => (hxs t ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hC)⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun y => g * y) g t := fun t => by
    simpa using (hasDerivAt_id t).const_mul g
  have key : ∀ n : ℕ, ∃ C', ∀ t, 0 ≤ t → ‖x t‖ ≤ C' * exp (-min r (s + n * κ) * t) := fun n => by
    induction n with
    | zero => exact ⟨C, by simpa [min_eq_right h] using hxs⟩
    | succ n ih =>
      obtain ⟨C₁, hC₁⟩ := ih
      set q := min r (s + n * κ) with hq
      set p := min r (s + (n + 1 : ℕ) * κ) with hp
      have hn : (0 : ℝ) ≤ n * κ := by positivity
      have hsq : s ≤ q := le_min h (by linarith)
      have hqp : q ≤ p := min_le_min le_rfl (by push_cast; linarith)
      have hpr : p ≤ r := min_le_left _ _
      have hpq : p ≤ q + κ := by
        rw [hq, hp, ← min_add_add_right]
        exact min_le_min (le_add_of_nonneg_right hκ.le) (by push_cast; linarith)
      have hs' := abs_lt.1 hs
      have hr' := abs_lt.1 hr
      obtain ⟨C₂, hC₂⟩ := hg.exists_norm_le_exp_atTop (a := -(q - g)) (b := -(p - g))
        (B := fun t => B t - g • ContinuousLinearMap.id ℝ H) (C := max |C₁| |D|)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
        (by linarith : -(q - g) - -(p - g) ≤ κ) (by fun_prop)
        (fun t ht => by rw [sub_sub_sub_cancel_right]; exact hK t ht) (hx.expSmul hd)
        (by fun_prop) (by fun_prop)
        (fun t ht => (norm_exp_smul_le (hC₁ t ht)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
        (fun t ht => by
          refine (norm_exp_smul_le (hfr t ht)).trans (mul_le_mul (le_max_right _ _)
            (exp_le_exp.2 ?_) (exp_pos _).le ((abs_nonneg C₁).trans (le_max_left _ _)))
          nlinarith)
      exact ⟨|C₂|, fun t ht => norm_le_of_norm_exp_smul_le (g := g) (hC₂ t ht)⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((r - s) / κ)
  rw [div_le_iff₀ hκ] at hn
  simpa [min_eq_left (show r ≤ s + n * κ by linarith)] using key n

include hg hκ hB hx hfc hxc hs hr in
/-- **Weights at `-∞`.**  A solution with a weight of the gap has the one of its right hand
side. -/
theorem exists_norm_le_exp_of_gap_atBot (hK : ∀ t, t ≤ 0 → ‖B t - B₀‖ ≤ K * exp (κ * t))
    (hxs : ∀ t, t ≤ 0 → ‖x t‖ ≤ C * exp (-s * t))
    (hfr : ∀ t, t ≤ 0 → ‖f t‖ ≤ D * exp (-r * t)) :
    ∃ C', ∀ t, t ≤ 0 → ‖x t‖ ≤ C' * exp (-r * t) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hxs 0 le_rfl)
  rcases le_total s r with h | h
  · exact ⟨C, fun t ht => (hxs t ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hC)⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun y => g * y) g t := fun t => by
    simpa using (hasDerivAt_id t).const_mul g
  have key : ∀ n : ℕ, ∃ C', ∀ t, t ≤ 0 → ‖x t‖ ≤ C' * exp (-max r (s - n * κ) * t) := fun n => by
    induction n with
    | zero => exact ⟨C, by simpa [max_eq_right h] using hxs⟩
    | succ n ih =>
      obtain ⟨C₁, hC₁⟩ := ih
      set q := max r (s - n * κ) with hq
      set p := max r (s - (n + 1 : ℕ) * κ) with hp
      have hn : (0 : ℝ) ≤ n * κ := by positivity
      have hsq : q ≤ s := max_le h (by linarith)
      have hqp : p ≤ q := max_le_max le_rfl (by push_cast; linarith)
      have hpr : r ≤ p := le_max_left _ _
      have hpq : q ≤ p + κ := by
        rw [hq, hp, ← max_add_add_right]
        exact max_le_max (le_add_of_nonneg_right hκ.le) (by push_cast; linarith)
      have hs' := abs_lt.1 hs
      have hr' := abs_lt.1 hr
      obtain ⟨C₂, hC₂⟩ := hg.exists_norm_le_exp_atBot (a := q - g) (b := p - g)
        (B := fun t => B t - g • ContinuousLinearMap.id ℝ H) (C := max |C₁| |D|)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
        (by linarith : q - g - (p - g) ≤ κ) (by fun_prop)
        (fun t ht => by rw [sub_sub_sub_cancel_right]; exact hK t ht) (hx.expSmul hd)
        (by fun_prop) (by fun_prop)
        (fun t ht => (norm_exp_smul_le (hC₁ t ht)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
        (fun t ht => by
          refine (norm_exp_smul_le (hfr t ht)).trans (mul_le_mul (le_max_right _ _)
            (exp_le_exp.2 ?_) (exp_pos _).le ((abs_nonneg C₁).trans (le_max_left _ _)))
          nlinarith)
      exact ⟨|C₂|, fun t ht => norm_le_of_norm_exp_smul_le (g := g) (hC₂ t ht)⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((s - r) / κ)
  rw [div_le_iff₀ hκ] at hn
  simpa [max_eq_left (show s - n * κ ≤ r by linarith)] using key n

section Path

omit hg hs hr hx hfc hxc hκ hB in
/-- A continuous path that agrees outside a compact interval with one bounded by an exponential is
bounded by it. -/
theorem exists_norm_le_exp_of_eqOn {v w : ℝ → H} (hv : Continuous v) {T : Set ℝ} {p q : ℝ}
    (h : ∀ t ∈ T, t ∉ Icc p q → v t = w t) (hw : ∀ t ∈ T, ‖w t‖ ≤ D * exp (-r * t)) :
    ∃ D', ∀ t ∈ T, ‖v t‖ ≤ D' * exp (-r * t) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
    (f := fun t => exp (r * t) • v t) (by fun_prop)
  refine ⟨max D R, fun t ht => ?_⟩
  by_cases hpq : t ∈ Icc p q
  · have h' := hR t hpq
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv,
      ← exp_neg, ← neg_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  · rw [h t ht hpq]
    exact (hw t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)

variable {A : ℝ → S →ₗ[ℝ] H} {A₀ : S →ₗ[ℝ] H} {a : ℝ}
  (hg' : IsEndGap i A₀ (B₀ - g • ContinuousLinearMap.id ℝ H) μ)

omit hg hx in
include hg' hκ hB hfc hxc hs hr in
/-- **Weights at `∞` of a moving equation** that rests late. -/
theorem exists_norm_le_exp_path_atTop (hA : ∀ t, a ≤ t → A t = A₀) (hx : IsWeakPath i A B f x)
    (hK : ∀ t, 0 ≤ t → ‖B t - B₀‖ ≤ K * exp (-κ * t))
    (hxs : ∀ t, 0 ≤ t → ‖x t‖ ≤ C * exp (-s * t))
    (hfr : ∀ t, 0 ≤ t → ‖f t‖ ≤ D * exp (-r * t)) :
    ∃ C', ∀ t, 0 ≤ t → ‖x t‖ ≤ C' * exp (-r * t) := by
  obtain ⟨_, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, -, hd0⟩ := hstep a
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hcut : IsWeak i A₀ B (fun t => χ t • f t + d t • x t) fun t => χ t • x t :=
    (hx.timeSmul hχ).congr_operator fun t => (le_total t a).imp
      (fun h => by simp [hχ0 t h]) fun h => (hA t h).symm
  have hout : ∀ t ∈ Ici (0 : ℝ), t ∉ Icc 0 (a + 1) → χ t = 1 ∧ d t = 0 := fun t h0 ht => by
    have h1 : a + 1 < t := not_le.1 fun h => ht ⟨h0, h⟩
    exact ⟨hχ1 t h1.le, hd0 t (.inr h1)⟩
  obtain ⟨D', hD'⟩ := exists_norm_le_exp_of_eqOn (v := fun t => χ t • f t + d t • x t) (w := f)
    (T := Ici 0) (p := 0) (q := a + 1) (by fun_prop) (fun t h0 ht => by simp [hout t h0 ht]) hfr
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_of_gap_atTop hg' hκ hB hcut (by fun_prop) (by fun_prop)
    hs hr hK (C := C) (fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 t).2).trans (hxs t ht)) hD'
  exact exists_norm_le_exp_of_eqOn hxc (T := Ici 0) (p := 0) (q := a + 1)
    (w := fun t => χ t • x t)
    (fun t h0 ht => by simp [hout t h0 ht]) hC'

omit hg hx in
include hg' hκ hB hfc hxc hs hr in
/-- **Weights at `-∞` of a moving equation** that rests early. -/
theorem exists_norm_le_exp_path_atBot (hA : ∀ t, t ≤ a → A t = A₀) (hx : IsWeakPath i A B f x)
    (hK : ∀ t, t ≤ 0 → ‖B t - B₀‖ ≤ K * exp (κ * t))
    (hxs : ∀ t, t ≤ 0 → ‖x t‖ ≤ C * exp (-s * t))
    (hfr : ∀ t, t ≤ 0 → ‖f t‖ ≤ D * exp (-r * t)) :
    ∃ C', ∀ t, t ≤ 0 → ‖x t‖ ≤ C' * exp (-r * t) := by
  obtain ⟨_, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, -, hd0⟩ := hstep (a - 1)
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hcut : IsWeak i A₀ B (fun t => (1 - χ t) • f t + (-d t) • x t) fun t => (1 - χ t) • x t :=
    (hx.timeSmul fun t => by simpa using (hχ t).const_sub 1).congr_operator fun t =>
      (le_total a t).imp (fun h => by simp [hχ1 t (by linarith)]) fun h => (hA t h).symm
  have hout : ∀ t ∈ Iic (0 : ℝ), t ∉ Icc (a - 1) 0 → χ t = 0 ∧ d t = 0 := fun t h0 ht => by
    have h1 : t < a - 1 := not_le.1 fun h => ht ⟨h, h0⟩
    exact ⟨hχ0 t h1.le, hd0 t (.inl h1)⟩
  obtain ⟨D', hD'⟩ := exists_norm_le_exp_of_eqOn
    (v := fun t => (1 - χ t) • f t + (-d t) • x t) (w := f) (T := Iic 0) (p := a - 1) (q := 0)
    (by fun_prop)
    (fun t h0 ht => by simp [hout t h0 ht]) hfr
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_of_gap_atBot hg' hκ hB hcut (by fun_prop) (by fun_prop)
    hs hr hK (C := C) (fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hχ01 t).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ01 t).1])).trans (hxs t ht)) hD'
  exact exists_norm_le_exp_of_eqOn hxc (T := Iic 0) (p := a - 1) (q := 0)
    (w := fun t => (1 - χ t) • x t)
    (fun t h0 ht => by simp [hout t h0 ht]) hC'

omit hg hs hr hx hfc hxc hg' in
include hκ hB in
/-- **Decay of orientation sections along a moving equation** that rests at both ends. -/
theorem exists_orientation_decay_path {Ap Am : S →ₗ[ℝ] H} {Bp Bm : H →L[ℝ] H} {gp μp γ d b : ℝ}
    (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am) (hx : IsWeakPath i A B f x)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))
    (hp : IsEndGap i Ap (Bp - gp • ContinuousLinearMap.id ℝ H) μp)
    (hm : IsEndGap i Am (Bm - γ • ContinuousLinearMap.id ℝ H) γ)
    (hgp : gp ≤ μp ∧ -μp < gp) (hd : d ∈ Ioo 0 (2 * γ)) (hb : |b - gp| < μp)
    (hxw : x ∈ weightedBounded (weightExponent d b)) {r : ℝ} (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') := by
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hxw
  have hCm0 : 0 ≤ Cm := by simpa using (norm_nonneg _).trans (hCm 0 le_rfl)
  obtain ⟨hfc, -, ⟨Dp, hDp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 (hf 1 one_pos)
  set q := min r ((μp + gp) / 2) with hq
  have hq0 : 0 < q := lt_min hr (by linarith [hgp.2])
  have hqr : q ≤ r := min_le_left _ _
  have hqp : q ≤ (μp + gp) / 2 := min_le_right _ _
  obtain ⟨Cp', hCp'⟩ := exists_norm_le_exp_path_atTop hκ hB hfc hxc hb
    (abs_lt.2 ⟨by linarith [hgp.1], by linarith [hgp.2]⟩) hp hAp hx hKp hCp (D := |Dp|)
    (fun t ht => (hDp t ht).trans (mul_le_mul (le_abs_self Dp)
      (exp_le_exp.2 (by nlinarith : -r * t ≤ -q * t)) (exp_pos _).le (abs_nonneg Dp)))
  refine ⟨q, hq0, fun η hη => mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ?_, ⟨Cp', hCp'⟩⟩⟩
  rcases le_or_gt d η with hdη | hdη
  · exact ⟨Cm, fun t ht => (hCm t ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hCm0)⟩
  obtain ⟨-, ⟨Dη, hDη⟩, -⟩ := mem_weightedBounded_weightExponent_iff.1 (hf η hη)
  exact exists_norm_le_exp_path_atBot hκ hB hfc hxc
    (abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩)
    (abs_lt.2 ⟨by linarith, by linarith [hd.2]⟩) hm hAm hx hKm hCm hDη

end Path

omit hg hs hr in
include hκ hB hx in
/-- **Decay of orientation sections.**  When the late gap reaches to the decaying weights and the
early one is `(0, 2 γ)`, a solution with weights in them has the weights of the orientation
sections when its right hand side has them. -/
theorem exists_orientation_decay {Bp Bm : H →L[ℝ] H} {gp μp γ d b : ℝ}
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))
    (hp : IsEndGap i A (Bp - gp • ContinuousLinearMap.id ℝ H) μp)
    (hm : IsEndGap i A (Bm - γ • ContinuousLinearMap.id ℝ H) γ)
    (hgp : gp ≤ μp ∧ -μp < gp) (hd : d ∈ Ioo 0 (2 * γ)) (hb : |b - gp| < μp)
    (hxw : x ∈ weightedBounded (weightExponent d b)) {r : ℝ} (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') :=
  exists_orientation_decay_path (A := fun _ => A) (a := 0) hκ hB (fun _ _ => rfl) (fun _ _ => rfl)
    hx hKp hKm hp hm hgp hd hb hxw hr hf

end FarTopology.InstantonClosed.Cylinder
