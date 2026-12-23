/-
Moving equations on paths with the weights of the sections of the orientations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense

/-!
# Moving equations with the weights of orientation sections

An equation `v' + A(t) v + B(t) v = f` whose first order part rests outside a window and whose
term of order zero converges exponentially has, at either end, the theory of an equation that does
not move: cut off at the window, its solutions solve that one, and a right hand side is corrected
there to one with a stronger weight.  So ends with gaps of weights beside zero and Green operators
on windows of time make it Fredholm on the slow paths, and a moving equation which every bounded
right hand side solves is onto the paths with the weights of the sections of the orientations.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsEndGap.exists_correction_path`: the correction.
* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_slow_path`,
  `FarTopology.InstantonClosed.Cylinder.exists_slowComplement_path`: the slow paths.
* `FarTopology.InstantonClosed.Cylinder.exists_decay_slow_path`: their decay.
* `FarTopology.InstantonClosed.Cylinder.exists_orientation_solution_path`: the right hand sides,
  `FarTopology.InstantonClosed.Cylinder.exists_orientation_solution_column`: with a column.
* `FarTopology.InstantonClosed.Cylinder.exists_sections_decay_path`: homogeneous solutions decay,
  `FarTopology.InstantonClosed.Cylinder.exists_sections_decay_path_of_decay`: with a decaying right
  hand side.
* `FarTopology.InstantonClosed.Cylinder.exists_decay_path`: bounded solutions decay.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}
  {f x : ℝ → H}

/-- An exponential weight moves the term of order zero by the derivative of its exponent. -/
theorem IsWeakPath.expSmul {φ d : ℝ → ℝ} (h : IsWeakPath i A B f x)
    (hφ : ∀ t, HasDerivAt φ (d t) t) :
    IsWeakPath i A (fun t => B t - d t • ContinuousLinearMap.id ℝ H)
      (fun t => exp (φ t) • f t) (fun t => exp (φ t) • x t) := by
  convert (h.timeSmul fun t => (hφ t).exp).change fun t => B t - d t • ContinuousLinearMap.id ℝ H
    using 1
  funext t
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  module

/-- An equation after an exponential weight is one before it. -/
theorem IsWeakPath.of_expSmul {φ d : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t)
    (h : IsWeakPath i A (fun t => B t - d t • ContinuousLinearMap.id ℝ H)
      (fun t => exp (φ t) • f t) (fun t => exp (φ t) • x t)) :
    IsWeakPath i A B f x := by
  convert h.expSmul (φ := fun t => -φ t) (d := fun t => -d t) fun t => (hφ t).neg using 1
  · funext t
    module
  all_goals
    funext t
    rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]

/-- A gap around zero holds gaps beside zero. -/
theorem IsEndGap.beside {A₀ : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {μ γ : ℝ} (h : IsEndGap i A₀ B₀ μ)
    (hγ : 0 < γ) (hle : 2 * γ ≤ μ) :
    IsEndGap i A₀ (B₀ - γ • ContinuousLinearMap.id ℝ H) γ := by
  have hsh : ∀ τ : ℝ, |τ| < γ → |τ - γ| < μ := fun τ hτ => by
    rw [abs_lt] at hτ ⊢
    constructor <;> linarith
  have heq : ∀ τ : ℝ, B₀ - γ • ContinuousLinearMap.id ℝ H + τ • ContinuousLinearMap.id ℝ H =
      B₀ + (τ - γ) • ContinuousLinearMap.id ℝ H := fun τ => by module
  refine ⟨hγ, fun τ hτ => ?_, fun τ σ hτ hσ g k v w hv hw hgk t => ?_⟩
  · rw [heq]
    exact h.exists_end _ (hsh τ hτ)
  · rw [heq] at hv hw
    have h' := h.eq_exp_smul _ _ (hsh τ hτ) (hsh σ hσ) g k v w hv hw
    simp only [show τ - γ - (σ - γ) = τ - σ by ring] at h'
    exact h' hgk t

/-- A right hand side on a set of times where the first order part rests, with a weight in the
gap, is solved there up to a remainder with the weight of the centre of the gap. -/
theorem IsEndGap.exists_correction_path {A₀ : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {g μ η : ℝ}
    (hg : IsEndGap i A₀ (B₀ - g • ContinuousLinearMap.id ℝ H) μ) (hη : |η - g| < μ) {T : Set ℝ}
    (hA : ∀ t ∈ T, A t = A₀) {χ d q : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (d t) t) (hd : Continuous d)
    (hχ1 : ∀ t, |χ t| ≤ 1) (hqc : Continuous q) (hqT : ∀ t, q t ≠ 0 → t ∈ T)
    (hq1 : ∀ t, |q t| ≤ 1) (hqχ : ∀ t, χ t * q t = q t)
    (hT : ∀ t, t ∉ T → χ t = 0 ∧ d t = 0) {D K C : ℝ}
    (hD : ∀ t, |d t| * exp (-(η - g) * t) ≤ D)
    (hK : ∀ t ∈ T, exp (-(η - g) * t) * ‖B t - B₀‖ ≤ K) (hB : Continuous B) (hf : Continuous f)
    (hfC : ∀ t ∈ T, ‖f t‖ ≤ C * exp (-η * t)) :
    ∃ (x h : ℝ → H) (C' : ℝ), Continuous x ∧ Continuous h ∧ IsWeakPath i A B h x ∧
      (∀ t, t ∉ T → x t = 0) ∧ (∀ t, ‖x t‖ ≤ C' * exp (-η * t)) ∧
        ∀ t, ‖h t - q t • f t‖ ≤ C' * exp (-g * t) := by
  have hnorm : ∀ (s t : ℝ) (v : H), ‖exp (s * t) • v‖ = exp (s * t) * ‖v‖ := fun s t v => by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  have hexp : ∀ s t u : ℝ, exp (s * t) * exp (u * t) = exp ((s + u) * t) := fun s t u => by
    rw [← exp_add, add_mul]
  obtain ⟨u, r, C', huc, hrc, hu, hu0, hr, huw⟩ := hg.exists_correction (a := η - g) (T := T)
    (B := fun t => B t - g • ContinuousLinearMap.id ℝ H) (f := fun t => exp (g * t) • f t)
    (C := C) hη hχ hd hχ1 hqc hqT hq1 hqχ hT hD
    (fun t ht => by rw [sub_sub_sub_cancel_right]; exact hK t ht) (by fun_prop) (by fun_prop)
    fun t ht => by
      rw [smul_smul, hexp, sub_add_cancel, hnorm]
      refine (mul_le_mul_of_nonneg_left (hfC t ht) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, hexp, add_neg_cancel, zero_mul, exp_zero, mul_one]
  have hcancel : ∀ (t : ℝ) (v : H), exp (g * t) • exp (-g * t) • v = v := fun t v => by
    rw [smul_smul, hexp, add_neg_cancel, zero_mul, exp_zero, one_smul]
  refine ⟨fun t => exp (-g * t) • u t, fun t => q t • f t + exp (-g * t) • r t, C', by fun_prop,
    by fun_prop, IsWeakPath.congr_operator (A' := fun _ => A₀) ?_ fun t => ?_,
    fun t ht => by simp [hu0 t ht], fun t => ?_, fun t => ?_⟩
  · refine IsWeak.of_expSmul (φ := fun t => g * t) (d := fun _ => g)
      (fun t => by simpa using (hasDerivAt_id t).const_mul g) ?_
    convert huw using 1
    · funext t
      rw [smul_add, hcancel, smul_comm]
    · funext t
      rw [hcancel]
  · by_cases ht : t ∈ T
    · exact .inr (hA t ht)
    · exact .inl (by simp [hu0 t ht])
  · have h := hu t
    rw [hnorm] at h
    calc ‖exp (-g * t) • u t‖ = exp (-η * t) * (exp ((η - g) * t) * ‖u t‖) := by
          rw [hnorm, ← mul_assoc, hexp, show -η + (η - g) = -g by ring]
      _ ≤ exp (-η * t) * C' := mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = C' * exp (-η * t) := mul_comm _ _
  · rw [add_sub_cancel_left, hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr t) (exp_pos _).le

variable {Ap Am : S →ₗ[ℝ] H} {Bp Bm : H →L[ℝ] H} {a κ K : ℝ} {g μ η C : ℝ}

/-- A right hand side with a weight late is corrected late to one with the weight of the centre
of the gap. -/
theorem exists_correction_atTop (hA : ∀ t, a ≤ t → A t = Ap)
    (hg : IsEndGap i Ap (Bp - g • ContinuousLinearMap.id ℝ H) μ) (hη : |η - g| < μ)
    (hκ : g - η ≤ κ) (hB : Continuous B) (hK : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
    (hf : Continuous f) (hfC : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * exp (-η * t)) :
    ∃ (x h : ℝ → H) (C' : ℝ), Continuous x ∧ Continuous h ∧ IsWeakPath i A B h x ∧
      (∀ t, t ≤ 0 → x t = 0) ∧ (∀ t, ‖x t‖ ≤ C' * exp (-η * t)) ∧
        (∀ t, t ≤ 0 → ‖h t‖ ≤ C' * exp (-g * t)) ∧
          ∀ t, 0 ≤ t → ‖f t - h t‖ ≤ C' * exp (-g * t) := by
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0 le_rfl)
  set c := |a| + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨_, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, -, hd0⟩ := hstep c
  set q : ℝ → ℝ := fun t => max 0 (min 1 (t - (c + 1))) with hqdef
  have hq0 : ∀ t, t ≤ c + 1 → q t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hq1' : ∀ t, c + 2 ≤ t → q t = 1 := fun t ht => by
    simp only [hqdef, min_eq_left (by linarith : (1 : ℝ) ≤ t - (c + 1)), max_eq_right zero_le_one]
  obtain ⟨D, hD⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |d t| * exp (-(η - g) * t)) (by fun_prop) (p := c) (q := c + 1)
    (fun t ht => by simp [hd0 t ht])
  obtain ⟨x, h, C₁, hxc, hhc, hw, hx0, hx, hh⟩ := hg.exists_correction_path (A := A) (f := f) hη
    (T := Ici c) (fun t (ht : c ≤ t) => hA t (by linarith [le_abs_self a])) hχ hd
    (fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩) (q := q) (by fun_prop)
    (fun t ht => show c ≤ t from le_of_not_gt fun h => ht (hq0 t (by linarith)))
    (fun t => abs_le.2 ⟨by linarith [le_max_left (0 : ℝ) (min 1 (t - (c + 1)))],
      max_le zero_le_one (min_le_left _ _)⟩)
    (fun t => by
      rcases le_or_gt t (c + 1) with h | h
      · rw [hq0 t h, mul_zero]
      · rw [hχ1 t h.le, one_mul])
    (fun t (ht : ¬c ≤ t) => ⟨hχ0 t (not_le.1 ht).le, hd0 t (.inl (not_le.1 ht))⟩)
    (fun t => (le_abs_self _).trans (hD t)) (K := K)
    (fun t (ht : c ≤ t) => by
      have ht0 : 0 ≤ t := hc0.le.trans ht
      refine (mul_le_mul_of_nonneg_left (hK t ht0) (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right hK0 (exp_le_one_iff.2 (by nlinarith)))
    hB hf fun t (ht : c ≤ t) => hfC t (hc0.le.trans ht)
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_exp_of_eqOn (r := g) (D := 0)
    (v := fun t => (1 - q t) • f t) (w := 0) (T := Ici 0) (p := 0) (q := c + 2) (by fun_prop)
    (fun t (ht : 0 ≤ t) ht' => by
      rw [hq1' t (not_le.1 fun h => ht' ⟨ht, h⟩).le, sub_self, zero_smul, Pi.zero_apply])
    (fun t _ => by simp)
  refine ⟨x, h, C₁ + |C₂|, hxc, hhc, hw, fun t ht => hx0 t (not_le.2 (ht.trans_lt hc0)),
    fun t => (hx t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (exp_pos _).le), fun t ht => ?_, fun t ht => ?_⟩
  · have h' := hh t
    rw [hq0 t (by linarith), zero_smul, sub_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (exp_pos _).le)
  · rw [show f t - h t = (1 - q t) • f t - (h t - q t • f t) by module, add_mul, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add ((hC₂ t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)) (hh t))

/-- A right hand side with a weight early is corrected early to one with the weight of the centre
of the gap. -/
theorem exists_correction_atBot (hA : ∀ t, t ≤ a → A t = Am)
    (hg : IsEndGap i Am (Bm - g • ContinuousLinearMap.id ℝ H) μ) (hη : |η - g| < μ)
    (hκ : η - g ≤ κ) (hB : Continuous B) (hK : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))
    (hf : Continuous f) (hfC : ∀ t, t ≤ 0 → ‖f t‖ ≤ C * exp (-η * t)) :
    ∃ (x h : ℝ → H) (C' : ℝ), Continuous x ∧ Continuous h ∧ IsWeakPath i A B h x ∧
      (∀ t, 0 ≤ t → x t = 0) ∧ (∀ t, ‖x t‖ ≤ C' * exp (-η * t)) ∧
        (∀ t, 0 ≤ t → ‖h t‖ ≤ C' * exp (-g * t)) ∧
          ∀ t, t ≤ 0 → ‖f t - h t‖ ≤ C' * exp (-g * t) := by
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0 le_rfl)
  set c := |a| + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨_, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, -, hd0⟩ := hstep (-c - 1)
  set q : ℝ → ℝ := fun t => max 0 (min 1 (-t - (c + 1))) with hqdef
  have hq0 : ∀ t, -c - 1 ≤ t → q t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hq1' : ∀ t, t ≤ -c - 2 → q t = 1 := fun t ht => by
    simp only [hqdef, min_eq_left (by linarith : (1 : ℝ) ≤ -t - (c + 1)), max_eq_right zero_le_one]
  obtain ⟨D, hD⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |d t| * exp (-(η - g) * t)) (by fun_prop) (p := -c - 1) (q := -c - 1 + 1)
    (fun t ht => by simp [hd0 t ht])
  obtain ⟨x, h, C₁, hxc, hhc, hw, hx0, hx, hh⟩ := hg.exists_correction_path (A := A) (f := f) hη
    (T := Iic (-c)) (fun t (ht : t ≤ -c) => hA t (by linarith [neg_abs_le a]))
    (χ := fun t => 1 - χ t) (d := fun t => -d t) (fun t => by simpa using (hχ t).const_sub 1)
    hd.neg (fun t => abs_le.2 ⟨by linarith [(hχ01 t).2], by linarith [(hχ01 t).1]⟩) (q := q)
    (by fun_prop)
    (fun t ht => show t ≤ -c from le_of_not_gt fun h => ht (hq0 t (by linarith)))
    (fun t => abs_le.2 ⟨by linarith [le_max_left (0 : ℝ) (min 1 (-t - (c + 1)))],
      max_le zero_le_one (min_le_left _ _)⟩)
    (fun t => by
      rcases le_or_gt (-c - 1) t with h | h
      · rw [hq0 t h, mul_zero]
      · rw [hχ0 t h.le, sub_zero, one_mul])
    (fun t (ht : ¬t ≤ -c) => ⟨by rw [hχ1 t (by linarith [not_le.1 ht]), sub_self],
      by rw [hd0 t (.inr (by linarith [not_le.1 ht])), neg_zero]⟩)
    (fun t => by simpa using (le_abs_self _).trans (hD t)) (K := K)
    (fun t (ht : t ≤ -c) => by
      have ht0 : t ≤ 0 := ht.trans (neg_nonpos.2 hc0.le)
      refine (mul_le_mul_of_nonneg_left (hK t ht0) (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right hK0 (exp_le_one_iff.2 (by nlinarith)))
    hB hf fun t (ht : t ≤ -c) => hfC t (ht.trans (neg_nonpos.2 hc0.le))
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_exp_of_eqOn (r := g) (D := 0)
    (v := fun t => (1 - q t) • f t) (w := 0) (T := Iic 0) (p := -c - 2) (q := 0) (by fun_prop)
    (fun t (ht : t ≤ 0) ht' => by
      rw [hq1' t (not_le.1 fun h => ht' ⟨h, ht⟩).le, sub_self, zero_smul, Pi.zero_apply])
    (fun t _ => by simp)
  refine ⟨x, h, C₁ + |C₂|, hxc, hhc, hw,
    fun t ht => hx0 t (not_le.2 ((neg_neg_of_pos hc0).trans_le ht)),
    fun t => (hx t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (exp_pos _).le), fun t ht => ?_, fun t ht => ?_⟩
  · have h' := hh t
    rw [hq0 t (by linarith), zero_smul, sub_zero] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (exp_pos _).le)
  · rw [show f t - h t = (1 - q t) • f t - (h t - q t • f t) by module, add_mul, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add ((hC₂ t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)) (hh t))

variable {γ : ℝ} (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
  (hB : Continuous B) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))

section Slow

variable (hp : IsEndGap i Ap (Bp - γ • ContinuousLinearMap.id ℝ H) γ)
  (hm : IsEndGap i Am (Bm - γ • ContinuousLinearMap.id ℝ H) γ) (hγκ : γ ≤ κ)

/-- A slow path after the weight `γ` has weights in the gap. -/
theorem exists_mem_weightedBounded_of_mem_slowBounded {v : ℝ → H} (hγ : 0 < γ)
    (hv : v ∈ slowBounded (weightExponent γ γ) γ) :
    ∃ m ∈ Ico 0 γ, v ∈ weightedBounded (weightExponent (γ + m) (γ - m)) := by
  obtain ⟨hvc, s, hs, C, hC⟩ := hv
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  set m := max s 0
  have hm : m ∈ Ico 0 γ := ⟨le_max_right _ _, max_lt hs hγ⟩
  refine ⟨m, hm, mem_weightedBounded_weightExponent_iff.2 ⟨hvc, ?_, ?_⟩⟩
  all_goals refine ⟨C * exp |γ|, fun t ht => ?_⟩
  all_goals
    have h := hC t
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv,
      ← exp_neg, mul_assoc, ← exp_add] at h
    refine h.trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC0
    have hsm : s * |t| ≤ m * |t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t)
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := γ) (b := γ) ht)
    rw [abs_of_nonpos ht] at hsm ⊢
    nlinarith
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := γ) (b := γ) ht)
    rw [abs_of_nonneg ht] at hsm ⊢
    nlinarith

/-- Bounds by the rates `γ ± m` early and late give slow paths. -/
theorem mem_slowBounded_of_mem_weightedBounded {v : ℝ → H} {m : ℝ} (hm : m ∈ Ico 0 γ)
    (hv : v ∈ weightedBounded (weightExponent (γ + m) (γ - m))) :
    v ∈ slowBounded (weightExponent γ γ) γ := by
  obtain ⟨hvc, ⟨C, hC⟩, ⟨D, hD⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hv
  refine ⟨hvc, m, hm.2, (|C| + |D|) * exp |γ|, fun t => ?_⟩
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  rcases le_total t 0 with ht | ht
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := γ) (b := γ) ht)
    refine (mul_le_mul_of_nonneg_left ((hC t ht).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg D))) (exp_pos _).le))
      (exp_pos _).le).trans ?_
    rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add, abs_of_nonpos ht]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)
  · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := γ) (b := γ) ht)
    refine (mul_le_mul_of_nonneg_left ((hD t ht).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self D).trans (le_add_of_nonneg_left (abs_nonneg C))) (exp_pos _).le))
      (exp_pos _).le).trans ?_
    rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by positivity)

include hAp hAm hB hKp hKm hp hm hγκ in
/-- **Decay of slow solutions.**  A slow solution of a right hand side with the weights of the
sections of the orientations has them. -/
theorem exists_decay_slow_path (hw : IsWeakPath i A B f x)
    (hx : x ∈ slowBounded (weightExponent γ γ) γ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') := by
  obtain ⟨m, hm', hxw⟩ := exists_mem_weightedBounded_of_mem_slowBounded hp.pos hx
  exact exists_orientation_decay_path (hp.pos.trans_le hγκ) hB hAp hAm hw hKp hKm hp hm
    ⟨le_rfl, neg_lt_self hp.pos⟩ ⟨by linarith [hm'.1, hp.pos], by linarith [hm'.2]⟩
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hm'.1]; exact hm'.2) hxw hr hf

variable [CompleteSpace H] {hwin : ∀ t₀ ∈ Icc (-a) a, ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H)
  (B' : ℝ →ᵇ (H →L[ℝ] H)) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
    ∀ t, |t - t₀| < η → A t = A' t}

omit [CompleteSpace H] in
include hAp hAm hB hKp hKm hp hm hγκ hwin in
/-- **Slow homogeneous solutions** of a moving equation have finite dimension. -/
theorem exists_finiteDimensional_slow_path :
    ∃ W : Submodule ℝ (ℝ → H), FiniteDimensional ℝ W ∧
      ∀ x ∈ slowBounded (weightExponent γ γ) γ, IsWeakPath i A B 0 x → x ∈ W := by
  have hγ : 0 < γ := hp.pos
  have hκ : 0 < κ := hγ.trans_le hγκ
  set φ := weightExponent γ γ
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent γ γ).differentiable (by simp) t).hasDerivAt
  have hφc : Continuous φ := (contDiff_weightExponent γ γ).continuous
  obtain ⟨B', hB', hlp, hlm⟩ := exists_weightedTerm
    ((contDiff_weightExponent γ γ).continuous_deriv (by simp))
    (tendsto_deriv_weightExponent_atTop γ γ) (tendsto_deriv_weightExponent_atBot γ γ) hB
    (tendsto_atTop_of_norm_sub_le hκ hKp) (tendsto_atBot_of_norm_sub_le hκ hKm)
  have hB'' : (B' : ℝ → H →L[ℝ] H) = fun t => B t - deriv φ t • ContinuousLinearMap.id ℝ H :=
    funext hB'
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hγ)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  let L : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ → H) :=
    { toFun := fun F t => exp (-φ t) • F t
      map_add' := fun F G => funext fun t => smul_add _ _ _
      map_smul' := fun c F => funext fun t => smul_comm _ c _ }
  have hcancel' : ∀ (t : ℝ) (v : H), exp (-φ t) • exp (φ t) • v = v := fun t v => by
    rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  obtain ⟨W₀, hW₀, hW₀mem⟩ :=
    exists_finiteDimensional_solutions_moving hGp hGm hAp hAm hlp hlm hwin
  refine ⟨W₀.map L, inferInstance, fun x hx hw => ?_⟩
  obtain ⟨m, hm', hxw⟩ := exists_mem_weightedBounded_of_mem_slowBounded hγ hx
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hxw
  have hs : |γ + m - γ| < γ := by rw [add_sub_cancel_left, abs_of_nonneg hm'.1]; exact hm'.2
  have hs' : |γ - m - γ| < γ := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hm'.1]; exact hm'.2
  obtain ⟨Cp', hCp'⟩ := exists_norm_le_exp_path_atTop (f := 0) (r := γ) (D := 0) hκ hB continuous_const
    hxc hs' (by simpa using hγ) hp hAp hw hKp hCp fun t _ => by simp
  obtain ⟨Cm', hCm'⟩ := exists_norm_le_exp_path_atBot (f := 0) (r := γ) (D := 0) hκ hB continuous_const
    hxc hs (by simpa using hγ) hm hAm hw hKm hCm fun t _ => by simp
  obtain ⟨-, C, hC⟩ := mem_weightedBounded_weightExponent_iff.2
    ⟨hxc, ⟨Cm', hCm'⟩, ⟨Cp', hCp'⟩⟩
  let F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (φ t) • x t) (hφc.rexp.smul hxc) C hC
  refine ⟨F, hW₀mem F ?_, funext fun t => hcancel' t (x t)⟩
  rw [hB'']
  convert hw.expSmul hφ using 1 <;> funext t <;> simp [F]

include hAp hAm hB hKp hKm hp hm hγκ hwin in
/-- **The right hand sides of slow paths** of a moving equation have complements of finite
dimension. -/
theorem exists_slowComplement_path {T₀ : Submodule ℝ (ℝ → H)}
    (hT₀ : T₀ ≤ slowBounded (weightExponent γ γ) γ) :
    ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧ ∀ f ∈ T₀, ∃ c : Fin n → ℝ,
      ∃ x ∈ slowBounded (weightExponent γ γ) γ, IsWeakPath i A B (f - ∑ j, c j • z j) x := by
  have hγ : 0 < γ := hp.pos
  have hκ : 0 < κ := hγ.trans_le hγκ
  set φ := weightExponent γ γ
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent γ γ).differentiable (by simp) t).hasDerivAt
  have hφc : Continuous φ := (contDiff_weightExponent γ γ).continuous
  obtain ⟨B', hB', hlp, hlm⟩ := exists_weightedTerm
    ((contDiff_weightExponent γ γ).continuous_deriv (by simp))
    (tendsto_deriv_weightExponent_atTop γ γ) (tendsto_deriv_weightExponent_atBot γ γ) hB
    (tendsto_atTop_of_norm_sub_le hκ hKp) (tendsto_atBot_of_norm_sub_le hκ hKm)
  have hB'' : (B' : ℝ → H →L[ℝ] H) = fun t => B t - deriv φ t • ContinuousLinearMap.id ℝ H :=
    funext hB'
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hγ)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  let L : (ℝ →ᵇ H) →ₗ[ℝ] (ℝ → H) :=
    { toFun := fun F t => exp (-φ t) • F t
      map_add' := fun F G => funext fun t => smul_add _ _ _
      map_smul' := fun c F => funext fun t => smul_comm _ c _ }
  have hcancel : ∀ (t : ℝ) (v : H), exp (φ t) • exp (-φ t) • v = v := fun t v => by
    rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  have hcancel' : ∀ (t : ℝ) (v : H), exp (-φ t) • exp (φ t) • v = v := fun t v => by
    rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  obtain ⟨V₀, hV₀, hV₀mem⟩ :=
    exists_finiteDimensional_cokernel_moving hGp hGm hAp hAm hlp hlm hwin
  let R : Submodule ℝ (ℝ → H) :=
    { carrier := {f | ∃ v ∈ slowBounded (weightExponent γ γ) γ, IsWeakPath i A B f v}
      zero_mem' := ⟨0, zero_mem _, fun ψ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
      add_mem' := fun {x y} ⟨u, hu, hx⟩ ⟨w, hw, hy⟩ => ⟨u + w, add_mem hu hw, hx.add hy⟩
      smul_mem' := fun c {x} ⟨u, hu, hx⟩ => ⟨c • u, Submodule.smul_mem _ c hu, hx.smul c⟩ }
  obtain ⟨n, z, hz, hc⟩ := exists_complement_of_le_sup (R := R) (V := V₀.map L) (T₀ := T₀)
    fun f hf => by
      obtain ⟨m, hm', hfw⟩ := exists_mem_weightedBounded_of_mem_slowBounded hγ (hT₀ hf)
      obtain ⟨hfc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hfw
      obtain ⟨xp, yp, Kp, hxpc, hypc, hwp, hxp0, hxp, hyp0, hyp⟩ := exists_correction_atTop
        (η := γ - m) hAp hp
        (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hm'.1]; exact hm'.2)
        (by linarith [hm'.2]) hB hKp hfc hCp
      obtain ⟨xm, ym, Km, hxmc, hymc, hwm, hxm0, hxm, hym0, hym⟩ := exists_correction_atBot
        (η := γ + m) hAm hm
        (by rw [add_sub_cancel_left, abs_of_nonneg hm'.1]; exact hm'.2)
        (by linarith [hm'.2]) hB hKm hfc hCm
      have hrem : f - (yp + ym) ∈ weightedBounded (weightExponent γ γ) := by
        refine mem_weightedBounded_weightExponent_iff.2
          ⟨(hfc.sub (hypc.add hymc) :), ⟨Km + Kp, fun t ht => ?_⟩, ⟨Kp + Km, fun t ht => ?_⟩⟩
        · rw [Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub_swap, add_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hym t ht) (hyp0 t ht))
        · rw [Pi.sub_apply, Pi.add_apply, sub_add_eq_sub_sub, add_mul]
          exact (norm_sub_le _ _).trans (add_le_add (hyp t ht) (hym0 t ht))
      obtain ⟨hrc, C, hC⟩ := hrem
      let F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => exp (φ t) • (f - (yp + ym)) t) (hφc.rexp.smul hrc) C hC
      obtain ⟨v, g, hv, hFg⟩ := hV₀mem F
      refine Submodule.mem_sup.2 ⟨L g + (yp + ym), Submodule.add_mem _ ?_ ?_, L (F - g),
        Submodule.mem_map_of_mem hFg, funext fun t => ?_⟩
      · refine ⟨L v, mem_slowBounded_of_mem_weightedBounded ⟨le_rfl, hγ⟩ ?_,
          IsWeakPath.of_expSmul hφ ?_⟩
        · rw [add_zero, sub_zero]
          exact ⟨hφc.neg.rexp.smul v.continuous, ‖v‖, fun t => by
            rw [show exp (weightExponent γ γ t) • L v t = v t from hcancel t (v t)]
            exact v.norm_coe_le_norm t⟩
        · rw [← hB'']
          convert hv using 1 <;> funext t <;> exact hcancel t _
      · refine ⟨xp + xm, Submodule.add_mem _ ?_ ?_, hwp.add hwm⟩
        · refine mem_slowBounded_of_mem_weightedBounded hm'
            (mem_weightedBounded_weightExponent_iff.2 ⟨hxpc, ⟨0, fun t ht => ?_⟩,
              ⟨Kp, fun t _ => hxp t⟩⟩)
          simp [hxp0 t ht]
        · refine mem_slowBounded_of_mem_weightedBounded hm'
            (mem_weightedBounded_weightExponent_iff.2 ⟨hxmc, ⟨Km, fun t _ => hxm t⟩,
              ⟨0, fun t ht => ?_⟩⟩)
          simp [hxm0 t ht]
      · show exp (-φ t) • g t + (yp t + ym t) + exp (-φ t) • (F t - g t) = f t
        rw [smul_sub, show exp (-φ t) • F t = f t - (yp t + ym t) from hcancel' t _]
        abel
  exact ⟨n, z, hz, fun f hf => let ⟨c, hc', _⟩ := hc f hf; ⟨c, hc'⟩⟩

end Slow

section Sections

variable {μp μm r : ℝ} (hκ : 0 < κ) (hp : IsEndGap i Ap Bp μp) (hm : IsEndGap i Am Bm μm)

include hAp hAm hB hKp hKm hκ hp hm in
/-- **Onto the weights of the orientations with a column.**  Where every bounded right hand side
less a multiple of a column has a bounded solution and the ends have gaps around zero, a right hand
side with the weights of the sections of the orientations less some multiple of the column has a
solution with them, where the column has weights of the orientations. -/
theorem exists_orientation_solution_column {cb : ℝ →ᵇ H}
    (htop : ∀ F : ℝ →ᵇ H, ∃ (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(F - τ • cb) v)
    (hf : ∀ τ : ℝ, ∃ r > 0, ∀ η, 0 < η →
      (fun t => f t - τ • cb t) ∈ weightedBounded (weightExponent η r)) :
    ∃ (τ : ℝ) (x : ℝ → H), IsWeakPath i A B (fun t => f t - τ • cb t) x ∧
      ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') := by
  obtain ⟨r, hr, hf₀⟩ := hf 0
  replace hf₀ : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r) := by simpa using hf₀
  have hμm : 0 < μm := hm.pos
  set η := min (μm / 2) κ
  have hη : 0 < η := lt_min (half_pos hμm) hκ
  have hημ : η ≤ μm / 2 := min_le_left _ _
  obtain ⟨hfc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 (hf₀ η hη)
  obtain ⟨x₀, y, C', hx₀c, hyc, hw₀, hx₀0, hx₀, hy0, hy⟩ := exists_correction_atBot (g := 0)
    (η := η) hAm (by simpa using hm) (by rw [sub_zero, abs_of_pos hη]; linarith)
    (by rw [sub_zero]; exact min_le_right _ _) hB hKm hfc hCm
  have hb : ∀ t, ‖f t - y t‖ ≤ |Cp| + |C'| := fun t => by
    rcases le_total t 0 with ht | ht
    · have := hy t ht
      simp only [neg_zero, zero_mul, exp_zero, mul_one] at this
      linarith [le_abs_self C', abs_nonneg Cp]
    · refine (norm_sub_le _ _).trans (add_le_add ((hCp t ht).trans ?_) ?_)
      · refine (mul_le_mul_of_nonneg_right (le_abs_self Cp) (exp_pos _).le).trans
          (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by nlinarith)))
      · simpa using (hy0 t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C') (exp_pos _).le)
  obtain ⟨τ, v, hv⟩ := htop (BoundedContinuousFunction.ofNormedAddCommGroup (fun t => f t - y t)
    (hfc.sub hyc) _ hb)
  have hw : IsWeakPath i A B (fun t => f t - τ • cb t) (x₀ + v) := by
    convert hw₀.add hv using 1
    funext t
    simp only [Pi.add_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    abel
  obtain ⟨rτ, hrτ, hfτ⟩ := hf τ
  obtain ⟨r', hr', hx⟩ := exists_orientation_decay_path (gp := 0) (d := η) (b := 0) hκ hB hAp hAm
    hw hKp hKm (by simpa using hp) (hm.beside (half_pos hμm) (by linarith))
    ⟨hp.pos.le, neg_lt_zero.2 hp.pos⟩ ⟨hη, by linarith⟩ (by simpa using hp.pos)
    (mem_weightedBounded_weightExponent_iff.2 ⟨hx₀c.add v.continuous,
      ⟨|C'| + ‖v‖, fun t ht => by
        rw [add_mul]
        refine (norm_add_le _ _).trans (add_le_add ((hx₀ t).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C') (exp_pos _).le)) ?_)
        exact (v.norm_coe_le_norm t).trans
          (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by nlinarith)))⟩,
      ⟨‖v‖, fun t ht => by simpa [hx₀0 t ht] using v.norm_coe_le_norm t⟩⟩) hrτ hfτ
  exact ⟨τ, _, hw, r', hr', hx⟩

include hAp hAm hB hKp hKm hκ hp hm in
/-- **Onto the weights of the orientations.**  Where every bounded right hand side has a bounded
solution and the ends have gaps around zero, a right hand side with the weights of the sections of
the orientations has a solution with them. -/
theorem exists_orientation_solution_path
    (htop : ∀ F : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B F v) (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ x : ℝ → H, IsWeakPath i A B f x ∧
      ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') := by
  obtain ⟨τ, x, hx, h⟩ := exists_orientation_solution_column hAp hAm hB hKp hKm hκ hp hm (cb := 0)
    (fun F => (htop F).elim fun v hv => ⟨0, v, by simpa using hv⟩)
    fun _ => ⟨r, hr, by simpa using hf⟩
  exact ⟨x, by simpa using hx, h⟩

include hAm hB hKm hκ hm in
omit hp in
/-- **Solutions of decaying right hand sides decay.**  With a gap around zero early, one with the
weights of the sections of the orientations has those of decaying sections. -/
theorem exists_sections_decay_path_of_decay (hw : IsWeakPath i A B f x) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf : f ∈ weightedBounded (weightExponent (-δ₀) δ₀)) (hr : 0 < r)
    (hx : ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r)) :
    ∃ δ > 0, δ ≤ δ₀ ∧ x ∈ weightedBounded (weightExponent (-δ) δ) := by
  have hμm : 0 < μm := hm.pos
  obtain ⟨hfc, ⟨Dm, hDm⟩, -⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  set η := min (μm / 2) δ₀ with hηdef
  have hη : 0 < η := lt_min (half_pos hμm) hδ₀
  have h1 : η ≤ μm / 2 := min_le_left _ _
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 (hx η hη)
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_path_atBot (f := f) (g := 0) (μ := μm)
    (s := η) (r := -η) (D := |Dm|) hκ hB
    hfc hxc (by rw [sub_zero, abs_of_pos hη]; linarith)
    (by rw [sub_zero, abs_neg, abs_of_pos hη]; linarith) (by simpa using hm) hAm hw hKm hCm
    fun t ht => (hDm t ht).trans (mul_le_mul (le_abs_self _)
      (exp_le_exp.2 (by nlinarith [min_le_right (μm / 2) δ₀])) (exp_pos _).le (abs_nonneg _))
  refine ⟨min η r, lt_min hη hr, (min_le_left _ _).trans (min_le_right _ _),
    mem_weightedBounded_weightExponent_iff.2 ⟨hxc,
      ⟨|C'|, fun t ht => (hC' t ht).trans ?_⟩, ⟨|Cp|, fun t ht => (hCp t ht).trans ?_⟩⟩⟩
  · refine mul_le_mul (le_abs_self _) (exp_le_exp.2 ?_) (exp_pos _).le (abs_nonneg _)
    nlinarith [min_le_left η r]
  · refine mul_le_mul (le_abs_self _) (exp_le_exp.2 ?_) (exp_pos _).le (abs_nonneg _)
    nlinarith [min_le_right η r]

include hAm hB hKm hκ hm in
omit hp in
/-- **Homogeneous solutions decay.**  With a gap around zero early, one with the weights of the
sections of the orientations has those of decaying sections. -/
theorem exists_sections_decay_path (hw : IsWeakPath i A B 0 x) (hr : 0 < r)
    (hx : ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r)) :
    ∃ δ > 0, x ∈ weightedBounded (weightExponent (-δ) δ) :=
  (exists_sections_decay_path_of_decay hAm hB hKm hκ hm hw one_pos (zero_mem _) hr hx).imp
    fun _ h => ⟨h.1, h.2.2⟩

include hAp hAm hB hKp hKm hκ hp hm in
/-- **Bounded solutions decay.**  With gaps around zero at both ends, a bounded solution of a
decaying right hand side decays. -/
theorem exists_decay_path (hw : IsWeakPath i A B f x) (hxc : Continuous x) {R δ : ℝ}
    (hx : ∀ t, ‖x t‖ ≤ R) (hδ : 0 < δ) (hf : f ∈ weightedBounded (weightExponent (-δ) δ)) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ x ∈ weightedBounded (weightExponent (-r) r) := by
  obtain ⟨hfc, ⟨Dm, hDm⟩, ⟨Dp, hDp⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  have hμp : 0 < μp := hp.pos
  have hμm : 0 < μm := hm.pos
  set r := min δ (min (μp / 2) (μm / 2))
  have hr : 0 < r := lt_min hδ (lt_min (half_pos hμp) (half_pos hμm))
  have h1 : r ≤ μp / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : r ≤ μm / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrδ : r ≤ δ := min_le_left _ _
  obtain ⟨Cp, hCp⟩ := exists_norm_le_exp_path_atTop (g := 0) (μ := μp) (s := 0) (r := r)
    (C := R) (D := |Dp|) hκ hB hfc hxc (by simpa using hμp)
    (by rw [sub_zero, abs_of_pos hr]; linarith) (by simpa using hp) hAp hw hKp
    (fun t _ => by simpa using hx t) fun t ht => (hDp t ht).trans
      (mul_le_mul (le_abs_self _) (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (abs_nonneg _))
  obtain ⟨Cm, hCm⟩ := exists_norm_le_exp_path_atBot (g := 0) (μ := μm) (s := 0) (r := -r)
    (C := R) (D := |Dm|) hκ hB hfc hxc (by simpa using hμm)
    (by rw [sub_zero, abs_neg, abs_of_pos hr]; linarith) (by simpa using hm) hAm hw hKm
    (fun t _ => by simpa using hx t) fun t ht => (hDm t ht).trans
      (mul_le_mul (le_abs_self _) (exp_le_exp.2 (by nlinarith)) (exp_pos _).le (abs_nonneg _))
  exact ⟨r, hr, hrδ, mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩⟩

end Sections

end FarTopology.InstantonClosed.Cylinder

end
