/-
Families of fields near a line of size `ρ⁻¹`.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexLine.IsDecaying

/-!
# Small families

Fields near a line that depend on a length `ρ⁻¹` and are of this size, with exponential decay. The
cut-off function of a linear tube in lengths `ρ⁻¹` keeps such families, and makes them of decaying
fields that do not depend on `ρ`.

## Main definitions

* `SeibergWitten.VortexLine.IsSmallFamily`: the families.
* `SeibergWitten.VortexLine.LinearTube.scaledCutoff`: the cut-off function.

## Main results

* `SeibergWitten.VortexLine.exists_mul_exp_le`: exponential decay beats powers.
* `SeibergWitten.VortexLine.LinearTube.isSmallFamily_far`: decaying fields off the orbit.
-/

open Complex Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- Exponential decay at distance `ρ r` beats every power of `ρ`. -/
theorem exists_mul_exp_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ∀ x : ℝ, ρ * r ≤ x → (1 + x) * Real.exp (-c * x) ≤ C * ρ⁻¹ ^ M := by
  refine ⟨(1 / r + 1) * ((M + 1).factorial / c ^ (M + 1)) * r⁻¹ ^ M, by positivity,
    fun ρ hρ x hx => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hx0 : 0 < x := (mul_pos hρ0 hr).trans_le hx
  have h1 := Real.pow_div_factorial_le_exp (c * x) (by positivity) (M + 1)
  have h2 : Real.exp (-c * x) ≤ (M + 1).factorial / (c * x) ^ (M + 1) := by
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h1
  have h3 : 1 + x ≤ (1 / r + 1) * x := by
    have : 1 ≤ x / r := by
      rw [one_le_div hr]
      nlinarith
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  have h4 : x⁻¹ ^ M ≤ r⁻¹ ^ M * ρ⁻¹ ^ M := by
    rw [← mul_pow, ← mul_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) M
  calc (1 + x) * Real.exp (-c * x)
      ≤ (1 / r + 1) * x * ((M + 1).factorial / (c * x) ^ (M + 1)) :=
        mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 / r + 1) * ((M + 1).factorial / c ^ (M + 1)) * x⁻¹ ^ M := by
        rw [mul_pow, inv_pow]
        field_simp
        ring
    _ ≤ _ := by
        rw [mul_assoc _ _ (ρ⁻¹ ^ M)]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The fields are smooth, and they and their first derivatives are at most multiples of
`ρ⁻¹ exp (-c |z|)`. -/
def IsSmallFamily (f : ℝ → ℝ × ℂ → E) : Prop :=
  (∀ ρ, ContDiff ℝ ∞ (f ρ)) ∧ ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ p,
    ‖f ρ p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) ∧
      ‖fderiv ℝ (f ρ) p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖))

theorem norm_fderiv_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → ℝ}
    {f : V → E} {p : V} (hθ : DifferentiableAt ℝ θ p) (hf : DifferentiableAt ℝ f p) :
    ‖fderiv ℝ (fun p => θ p • f p) p‖ ≤ |θ p| * ‖fderiv ℝ f p‖ + ‖fderiv ℝ θ p‖ * ‖f p‖ := by
  rw [fderiv_fun_smul hθ hf]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
  · rw [ContinuousLinearMap.norm_smulRight_apply]

namespace IsSmallFamily

variable {f g : ℝ → ℝ × ℂ → E}

/-- Two families have a common bound. -/
theorem exists_common {g : ℝ → ℝ × ℂ → F} (hf : IsSmallFamily f) (hg : IsSmallFamily g) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ p,
      (‖f ρ p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) ∧
        ‖fderiv ℝ (f ρ) p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖))) ∧
      ‖g ρ p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) ∧
        ‖fderiv ℝ (g ρ) p‖ ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) := by
  obtain ⟨-, c, C, hc, hC, h⟩ := hf
  obtain ⟨-, c', C', hc', hC', h'⟩ := hg
  have key (ρ : ℝ) (hρ : 1 ≤ ρ) (p : ℝ × ℂ) :
      C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) ≤
        (C + C') * (ρ⁻¹ * Real.exp (-min c c' * ‖p.2‖)) ∧
      C' * (ρ⁻¹ * Real.exp (-c' * ‖p.2‖)) ≤
        (C + C') * (ρ⁻¹ * Real.exp (-min c c' * ‖p.2‖)) := by
    have : 0 < ρ := one_pos.trans_le hρ
    constructor
    · gcongr
      exacts [le_add_of_nonneg_right hC', min_le_left c c']
    · gcongr
      exacts [le_add_of_nonneg_left hC, min_le_right c c']
  refine ⟨min c c', C + C', lt_min hc hc', add_nonneg hC hC', fun ρ hρ p => ?_⟩
  obtain ⟨h1, h2⟩ := key ρ hρ p
  exact ⟨⟨(h ρ hρ p).1.trans h1, (h ρ hρ p).2.trans h1⟩,
    (h' ρ hρ p).1.trans h2, (h' ρ hρ p).2.trans h2⟩

theorem add (hf : IsSmallFamily f) (hg : IsSmallFamily g) :
    IsSmallFamily fun ρ p => f ρ p + g ρ p := by
  obtain ⟨c, C, hc, hC, h⟩ := hf.exists_common hg
  refine ⟨fun ρ => (hf.1 ρ).add (hg.1 ρ), c, 2 * C, hc, by positivity, fun ρ hρ p => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h ρ hρ p
  rw [fderiv_fun_add ((hf.1 ρ).differentiable (by simp) p) ((hg.1 ρ).differentiable (by simp) p)]
  constructor
  · linarith [norm_add_le (f ρ p) (g ρ p)]
  · linarith [norm_add_le (fderiv ℝ (f ρ) p) (fderiv ℝ (g ρ) p)]

protected theorem zero : IsSmallFamily fun _ _ => (0 : E) :=
  ⟨fun _ => contDiff_const, 1, 0, one_pos, le_rfl, fun ρ _ p => by simp⟩

protected theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ × ℂ → E}
    (h : ∀ i ∈ s, IsSmallFamily (f i)) : IsSmallFamily fun ρ p => ∑ i ∈ s, f i ρ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsSmallFamily.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Products with functions that are bounded with their derivatives. -/
theorem smul (hf : IsSmallFamily f) {θ : ℝ → ℝ × ℂ → ℝ} (hθ : ∀ ρ, ContDiff ℝ ∞ (θ ρ)) {M : ℝ}
    (hM : ∀ ρ, 1 ≤ ρ → ∀ p, |θ ρ p| ≤ M ∧ ‖fderiv ℝ (θ ρ) p‖ ≤ M) :
    IsSmallFamily fun ρ p => θ ρ p • f ρ p := by
  obtain ⟨hf0, c, C, hc, hC, h⟩ := hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 le_rfl 0).1
  refine ⟨fun ρ => (hθ ρ).smul (hf0 ρ), c, 2 * (M * C), hc, by positivity, fun ρ hρ p => ?_⟩
  obtain ⟨h1, h2⟩ := h ρ hρ p
  obtain ⟨h3, h4⟩ := hM ρ hρ p
  have h5 := mul_le_mul h3 h1 (norm_nonneg _) hM0
  have h6 := mul_le_mul h3 h2 (norm_nonneg _) hM0
  have h7 := mul_le_mul h4 h1 (norm_nonneg _) hM0
  constructor
  · rw [norm_smul, Real.norm_eq_abs]
    have h8 : 0 ≤ M * (C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖))) := (by positivity : (0:ℝ) ≤ _).trans h5
    linarith
  · have := norm_fderiv_smul_le ((hθ ρ).differentiable (by simp) p)
      ((hf0 ρ).differentiable (by simp) p)
    linarith

end IsSmallFamily

/-- Fields of order `ρ⁻¹`. -/
theorem isSmallFamily_pow {u : ℝ × ℂ → E} (h : HasDecay u) {k : ℕ} (hk : k ≠ 0) :
    IsSmallFamily fun ρ p => ρ⁻¹ ^ k • u p := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg 0
  obtain ⟨C', hC0', hC'⟩ := h.exists_nonneg 1
  refine ⟨fun ρ => contDiff_const.smul h.contDiff, c, C + C', hc, by positivity,
    fun ρ hρ p => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 : ρ⁻¹ ^ k ≤ ρ⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hρ) hk
  have h2 := hC p
  have h3 := hC' p
  rw [norm_iteratedFDeriv_zero] at h2
  rw [norm_iteratedFDeriv_one] at h3
  have h4 : fderiv ℝ (fun p => ρ⁻¹ ^ k • u p) p = ρ⁻¹ ^ k • fderiv ℝ u p :=
    fderiv_fun_const_smul (h.contDiff.differentiable (by simp) p) _
  rw [h4, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ k)]
  have h5 := Real.exp_pos (-c * ‖p.2‖)
  constructor
  · refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ C' * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) := by positivity
    linarith
  · refine (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ C * (ρ⁻¹ * Real.exp (-c * ‖p.2‖)) := by positivity
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

namespace LinearTube

/-- The cut-off function in lengths `ρ⁻¹`. -/
def scaledCutoff (ρ : ℝ) (p : ℝ × ℂ) : ℝ := T.cutoff ((ρ : ℂ)⁻¹ * p.2)

theorem contDiff_scaledCutoff (ρ : ℝ) : ContDiff ℝ ∞ (T.scaledCutoff ρ) :=
  T.contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)

/-- The derivative of the cut-off function is bounded. -/
theorem exists_norm_fderiv_cutoff_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ z, ‖fderiv ℝ T.cutoff z‖ ≤ M := by
  have h : HasCompactSupport T.cutoff := HasCompactSupport.intro'
    (isCompact_closedBall (0 : ℂ) (2 * T.radius / 3)) isClosed_closedBall fun z hz => by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact T.cutoff_eq_zero hz.le
  obtain ⟨M, hM⟩ := (h.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (T.contDiff_cutoff.continuous_fderiv (by simp))
  exact ⟨max 1 M, le_max_left 1 M, fun z => (hM z).trans (le_max_right 1 M)⟩

theorem exists_scaledCutoff_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ ρ, 1 ≤ ρ → ∀ p,
    |T.scaledCutoff ρ p| ≤ M ∧ ‖fderiv ℝ (T.scaledCutoff ρ) p‖ ≤ M := by
  obtain ⟨M, hM1, hM⟩ := T.exists_norm_fderiv_cutoff_le
  refine ⟨M, hM1, fun ρ hρ p => ⟨?_, ?_⟩⟩
  · have h := T.cutoff_mem_Icc ((ρ : ℂ)⁻¹ * p.2)
    rw [scaledCutoff, abs_of_nonneg h.1]
    exact h.2.trans hM1
  · let L : ℝ × ℂ →L[ℝ] ℂ := ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ
    have hL (p : ℝ × ℂ) : L p = (ρ : ℂ)⁻¹ * p.2 := by simp [L]
    have h1 : T.scaledCutoff ρ = T.cutoff ∘ L := funext fun p => congrArg T.cutoff (hL p).symm
    rw [h1, fderiv_comp p (T.contDiff_cutoff.differentiable (by simp) _) L.differentiableAt,
      L.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖L‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_one₀ (inv_le_one_of_one_le₀ hρ) (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)
    exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans (hM _)

/-- The cut-off function in lengths `ρ⁻¹` is one near the orbit. -/
theorem scaledCutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ ρ * (T.radius / 3)) :
    T.scaledCutoff ρ p = 1 := by
  refine T.cutoff_eq_one ?_
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ]
  exact hp

/-- A decaying field off the orbit. -/
theorem isSmallFamily_far {u : ℝ × ℂ → E} (h : HasDecay u) :
    IsSmallFamily fun ρ p => (1 - T.scaledCutoff ρ p) • u p := by
  obtain ⟨M, hM1, hM⟩ := T.exists_scaledCutoff_le
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg 0
  obtain ⟨C', hC0', hC'⟩ := h.exists_nonneg 1
  have hr : 0 < T.radius / 3 := div_pos T.radius_pos three_pos
  have hs (ρ : ℝ) : ContDiff ℝ ∞ fun p => 1 - T.scaledCutoff ρ p :=
    contDiff_const.sub (T.contDiff_scaledCutoff ρ)
  set K := (2 * M * (C + C')) * (c / 2 * (T.radius / 3))⁻¹ with hK
  refine ⟨fun ρ => (hs ρ).smul h.contDiff, c / 2, K, half_pos hc, by positivity,
    fun ρ hρ p => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h0 : 0 ≤ K * (ρ⁻¹ * Real.exp (-(c / 2) * ‖p.2‖)) := by positivity
  rcases lt_or_ge ‖p.2‖ (ρ * (T.radius / 3)) with hp | hp
  · have h1 : (fun p => (1 - T.scaledCutoff ρ p) • u p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
      rw [T.scaledCutoff_eq_one hρ0 (le_of_lt hq), sub_self, zero_smul]
    have h2 := h1.eq_of_nhds
    simp only at h2 ⊢
    rw [h1.fderiv_eq, h2, fderiv_const_apply, norm_zero, norm_zero]
    exact ⟨h0, h0⟩
  · have h1 := hC p
    have h2 := hC' p
    rw [norm_iteratedFDeriv_zero] at h1
    rw [norm_iteratedFDeriv_one] at h2
    obtain ⟨h3, h4⟩ := hM ρ hρ p
    have h5 : |1 - T.scaledCutoff ρ p| ≤ M := by
      have h := T.cutoff_mem_Icc ((ρ : ℂ)⁻¹ * p.2)
      rw [scaledCutoff, abs_of_nonneg (sub_nonneg.2 h.2)]
      linarith [h.1]
    have h6 : fderiv ℝ (fun p => 1 - T.scaledCutoff ρ p) p = -fderiv ℝ (T.scaledCutoff ρ) p :=
      fderiv_const_sub _
    have h7 : Real.exp (-c * ‖p.2‖) ≤
        (c / 2 * (T.radius / 3))⁻¹ * (ρ⁻¹ * Real.exp (-(c / 2) * ‖p.2‖)) := by
      have h8 : -c * ‖p.2‖ = -(c / 2 * ‖p.2‖) + -(c / 2) * ‖p.2‖ := by ring
      rw [h8, Real.exp_add, ← mul_assoc, ← mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have h9 := Real.add_one_le_exp (c / 2 * ‖p.2‖)
      have h10 := mul_le_mul_of_nonneg_left hp (half_pos hc).le
      linarith
    have h8 : M * (C + C') * Real.exp (-c * ‖p.2‖) ≤
        M * (C + C') * ((c / 2 * (T.radius / 3))⁻¹ * (ρ⁻¹ * Real.exp (-(c / 2) * ‖p.2‖))) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    have h9 : K * (ρ⁻¹ * Real.exp (-(c / 2) * ‖p.2‖)) = 2 * (M * (C + C') *
        ((c / 2 * (T.radius / 3))⁻¹ * (ρ⁻¹ * Real.exp (-(c / 2) * ‖p.2‖)))) := by
      rw [hK]
      ring
    have h10 := Real.exp_pos (-c * ‖p.2‖)
    have h11 := mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    have h12 := mul_le_mul h5 h2 (norm_nonneg _) (by positivity)
    have h13 := mul_le_mul h4 h1 (norm_nonneg _) (by positivity)
    have h14 : 0 ≤ M * (C * Real.exp (-c * ‖p.2‖)) := by positivity
    have h15 : 0 ≤ M * (C' * Real.exp (-c * ‖p.2‖)) := by positivity
    constructor
    · rw [norm_smul, Real.norm_eq_abs]
      linarith
    · have h16 := norm_fderiv_smul_le ((hs ρ).differentiable (by simp) p)
        (h.contDiff.differentiable (by simp) p)
      rw [h6, norm_neg] at h16
      linarith

end LinearTube

end SeibergWitten.VortexLine
