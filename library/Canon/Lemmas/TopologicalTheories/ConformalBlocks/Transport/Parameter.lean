/-
Linear differential equations which depend on a parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.ODE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Dependence on a parameter

Solutions of linear equations whose coefficient has a continuous derivative in a parameter are
differentiable in the parameter at every time, if they are so at one time, and the derivative
solves the equation of the derivatives.

## Main results

* `FarTopology.ConformalBlocks.hasDerivAt_linearODE_parameter`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace FarTopology.ConformalBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Grönwall's bound is homogeneous. -/
theorem gronwallBound_mul (c δ K ε x : ℝ) :
    gronwallBound (c * δ) K (c * ε) x = c * gronwallBound δ K ε x := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

variable {S T : Set ℝ} {M M' : ℝ → ℝ → E →L[ℝ] E} {f : ℝ → ℝ → E} {g : ℝ → E} {s₀ t₀ : ℝ}

/-- Continuity, uniform on a compact set of times. -/
theorem eventually_norm_sub_lt {F : Type*} [NormedAddCommGroup F] {H : ℝ → ℝ → F}
    (hS : IsOpen S) (hT : IsOpen T) (hH : ContinuousOn (uncurry H) (S ×ˢ T)) (hs₀ : s₀ ∈ S)
    {K : Set ℝ} (hK : IsCompact K) (hKT : K ⊆ T) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ σ in 𝓝 s₀, ∀ τ ∈ K, ‖H σ τ - H s₀ τ‖ < η := by
  refine hK.eventually_forall_of_forall_eventually fun τ hτ => ?_
  have h1 : ContinuousAt (uncurry H) (s₀, τ) :=
    hH.continuousAt ((hS.prod hT).mem_nhds ⟨hs₀, hKT hτ⟩)
  have h2 : ContinuousAt (fun q : ℝ × ℝ => H s₀ q.2) (s₀, τ) :=
    ContinuousAt.comp (x := (s₀, τ)) (g := uncurry H) (f := fun q : ℝ × ℝ => (s₀, q.2))
      h1 (by fun_prop)
  have h3 : ContinuousAt (fun q : ℝ × ℝ => ‖H q.1 q.2 - H s₀ q.2‖) (s₀, τ) := (h1.sub h2).norm
  exact h3.eventually_lt continuousAt_const (by simpa using hη)

/-- Dependence on the parameter at later times. -/
theorem hasDerivAt_linearODE_parameter_of_le (hS : IsOpen S) (hT : IsOpen T)
    (hTc : T.OrdConnected) (hM : ContinuousOn (uncurry M) (S ×ˢ T))
    (hM' : ContinuousOn (uncurry M') (S ×ˢ T))
    (hMd : ∀ s ∈ S, ∀ t ∈ T, HasDerivAt (fun σ => M σ t) (M' s t) s)
    (hf : ∀ s ∈ S, ∀ t ∈ T, HasDerivAt (f s) (M s t (f s t)) t) (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T)
    (hg₀ : HasDerivAt (fun σ => f σ t₀) (g t₀) s₀)
    (hg : ∀ t ∈ T, HasDerivAt g (M s₀ t (g t) + M' s₀ t (f s₀ t)) t) {t : ℝ} (ht : t ∈ T)
    (hle : t₀ ≤ t) : HasDerivAt (fun σ => f σ t) (g t) s₀ := by
  set K := Icc t₀ t
  have hKT : K ⊆ T := hTc.out ht₀ ht
  have hMs : ContinuousOn (M s₀) K := by
    have h := hM.comp (f := fun τ => (s₀, τ)) (by fun_prop) fun τ (hτ : τ ∈ K) => ⟨hs₀, hKT hτ⟩
    exact h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hMs
  have hfg : ContinuousOn (fun τ => ‖f s₀ τ‖ + ‖g τ‖) K := fun τ hτ =>
    ((hf s₀ hs₀ τ (hKT hτ)).continuousAt.norm.add
      (hg τ (hKT hτ)).continuousAt.norm).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ (left_mem_Icc.2 hle))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (left_mem_Icc.2 hle))
  set G := gronwallBound 1 (C + 1) B (t - t₀)
  have hG : 0 ≤ G := by
    simp only [G, gronwallBound_of_K_ne_0 (by linarith : C + 1 ≠ 0)]
    have : 1 ≤ Real.exp ((C + 1) * (t - t₀)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    exact add_nonneg (by linarith) (mul_nonneg (div_nonneg hB0 (by linarith)) (by linarith))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set η := min 1 (ε / (G + 1))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hS.eventually_mem hs₀).and ((eventually_norm_sub_lt hS hT hM hs₀ isCompact_Icc hKT hη).and
      (eventually_norm_sub_lt hS hT hM' hs₀ isCompact_Icc hKT hη)))
  have h₀ := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hg₀)) hη
  filter_upwards [h₀, Metric.ball_mem_nhds s₀ hδ] with σ hσ₀ hσ
  set d := σ - s₀
  let r : ℝ → E := fun τ => f σ τ - f s₀ τ - d • g τ
  have hr : ∀ τ ∈ K, HasDerivAt r
      (M σ τ (f σ τ) - M s₀ τ (f s₀ τ) - d • (M s₀ τ (g τ) + M' s₀ τ (f s₀ τ))) τ := fun τ hτ =>
    ((hf σ (hδball σ hσ).1 τ (hKT hτ)).sub (hf s₀ hs₀ τ (hKT hτ))).sub
      ((hg τ (hKT hτ)).const_smul d)
  have hlin : ∀ τ ∈ K, ‖M σ τ - M s₀ τ - d • M' s₀ τ‖ ≤ η * ‖d‖ := fun τ hτ => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ρ => M ρ τ - ρ • M' s₀ τ) (f' := fun ρ => M' ρ τ - (1 : ℝ) • M' s₀ τ)
      (s := Metric.ball s₀ δ) (C := η) (fun ρ hρ => ((hMd ρ (hδball ρ hρ).1 τ (hKT hτ)).sub
        ((hasDerivAt_id ρ).smul_const (M' s₀ τ))).hasDerivWithinAt)
      (fun ρ hρ => by rw [one_smul]; exact ((hδball ρ hρ).2.2 τ hτ).le)
      (convex_ball s₀ δ) (Metric.mem_ball_self hδ) hσ
    have e : M σ τ - σ • M' s₀ τ - (M s₀ τ - s₀ • M' s₀ τ) = M σ τ - M s₀ τ - d • M' s₀ τ := by
      simp only [d, sub_smul]; abel
    rwa [e] at h
  have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (f := r) (δ := ‖d‖ * η * 1)
    (K := C + 1) (ε := ‖d‖ * η * B) (fun τ hτ => (hr τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hr τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by rw [mul_one, mul_comm]; exact hσ₀) (fun τ hτ => ?_) t (right_mem_Icc.2 hle)
  · calc ‖f σ t - f s₀ t - (σ - s₀) • g t‖ ≤ gronwallBound (‖d‖ * η * 1) (C + 1) (‖d‖ * η * B)
          (t - t₀) := hbound
      _ = ‖d‖ * η * G := gronwallBound_mul _ _ _ _ _
      _ ≤ ε * ‖σ - s₀‖ := by
        have h1 : η * (G + 1) ≤ ε := by
          have := min_le_right 1 (ε / (G + 1))
          rwa [← le_div_iff₀ (by linarith)]
        nlinarith [norm_nonneg d, hη.le]
  · have hτK := Ico_subset_Icc_self hτ
    have e : M σ τ (f σ τ) - M s₀ τ (f s₀ τ) - d • (M s₀ τ (g τ) + M' s₀ τ (f s₀ τ)) =
        M σ τ (r τ) + (M σ τ - M s₀ τ - d • M' s₀ τ) (f s₀ τ) + d • (M σ τ - M s₀ τ) (g τ) := by
      simp only [r, map_sub, map_smul, sub_apply, smul_apply, smul_sub, smul_add]
      abel
    rw [e]
    have hMσ : ‖M σ τ‖ ≤ C + 1 := by
      have h1 := hC τ hτK
      have h2 := norm_le_norm_add_norm_sub' (M σ τ) (M s₀ τ)
      linarith [((hδball σ hσ).2.1 τ hτK), min_le_left (1 : ℝ) (ε / (G + 1))]
    have hb : ‖f s₀ τ‖ + ‖g τ‖ ≤ B := (le_abs_self _).trans (hB τ hτK)
    refine (norm_add₃_le ..).trans ?_
    have h1 := (M σ τ).le_of_opNorm_le hMσ (r τ)
    have h2 := (M σ τ - M s₀ τ - d • M' s₀ τ).le_of_opNorm_le (hlin τ hτK) (f s₀ τ)
    have h3 := mul_le_mul_of_nonneg_left
      ((M σ τ - M s₀ τ).le_of_opNorm_le ((hδball σ hσ).2.1 τ hτK).le (g τ)) (norm_nonneg d)
    rw [norm_smul]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg d) hη.le)]

/-- **Dependence on a parameter.**  The derivative in the parameter of the solutions of a linear
equation solves the equation of the derivatives. -/
theorem hasDerivAt_linearODE_parameter (hS : IsOpen S) (hT : IsOpen T) (hTc : T.OrdConnected)
    (hM : ContinuousOn (uncurry M) (S ×ˢ T)) (hM' : ContinuousOn (uncurry M') (S ×ˢ T))
    (hMd : ∀ s ∈ S, ∀ t ∈ T, HasDerivAt (fun σ => M σ t) (M' s t) s)
    (hf : ∀ s ∈ S, ∀ t ∈ T, HasDerivAt (f s) (M s t (f s t)) t) (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T)
    (hg₀ : HasDerivAt (fun σ => f σ t₀) (g t₀) s₀)
    (hg : ∀ t ∈ T, HasDerivAt g (M s₀ t (g t) + M' s₀ t (f s₀ t)) t) {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun σ => f σ t) (g t) s₀ := by
  rcases le_total t₀ t with hle | hle
  · exact hasDerivAt_linearODE_parameter_of_le hS hT hTc hM hM' hMd hf hs₀ ht₀ hg₀ hg ht hle
  have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, -q.2)) (S ×ˢ (Neg.neg ⁻¹' T)) (S ×ˢ T) :=
    fun q hq => hq
  have h := hasDerivAt_linearODE_parameter_of_le (M := fun s τ => -M s (-τ))
    (M' := fun s τ => -M' s (-τ)) (f := fun s τ => f s (-τ)) (g := fun τ => g (-τ)) (t₀ := -t₀)
    (T := Neg.neg ⁻¹' T) hS (hT.preimage continuous_neg)
    ⟨fun x hx y hy z hz => hTc.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
    (by exact (hM.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) (by fun_prop) hmaps).neg)
    (by exact (hM'.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) (by fun_prop) hmaps).neg)
    (fun s hs τ hτ => (hMd s hs (-τ) hτ).neg)
    (fun s hs τ hτ => ((hf s hs (-τ) hτ).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp))
    hs₀ (by simpa using ht₀) (by simpa using hg₀)
    (fun τ hτ => ((hg (-τ) hτ).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp))
    (t := -t) (by simpa using ht) (neg_le_neg hle)
  simpa using h

end FarTopology.ConformalBlocks

end
