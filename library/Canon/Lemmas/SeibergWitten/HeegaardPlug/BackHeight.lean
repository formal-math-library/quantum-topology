/-
The height function outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit

/-!
# The height outside a plug

Outside a plug the real part of the complex time is a function on the plane, the height. It tends to
minus infinity, and near the short orbit, where the pages end, it has no critical points.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.tendsto_backHeight_cocompact`
* `SeibergWitten.HeegaardPlug.PlugField.fderiv_backHeight_ne_zero`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {A : Set M} {s t : ℝ}

/-- Outside the plug the height tends to minus infinity. -/
theorem tendsto_backHeight_cocompact [CompactSpace M] (hf : F.IsPageChart A s t f) (hT : 6 < T) :
    Tendsto F.backHeight (cocompact ℂ) atBot := by
  have hT0 : (0 : ℝ) < 2 * π / T := by positivity
  refine tendsto_atBot.2 fun m => ?_
  let K : Set M := {x | F.winding x = ‖F.winding x‖ * exp (2 * π / T * ((3 : ℝ) * I)) ∧
    Real.exp (2 * π / T * m) ≤ ‖F.winding x‖}
  have hW := F.contMDiff_winding.continuous
  have hK : IsCompact K := ((isClosed_eq hW ((continuous_ofReal.comp hW.norm).mul
    continuous_const)).inter (isClosed_le continuous_const hW.norm)).isCompact
  have hKf : K ⊆ f.target := fun x hx => by
    have h1 : 0 < ‖F.winding x‖ := (Real.exp_pos _).trans_le hx.2
    have h2 : F.winding x = exp (2 * π / T *
        ((Real.log ‖F.winding x‖ / (2 * π / T) : ℝ) + (0 + 3 : ℝ) * I)) := by
      calc F.winding x = exp (Real.log ‖F.winding x‖ : ℝ) * exp (2 * π / T * ((3 : ℝ) * I)) := by
            rw [← ofReal_exp, Real.exp_log h1]
            exact hx.1
        _ = _ := by
            have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
            have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
            rw [← exp_add, zero_add]
            push_cast
            congr 1
            field_simp
    obtain ⟨w, -, rfl⟩ := hf.exists_eq x _ 0 hf.zero_mem h2
    exact f.map_source (hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩)
  refine mem_cocompact.2 ⟨_, (hK.image_of_continuousOn (f.continuousOn_symm.mono hKf)).image
    continuous_fst, fun w hw => ?_⟩
  change F.backHeight w ≤ m
  refine le_of_not_gt fun hm => hw ?_
  have h0 : (w, (0 : ℝ)) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩
  have h1 := hf.winding_apply _ h0
  have h2 : ‖F.winding (f (w, 0))‖ = Real.exp (2 * π / T * F.backHeight w) := by
    rw [h1, norm_exp_time]
  refine ⟨_, ⟨f (w, 0), ⟨?_, ?_⟩, rfl⟩, by rw [f.left_inv h0]⟩
  · rw [h2, h1, mul_add, exp_add, zero_add]
    push_cast
    rfl
  · rw [h2]
    gcongr

/-- Near the short orbit the height outside the plug has no critical points. -/
theorem fderiv_backHeight_ne_zero (hf : F.IsPageChart A s t f) (hT : 6 < T) (hTi : Irrational T)
    {w : ℂ} (hw : F.back (w, 3) ∈ F.short.image F.short.radius) : fderiv ℝ F.backHeight w ≠ 0 := by
  intro hw0
  obtain ⟨k, -, hF⟩ := F.exists_winding_tubeMap hT hTi
  obtain ⟨⟨t₀, y⟩, hy : ‖y‖ < F.short.radius, hyw⟩ := hw
  have h0 : (w, (0 : ℝ)) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩
  -- the length of the exponential of the complex time in the tube
  have h1 (y : ℂ) (hy : ‖y‖ < F.short.radius) : ‖F.winding (F.short (t₀, y))‖ = ‖y‖ / ‖k‖ := by
    have h2 := hF (t₀ * I) (exp ((-t₀ : ℝ) * F.short.rotation 0 * I) * y) (by
      rwa [norm_exp_rotation])
    have h3 : (t₀ * I).re = 0 := by simp
    have h4 : (t₀ * I).im = t₀ := by simp
    rw [tubeMap_eq, ← mul_assoc, ← exp_add, h3, h4] at h2
    have h5 : ‖exp (2 * π * (t₀ * I) / T)‖ = 1 := by
      rw [show (2 * π * (t₀ * I) / T : ℂ) = ((2 * π * t₀ / T : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    have h6 := congrArg norm h2
    rw [norm_div, norm_mul, norm_mul, norm_exp_rotation, h5, one_mul] at h6
    simpa using h6
  -- move away from the orbit
  let γ (a : ℝ) : ℂ × ℝ := f.symm (F.short (t₀, Real.exp a * y))
  have hγ0 : γ 0 = (w, 0) := by
    simp only [γ, Real.exp_zero, ofReal_one, one_mul, hyw, ← hf.apply_zero, f.left_inv h0]
  have hc : Continuous fun a : ℝ => (t₀, (Real.exp a * y : ℂ)) := by fun_prop
  have hx : F.short (t₀, y) ∈ f.target := by
    rw [hyw, ← hf.apply_zero]
    exact f.map_source h0
  have hγ : DifferentiableAt ℝ γ 0 := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun a : ℝ => F.short (t₀, Real.exp a * y)) 0 := by
      refine ContMDiffAt.comp (0 : ℝ) (LinearTube.contMDiffAt (by simpa using hy)) ?_
      exact (contDiff_const.prodMk ((ofRealCLM.contDiff.comp Real.contDiff_exp).mul
        contDiff_const)).contMDiff.contMDiffAt
    have h3 := (hf.isSmoothChart.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds (by
      simpa using hx))).comp (0 : ℝ) h2
    exact h3.contDiffAt.differentiableAt (by simp)
  have h2 : ∀ᶠ a in 𝓝 (0 : ℝ), F.backHeight (γ a).1 = F.backHeight w + a * (T / (2 * π)) := by
    have h3 : ∀ᶠ a : ℝ in 𝓝 0, ‖(Real.exp a * y : ℂ)‖ < F.short.radius :=
      (continuous_snd.comp hc).norm.continuousAt.eventually_lt_const (by simpa using hy)
    have h4 : ∀ᶠ a : ℝ in 𝓝 0, F.short (t₀, Real.exp a * y) ∈ f.target := by
      have h5 := (LinearTube.contMDiffAt (T := F.short) (p := (t₀, (Real.exp 0 * y : ℂ)))
        (by simpa using hy)).continuousAt
      exact (ContinuousAt.comp (x := (0 : ℝ)) h5 hc.continuousAt).eventually_mem
        (f.open_target.mem_nhds (by simpa using hx))
    filter_upwards [h3, h4] with a ha ha'
    have h5 := h1 _ ha
    have h6 := h1 y hy
    have h7 := hf.winding_apply _ (f.map_target ha')
    rw [f.right_inv ha'] at h7
    rw [hyw, ← hf.apply_zero, hf.winding_apply _ h0, norm_exp_time] at h6
    rw [h7, norm_exp_time, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos a).le,
      mul_div_assoc (Real.exp a), ← h6, ← Real.exp_add, Real.exp_eq_exp] at h5
    have h8 : (2 * π / T) * (T / (2 * π)) = 1 := by
      have := Real.pi_pos
      field_simp
    refine mul_left_cancel₀ (by positivity : (2 * π / T : ℝ) ≠ 0) (h5.trans ?_)
    linear_combination (-a) * h8
  have h3 : HasDerivAt (fun a => F.backHeight (γ a).1) 0 0 := by
    have h4 := ((F.contDiff_backHeight hT).differentiable (by simp)
      (γ 0).1).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ.hasDerivAt)
    rw [hγ0, hw0] at h4
    exact h4
  have h4 := h3.unique ((((hasDerivAt_id (0 : ℝ)).mul_const (T / (2 * π))).const_add
    (F.backHeight w)).congr_of_eventuallyEq h2)
  have : 0 < T / (2 * π) := by positivity
  linarith

end SeibergWitten.HeegaardPlug.PlugField
