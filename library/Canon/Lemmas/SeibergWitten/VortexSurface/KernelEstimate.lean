/-
The kernel of the linearised Seiberg-Witten equations at a trajectory of index one.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.NearKernel
import Canon.Lemmas.SeibergWitten.VortexSurface.TrajectoryKernel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The kernel at a trajectory of index one

Near vortices along a surface let there be a trajectory of index one between monopoles. Its velocity
spans the kernel of the linearised Seiberg-Witten equations. So a field that is nearly orthogonal to
the values of the formal adjoint is near a multiple of the velocity, and it is small if its product
with a field that is not orthogonal to the velocity is so.

## Main result

* `SeibergWitten.VortexSurface.exists_pathMean_le_of_flow_eq_one`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The last step: `G` spans the kernel of an operator, up to small errors. -/
private theorem mul_norm_mul_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F G W : H} {B η θ : ℝ} (hG : G ≠ 0) (hB : 0 ≤ B) (hη : 4 * η ≤ θ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (h : θ * ‖W‖ * ‖G‖ ≤ |⟪W, G⟫|)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ‖F - c • G‖ ≤ B + η * (‖F‖ + B) + ε) :
    θ * ‖W‖ * ‖F‖ ≤ 8 * (‖W‖ * B + |⟪W, F⟫|) := by
  rcases eq_or_ne W 0 with rfl | hW
  · simp
  have hW0 := norm_pos_iff.2 hW
  have hG0 := norm_pos_iff.2 hG
  have hθ1 : θ ≤ 1 := by
    have h1 := h.trans (abs_real_inner_le_norm W G)
    rw [mul_assoc] at h1
    exact (mul_le_iff_le_one_left (mul_pos hW0 hG0)).1 h1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ := hF (ε / (4 * ‖W‖)) (by positivity)
  have hθ0 : 0 ≤ θ := (mul_nonneg (by norm_num) hη0).trans hη
  have h1 : ‖F‖ ≤ ‖F - c • G‖ + |c| * ‖G‖ := by
    simpa [norm_smul] using norm_add_le (F - c • G) (c • G)
  have h2 : |c| * |⟪W, G⟫| ≤ |⟪W, F⟫| + ‖W‖ * ‖F - c • G‖ := by
    rw [← abs_mul, ← real_inner_smul_right]
    have h3 : ⟪W, c • G⟫ = ⟪W, F⟫ - ⟪W, F - c • G⟫ := by rw [inner_sub_right, sub_sub_cancel]
    rw [h3]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm _ _))
  have h3 : θ * ‖W‖ * ‖F‖ ≤ 2 * ‖W‖ * ‖F - c • G‖ + |⟪W, F⟫| := by
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hθ0 hW0.le)
    have h5 := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    have h6 := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hW0.le (norm_nonneg (F - c • G)))
    linarith
  have h4 := mul_le_mul_of_nonneg_left hc hW0.le
  have h5 : ‖W‖ * (ε / (4 * ‖W‖)) = ε / 4 := by field_simp
  have h6 := mul_le_mul_of_nonneg_right hη (mul_nonneg hW0.le (norm_nonneg F))
  have h7 := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hW0.le hB)
  have h8 := abs_nonneg ⟪W, F⟫
  linarith

section Datum

variable (D : SliceDatum)

/-- **The kernel at a trajectory of index one.** A field that is nearly orthogonal to the values of
the adjoint equations is near a multiple of the velocity. So it is bounded by its product with a
field `W` that is not orthogonal to the velocity. -/
theorem exists_pathMean_le_of_flow_eq_one : ∃ N : ℝ, 1 ≤ N ∧ ∀ θ τ : ℝ, 0 < θ → 0 < τ →
    N * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (ρ r : ℝ) (v b : D.Slice → Fin 3 → ℝ) (m : ℝ → D.Slice → Fin 3 → ℝ)
      (χ γ : ℝ → D.Slice → ℝ) (A φ A' φ' : ℝ → D.Slice → ℍ[ℝ]) (V W G : ℝ → D.Slice → SpinorPair)
      (x y : MonopoleFloer.Field D.Slice)
      (hq : IsTame D.isLocalFrameOn D.field (perturbation v b r)), ρ₀ ≤ ρ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → (∀ p, v p ⬝ᵥ v p = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × D.Slice => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × D.Slice => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × D.Slice => V p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => γ p.1 p.2) →
      (∀ l, ∃ B, ∀ t p, ‖pathDerivs D.frame A l t p‖ ≤ B ∧ ‖pathDerivs D.frame φ l t p‖ ≤ B ∧
        ‖pathDerivs D.frame V l t p‖ ≤ B) →
      IsUniformlyOnto D.isLocalFrameOn D.field (fun _ => v) m τ ρ χ A φ →
      IsSlowlySmall D.isLocalFrameOn D.field (fun _ => v) m τ ρ χ V →
      A' = (fun t p => A t p - 2 * star (V t p).fst) → φ' = (fun t p => φ t p + (V t p).snd) →
      (∀ z ∈ ({x, y} : Set (MonopoleFloer.Field D.Slice)),
        FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field (perturbation v b r) z ∧
        MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (perturbation v b r)
          (blowUp D.frame z)) →
      (∀ t p, deriv (fun s => γ s p) t = (A' t p).re / 2) →
      FurtherProofs.MonopoleKnot.IsFlowLine D.isLocalFrameOn D.field (perturbation v b r) x y
        (fun t => gaugeField D.isLocalFrameOn D.field (fun p => exp (γ t p * I))
          (fun p => imPart (A' t p), φ' t)) → (D.perturb hq).flow x y = 1 →
      G = (fun t p => extendedSection (0, gradient D.isLocalFrameOn D.field (perturbation v b r)
        (fun p => imPart (A' t p), φ' t)) p) → IsTestField Set.univ W →
      θ * pathMean D.frame W * pathMean D.frame G ≤
        |∫ p : ℝ × D.Slice, ⟪W p.1 p.2, G p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame))| →
      ∀ (F : ℝ → D.Slice → SpinorPair) (B : ℝ), IsTestField Set.univ F → 0 ≤ B →
        (∀ U : ℝ → D.Slice → SpinorPair, IsTestField Set.univ U →
          |∫ p : ℝ × D.Slice, ⟪F p.1 p.2, pathHessian D.isLocalFrameOn D.field (-1) A φ U p.1 p.2⟫
            ∂(volume.prod (frameVolume D.frame))| ≤
            B * pathMean D.frame (pathHessian D.isLocalFrameOn D.field (-1) A φ U)) →
        θ * pathMean D.frame W * pathMean D.frame F ≤ 8 * (pathMean D.frame W * B +
          |∫ p : ℝ × D.Slice, ⟪W p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame))|) := by
  obtain ⟨N, hN1, hN⟩ := exists_isUniformlyOnto_add (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero
  refine ⟨8 * (N + 2), by linarith, fun θ τ hθ hτ hNτ => ?_⟩
  obtain ⟨ρ₁, h1⟩ := hN τ hτ (by nlinarith)
  obtain ⟨ρ₂, h2⟩ : ∃ ρ₂ : ℝ, ∀ ρ, ρ₂ ≤ ρ → 12 * ρ ^ (-(1 / 8) : ℝ) ≤ min (θ / 4) 1 := by
    have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 12
    rw [mul_zero] at h3
    exact Filter.eventually_atTop.1 (h3.eventually (Iic_mem_nhds (lt_min (by positivity) one_pos)))
  refine ⟨max (max ρ₁ ρ₂) 1, fun ρ r v b m χ γ A φ A' φ' V W G x y hq hρ hv hv1 hb hA hφ hV hγ hB
    h hVs hA' hφ' hxy hγA hz hflow hG hW hWG F B hF hB0 hFB => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hvs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => v p.2 :=
    hv.comp contMDiff_snd
  have h3 := h1 ρ (fun _ => v) m χ A φ V (((le_max_left _ _).trans (le_max_left _ _)).trans hρ) hvs
    (fun _ => hv1) hA hφ hV hB h hVs
  rw [← hA', ← hφ'] at h3
  obtain ⟨K, hK⟩ := hB []
  have hA1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A' p.1 p.2 :=
    hA' ▸ contMDiff_sub_two_mul_star_fst hA hV
  have hφ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ' p.1 p.2 :=
    hφ' ▸ contMDiff_add_snd hφ hV
  have hK1 (t : ℝ) (p : D.Slice) : ‖A' t p‖ ≤ 3 * K ∧ ‖φ' t p‖ ≤ 3 * K := by
    rw [hA', hφ']
    exact norm_sub_two_mul_star_fst_le (hK t p)
  -- the kernel at the trajectory
  obtain ⟨hG1, hG2, K₂, hG3⟩ := exists_pathMean_sub_le (D := D.perturb hq)
    (a := perturbation v b r 0) rfl (hxy x (by simp)) (hxy y (by simp)) hflow hA1 hφ1 hγ hγA hz
    fun F hF ε hε => by
      obtain ⟨w, hw, -, hw'⟩ := exists_isTestField_of_forall_le (he := D.isLocalFrameOn)
        D.contMDiff_field D.field_ne_zero hA1 hφ1 hK1 hF (mul_nonneg (by positivity)
          (add_nonneg (pathMean_nonneg _) (mul_nonneg (by positivity) (pathMean_nonneg _))))
            (fun U hU => h3.abs_inner_le F U hF hU) hε
      exact ⟨w, hw, hw'⟩
  -- the classes in `L²`
  have hn {f : ℝ → D.Slice → SpinorPair} (hf : MemLp (fun p : ℝ × D.Slice => f p.1 p.2) 2
      (volume.prod (frameVolume D.frame))) : pathMean D.frame f = ‖hf.toLp _‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      FurtherProofs.PropertyP.norm_sq_eq_integral hf.coeFn_toLp, pathMean]
  have hi {f g : ℝ → D.Slice → SpinorPair} (hf : MemLp (fun p : ℝ × D.Slice => f p.1 p.2) 2
      (volume.prod (frameVolume D.frame))) (hg : MemLp (fun p : ℝ × D.Slice => g p.1 p.2) 2
        (volume.prod (frameVolume D.frame))) : ∫ p : ℝ × D.Slice, ⟪f p.1 p.2, g p.1 p.2⟫
          ∂(volume.prod (frameVolume D.frame)) = ⟪hf.toLp _, hg.toLp _⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h4 h5
    rw [h4, h5]
  have hFm := hF.isCompactPath.memLp D.isLocalFrameOn 2
  have hWm := hW.isCompactPath.memLp D.isLocalFrameOn 2
  have hGm : MemLp (fun p : ℝ × D.Slice => G p.1 p.2) 2 (volume.prod (frameVolume D.frame)) := by
    rw [hG]
    exact hG1
  have hG0 : 0 < pathMean D.frame G := by
    rw [hG]
    exact hG2
  rw [hi hWm hGm, hn hWm, hn hGm] at hWG
  rw [hn hWm, hn hFm, hi hWm hFm]
  have hη : 12 * ρ ^ (N * τ + 2 * τ - 1 / 4) ≤ min (θ / 4) 1 := by
    refine le_trans ?_ (h2 ρ (((le_max_right _ _).trans (le_max_left _ _)).trans hρ))
    gcongr
    linarith
  refine mul_norm_mul_norm_le (η := 12 * ρ ^ (N * τ + 2 * τ - 1 / 4)) ?_ hB0
    (by linarith [min_le_left (θ / 4) 1]) (by positivity) (hη.trans (min_le_right _ _)) hWG
    fun ε hε => ?_
  · rw [← norm_pos_iff, ← hn hGm]
    exact hG0
  obtain ⟨k, hk, hk1, hk2⟩ := exists_isTestField_near D.contMDiff_field D.field_ne_zero
    hvs.continuous (fun _ => hv1) hV h hVs hρ1 hτ.le hA hφ hK hA' hφ' h3 hF hB0 hFB
    (by positivity : 0 < ε / (1 + |K₂|))
  obtain ⟨c, hc⟩ := hG3 k hk
  refine ⟨c, ?_⟩
  have hkm := hk.isCompactPath.memLp D.isLocalFrameOn 2
  have h4 : pathMean D.frame (fun t p => F t p - k t p) = ‖hFm.toLp _ - hkm.toLp _‖ := by
    rw [← MemLp.toLp_sub]
    exact hn (hFm.sub hkm)
  have h5 : pathMean D.frame (fun t p => k t p - c • G t p) = ‖hkm.toLp _ - c • hGm.toLp _‖ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    exact hn (hkm.sub (hGm.const_smul c))
  rw [← hn hFm]
  have h6 := norm_sub_le_norm_sub_add_norm_sub (hFm.toLp _) (hkm.toLp _) (c • hGm.toLp _)
  have h7 : pathMean D.frame (fun t p => k t p - c • G t p) ≤ |K₂| * (ε / (1 + |K₂|)) := by
    rw [hG]
    exact hc.trans (mul_le_mul (le_abs_self K₂) hk2 (pathMean_nonneg _) (abs_nonneg K₂))
  have h8 : |K₂| * (ε / (1 + |K₂|)) + ε / (1 + |K₂|) = ε := by field_simp; exact add_comm _ _
  linarith

end Datum

end SeibergWitten.VortexSurface
