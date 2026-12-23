/-
The curvature of stationary solutions and the two-forms of their zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryMass
import Canon.Lemmas.SeibergWitten.LargeField.WeakPathCurvature
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel

/-!
# The curvature of stationary solutions

For larger and larger multiples of an exact field we look at stationary solutions.  Where the field
has length one, the difference of the curvature of the vacua and that of the solutions has the same
limit as the two-forms of the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.exists_tendsto_energy_sub`
-/

open EmbeddedContact Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {G : ExactField o} [MeasurableSpace M] [BorelSpace M] {P : PathSequence o} {V : Set M}
  {x : ℕ → MonopoleFloer.Field M} {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ} {y : M}

/-- **The curvature follows the zeros** where the field has length one. -/
theorem exists_tendsto_energy_sub (h : P.IsStationaryOn G V x) (hyV : y ∈ V)
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    (hy : ∀ᶠ z in 𝓝 y, G.field z ⬝ᵥ G.field z = 1) : ∃ U ∈ 𝓝 y, ∀ η : M → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → tsupport η ⊆ U → Tendsto (fun n =>
        VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n) -
          ∫ y, (η y ⬝ᵥ fun k => P.form n (0, y) ![(0, G.frame (k + 1) y), (0, G.frame (k + 2) y)])
            ∂frameVolume G.frame) atTop (𝓝 0) := by
  have hd : SeibergWitten.direction G.isFrame (fun y => G.vector (P.direction y) y) =
      P.direction := h.field_eq 0 ▸ P.direction_eq 0
  set u := fun y => G.vector (P.direction y) y
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction G.isFrame u) :=
    hd.symm ▸ P.contMDiff_direction
  have hn : ∀ y, SeibergWitten.direction G.isFrame u y ⬝ᵥ
      SeibergWitten.direction G.isFrame u y = 1 := hd.symm ▸ P.direction_self
  obtain ⟨v, hv, hv1, hvG⟩ := exists_unit_field_eventuallyEq G.contMDiff hy
  obtain ⟨W', hW', hW'v, hest⟩ := exists_abs_integral_starCurvature_le (he := G.isFrame) (u := u)
    hdir hn hv hv1 (contMDiff_const (c := (0 : Fin 3 → ℝ)))
  obtain ⟨hs, hb⟩ := h.isSteadyAt hyV hy
  obtain ⟨U₁, hU₁, h1⟩ := hs.exists_isPathOn
  obtain ⟨U₂, hU₂, D, h2⟩ := hb 1
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU₁ hU₂) hvG)
  refine ⟨O, hOo.mem_nhds hyO, fun η hη hηO => ?_⟩
  have hsame (n : ℕ) : IsSameOn (P.field n).isFrame G.isFrame
      (fun x => (P.field n).vector (P.direction x) x) u (P.field n).field v O := by
    rw [h.field_eq n]
    exact ⟨hOo, fun _ _ _ => rfl, fun _ _ => rfl, fun y hy => (hO hy).2.symm⟩
  -- the curvature of the vacua
  have hWW (y : M) (hy : y ∈ O) : W y = W' y := by
    have h3 : v =ᶠ[𝓝 y] G.field := eventually_of_mem (hOo.mem_nhds hy) fun y hy => (hO hy).2
    have h4 : G.field y ≠ 0 := fun h4 => by
      have h5 := hv1 y
      rw [h3.self_of_nhds, h4, zero_dotProduct] at h5
      exact zero_ne_one h5
    obtain ⟨a, φ, -, -, h5⟩ := exists_isVacuumAt (W := ℝ) (w := 0) (isFrameFamily_const G.isFrame)
      (isSmoothFunctionFamily_const hdir) (fun _ => hn) (isSmoothFunctionFamily_const G.contMDiff)
      (fun _ => G.codifferential_eq_zero) h4
    have h6 := h5.self_of_nhds
    rw [← hW.starCurvature_eq h4 h6]
    exact hW'v _ y ⟨h6.isSmoothField, (h6.spinorVector_eq.and h3).mono fun z hz =>
      hz.1.trans hz.2.symm, h6.dirac_eq_zero⟩
  -- a weight of the time
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let k : ℝ → ℝ := ρ.normed volume
  have hk : ContDiff ℝ ∞ k := ρ.contDiff_normed
  have hks : tsupport k ⊆ Ioo (-1) 1 := by
    rw [ρ.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := hest O 1 (max D 0) (fun t y => k t • η y) hOo one_pos
    ((hk.contMDiff.comp contMDiff_fst).smul (hη.comp contMDiff_snd)) <| by
      refine (closure_minimal (fun p hp => ?_)
        ((isClosed_tsupport k).prod (isClosed_tsupport η))).trans (prod_mono hks hηO)
      exact ⟨subset_tsupport _ fun h => hp (by simp [h]),
        subset_tsupport _ fun h => hp (by simp [h])⟩
  have key : ∀ᶠ n in atTop, |VortexLine.energy G.isFrame u η W (x n) - ∫ y, (η y ⬝ᵥ fun k =>
      P.form n (0, y) ![(0, G.frame (k + 1) y), (0, G.frame (k + 2) y)]) ∂frameVolume G.frame| ≤
        (4 * π)⁻¹ * (C / √(P.strength n)) := by
    filter_upwards [h1 1, h2, P.tendsto_strength.eventually_ge_atTop (max C 0)] with n h1 h2 hr
    have hr0 : 0 ≤ P.strength n := (le_max_right _ _).trans hr
    have hz : MonopoleFloer.IsSmoothFamily (P.path n) :=
      (h1.isPathAt 0 (by simp) y (hO hyO).1.1).smooth
    obtain ⟨σ, hσ⟩ := exists_isWindingForm hdir hn hv hz
    have h3 := hC (P.strength n) ((le_max_left _ _).trans hr) (P.path n) σ
      ((hsame n).isPathOn subset_rfl (h1.mono hr0 (le_max_right _ _) (fun y hy => (hO hy).1.1)
        le_rfl one_pos)) (by
          rw [← (hsame n).mass_eq subset_rfl]
          exact ((mass_mono (P.contMDiff_direction_field n) (P.field n).contMDiff hz hr0
            (fun y hy => (hO hy).1.2) le_rfl zero_le_one).trans h2).trans (le_max_left _ _)) hσ
    have hσt (t : ℝ) (y : M) : σ (t, y) = σ (0, y) := by
      have h4 := hσ.comp_raise t
      rw [show (fun s => P.path n (s + t)) = P.path n by rw [h.path_eq n]] at h4
      have h5 : IsSameOn G.isFrame G.isFrame u u v v univ :=
        ⟨isOpen_univ, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      have h6 := h5.eq_of_isWindingForm hdir hn hv hv1 h4 hσ (p := (0, y)) (mem_univ _)
      rwa [raise, zero_add] at h6
    let A (y : M) := W' y - MonopoleFloer.starCurvature G.isFrame u (x n).1 y
    let B (y : M) (k : Fin 3) := σ (0, y) ![(0, G.frame (k + 1) y), (0, G.frame (k + 2) y)]
    have hA : Continuous A := hW'.continuous.sub (continuous_pi fun k =>
      ((isSmoothFunctionFamily_starCurvature (a := fun t => (P.path n t).1) hdir hz.1
        k).contMDiff 0).continuous.congr fun y => by rw [h.path_eq n])
    have hB : Continuous B := continuous_pi fun k => (contMDiff_apply_of_boxForm (fun Φ W hW hΦ =>
      (hσ.contDiffOn_boxForm hdir hn hv hv1 hz hW hΦ).1) 0 0
        (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame (k + 1))
        (contMDiff_totalSpace_of_isLocalFrameOn G.isFrame (k + 2))).continuous.comp
          (continuous_const.prodMk continuous_id)
    have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (frameVolume G.frame) :=
      MonopoleFloer.integrable_frameVolume G.isFrame hf
    have hη0 (y : M) (hy : y ∉ O) : η y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (hηO h)
    have h4 : VortexLine.energy G.isFrame u η W (x n) =
        (4 * π)⁻¹ * ∫ y, η y ⬝ᵥ A y ∂frameVolume G.frame := by
      rw [VortexLine.energy]
      congr 2
      funext y
      by_cases hy : y ∈ O
      · rw [hWW y hy]
      · rw [hη0 y hy, zero_dotProduct, zero_dotProduct]
    have h5 : ∫ y, (η y ⬝ᵥ fun k => P.form n (0, y) ![(0, G.frame (k + 1) y),
        (0, G.frame (k + 2) y)]) ∂frameVolume G.frame = ∫ y, η y ⬝ᵥ B y ∂frameVolume G.frame := by
      congr 1
      funext y
      by_cases hy : y ∈ O
      · rw [← (hsame n).symm.eq_of_isWindingForm hdir hn hv hv1 hσ (P.isWindingForm n) hy]
      · rw [hη0 y hy, zero_dotProduct, zero_dotProduct]
    have h6 (t : ℝ) : ∫ y, (k t • η y) ⬝ᵥ (W' y - MonopoleFloer.starCurvature G.isFrame u
        (P.path n t).1 y - (4 * π) • fun k => σ (t, y) ![(0, G.frame (k + 1) y),
          (0, G.frame (k + 2) y)]) ∂frameVolume G.frame = k t *
        (∫ y, η y ⬝ᵥ A y ∂frameVolume G.frame - 4 * π * ∫ y, η y ⬝ᵥ B y ∂frameVolume G.frame) := by
      rw [← integral_const_mul (4 * π), ← integral_sub
        (hi (hη.continuous.dotProduct hA)) ((hi (hη.continuous.dotProduct hB)).const_mul _),
        ← integral_const_mul]
      congr 1
      funext y
      simp only [h.path_eq n, hσt t y, A, B, smul_dotProduct, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    have h7 : ∫ t, k t = 1 := ρ.integral_normed
    simp only [h6, integral_mul_const, h7, one_mul] at h3
    rw [h4, h5]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [← abs_of_pos (a := (4 * π)⁻¹) (by positivity), ← abs_mul, abs_of_pos (a := (4 * π)⁻¹)
      (by positivity), mul_sub, inv_mul_cancel_left₀ (by positivity)]
  refine squeeze_zero_norm' key ?_
  have h3 : Tendsto (fun n => C / √(P.strength n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp P.tendsto_strength)
  simpa using h3.const_mul (4 * π)⁻¹

end SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn
