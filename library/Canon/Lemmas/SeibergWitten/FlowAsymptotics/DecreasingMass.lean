/-
The spectral flow while the mass of an operator decreases.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MassCount

/-!
# A mass that decreases

The flow between two operators whose difference is a multiple of a mass is bounded by the numbers of
small eigenvalues on the way. If the mass is halved in each step, then the length of the step is at
most the mass, so the number of the steps is a logarithm.

## Main result

* `exists_abs_boundedFlow_add_le_mul_log`
-/

open Set MeasureTheory Manifold Module
open scoped Manifold ContDiff NNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

section Abstract

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j D : X →L[ℝ] 𝓗}

/-- The flow along a line on which the small eigenvalues are few, while the bound of the small
eigenvalues is halved. -/
private theorem abs_boundedFlow_add_smul_le (h : CompactResolvent j D) {S T : 𝓗 →L[ℝ] 𝓗}
    (hS : S ∈ symmOps 𝓗) (hT : T ∈ symmOps 𝓗) (hT1 : ∀ v, ‖T v‖ = ‖v‖) {m r : ℝ} (hm : 0 < m)
    (hmr : m ≤ r) {N : ℕ} (hN : ∀ t ≥ 0, ∀ s, t ≤ s → s ≤ r → eigenCount (toPMap j
      (perturbed j D (S + s • T))) (Icc (-((m + t) / 4)) ((m + t) / 4)) ≤ N) :
    (|boundedFlow j D (S + r • T) S| : ℝ) ≤ 8 * ((Real.log (r / m) + 1) * N) := by
  have hr : 0 < r := hm.trans_le hmr
  have hs (s : ℝ) : S + s • T ∈ symmOps _ := add_mem_symmOps hS (smul_mem_symmOps hT s)
  have h1 (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hst : t ≤ s) (hsr : s ≤ r) (hmt : s - t ≤ m + t) :
      |boundedFlow j D (S + s • T) (S + t • T)| ≤ 4 * N := by
    refine abs_boundedFlow_le_mul h (hs s) (hs t) (m := (m + t) / 4) (by linarith) (k := 4)
      (fun τ hτ => ?_) fun v => ?_
    · have h3 : AffineMap.lineMap (S + s • T) (S + t • T) τ = S + (s - τ * (s - t)) • T := by
        rw [AffineMap.lineMap_apply_module]
        module
      rw [h3]
      have h4 := mul_le_of_le_one_left (sub_nonneg.2 hst) hτ.2
      have h5 := mul_nonneg hτ.1 (sub_nonneg.2 hst)
      exact hN t ht _ (by linarith) (by linarith)
    · have h3 : (S + t • T) v - (S + s • T) v = (t - s) • T v := by
        simp only [_root_.add_apply, _root_.smul_apply]
        module
      rw [h3, norm_smul, hT1, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      refine mul_le_mul_of_nonneg_right (hmt.trans_eq ?_) (norm_nonneg v)
      push_cast
      ring
  have h2 (n : ℕ) : |boundedFlow j D (S + r • T) (S + (r / 2 ^ n) • T)| ≤ 4 * N * n := by
    induction n with
    | zero => simp [boundedFlow_self h (hs r)]
    | succ n ih =>
      have h3 : r / 2 ^ n = 2 * (r / 2 ^ (n + 1)) := by
        rw [pow_succ]
        field_simp
      have h4 : r / 2 ^ n ≤ r := div_le_self hr.le (one_le_pow₀ one_le_two)
      have h5 : 0 ≤ r / 2 ^ (n + 1) := by positivity
      have h6 := h1 _ h5 (r / 2 ^ n) (by linarith) h4 (by linarith)
      rw [← boundedFlow_add h (hs r) (hs (r / 2 ^ n)) (hs _)]
      refine (abs_add_le _ _).trans ((add_le_add ih h6).trans_eq ?_)
      push_cast
      ring
  have h3 : 0 ≤ Real.log (r / m) := Real.log_nonneg ((one_le_div hm).2 hmr)
  set n := ⌈2 * Real.log (r / m)⌉₊
  have h4 : (n : ℝ) < 2 * Real.log (r / m) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : r / 2 ^ n ≤ m := by
    have h6 : Real.log (r / m) ≤ n * Real.log 2 := by
      have h7 : 2 * Real.log (r / m) ≤ n := Nat.le_ceil _
      have h8 : 1 - 2⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos two_pos
      nlinarith
    rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity), div_le_iff₀ hm] at h6
    rwa [div_le_iff₀' (by positivity)]
  have h6 := h1 0 le_rfl (r / 2 ^ n) (by positivity)
    (div_le_self hr.le (one_le_pow₀ one_le_two)) (by simpa using h5)
  rw [zero_smul, add_zero] at h6
  have h7 := boundedFlow_add h (hs r) (hs (r / 2 ^ n)) hS
  have h8 : |boundedFlow j D (S + r • T) S| ≤ 4 * N * n + 4 * N :=
    h7 ▸ (abs_add_le _ _).trans (add_le_add (h2 n) h6)
  have h9 : (|boundedFlow j D (S + r • T) S| : ℝ) ≤ 4 * N * n + 4 * N := mod_cast h8
  have h10 := mul_le_mul_of_nonneg_left h4.le (by positivity : 0 ≤ 4 * (N : ℝ))
  linarith

end Abstract

/-- Adding a multiple of the mass to an operator and to its mass. -/
theorem ae_add_smul_apply_sub {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure X} {B : F →L[ℝ] F} {S T : Lp F 2 ν →L[ℝ] Lp F 2 ν} {v : Lp F 2 ν}
    (hT : ∀ᵐ y ∂ν, (T v : X → F) y = B (v y)) (μ : X → ℝ) (s : ℝ) : ∀ᵐ y ∂ν,
      ((S + s • T) v : X → F) y - (μ y + s) • B (v y) = (S v : X → F) y - μ y • B (v y) := by
  filter_upwards [hT, Lp.coeFn_add (S v) (s • T v), Lp.coeFn_smul s (T v)] with y h1 h2 h3
  rw [_root_.add_apply, _root_.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h1, add_smul,
    add_sub_add_right_eq_sub]

/-- **A mass that decreases** changes the flow by the number of small eigenvalues. -/
theorem exists_abs_boundedFlow_add_le_mul_log {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {σ : Fin 3 → F →L[ℝ] F}
    (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (hB' : ∀ k v, B (σ k v) = -σ k (B v)) (hB1 : ∀ v, ‖B v‖ = ‖v‖) (C : ℝ≥0) (K : ℝ) :
    ∃ C' : ℝ, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ n ≠ 0, ∃ s, IsCellCover he C n s) → (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      ∀ m ≥ C', ∀ r, ∀ μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, m ≤ μ y ∧ μ y ≤ r) →
        (∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) → ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ y, 0 ≤ f y) → (∀ k y, |frameDeriv e k f y| ≤ K * r) → ∀ g : Y → ℝ, Continuous g →
            (∀ y, 0 ≤ g y) → ∀ S ∈ symmOps (Lp F 2 (frameVolume e)),
              (∀ v, ∀ᵐ y ∂frameVolume e, ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ K * r * ‖v y‖ ∧
                (f y < 1 →
                  ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
              ∀ T ∈ symmOps (Lp F 2 (frameVolume e)),
                (∀ v, ∀ᵐ y ∂frameVolume e, (T v : Y → F) y = B (v y)) →
                |(boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one)
                  (S + r • T) S : ℝ)| ≤
                    C' * ((Real.log (r / m) + 1) * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e)) := by
  obtain ⟨C₀, hC₀⟩ := exists_eigenCount_le_integral (Y := Y) hσ hB hB' hB1 C K
  refine ⟨1 + 64 * |C₀|, fun {e} he hc hK m hm r μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 S hS hSw T hT
    hTB => ?_⟩
  have hm0 : 1 ≤ m := by linarith [abs_nonneg C₀]
  have := completeSpace_frameSobolevJets (V := F) he
  have hD := compactResolvent_diracL (F := F) hσ he isFrameChange_one
  obtain h0 | ⟨⟨x⟩⟩ := isEmpty_or_nonempty Y
  · have : Subsingleton (Lp F 2 (frameVolume e)) :=
      ⟨fun v w => Lp.ext (ae_of_all _ fun y => isEmptyElim y)⟩
    rw [show S + r • T = S from Subsingleton.elim _ _, boundedFlow_self hD hS]
    simp [Measure.eq_zero_of_isEmpty]
  have hmr : m ≤ r := (hμ1 x).1.trans (hμ1 x).2
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x 0 0 0)
  have hI : 0 ≤ r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e :=
    mul_nonneg (pow_nonneg (by linarith) 3)
      (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y))
  refine (abs_boundedFlow_add_smul_le hD hS hT (fun v => ?_) (by linarith) hmr (N :=
    ⌊8 * |C₀| * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e)⌋₊) fun t ht s hst hsr => ?_).trans ?_
  · rw [Lp.norm_def, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      ((hTB v).mono fun y h1 => by rw [h1, hB1]))
  · refine Nat.le_floor ((hC₀ he hc hK (m + t) (by linarith [le_abs_self C₀, abs_nonneg C₀]) (2 * r)
      (fun y => μ y + s) (hμ.add contMDiff_const) (fun y => ⟨by linarith [hμ1 y],
        by linarith [hμ1 y]⟩) (fun k y => ?_) f hf hf0 (fun k y => (hf1 k y).trans (by nlinarith)) g
          hg hg0 (S + s • T) (add_mem_symmOps hS (smul_mem_symmOps hT s)) fun v => ?_).trans ?_)
    · rw [frameDeriv_fun_add e k (hμ.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        frameDeriv_fun_const, add_zero]
      have h1 := hμ1 y
      exact (hμ2 k y).trans (by nlinarith)
    · filter_upwards [hSw v, ae_add_smul_apply_sub (hTB v) μ s] with y h1 h2
      have h3 := hμ1 y
      have h4 := hg0 y
      rw [h2]
      refine ⟨h1.1.trans ?_, fun hfy => (h1.2 hfy).trans ?_⟩
      · gcongr
        linarith
      · gcongr
        · linarith
        · linarith
    · linarith [mul_le_mul_of_nonneg_right (le_abs_self C₀) hI]
  · have h1 : 0 ≤ Real.log (r / m) := Real.log_nonneg ((one_le_div (by linarith)).2 hmr)
    have h2 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity :
      0 ≤ 8 * |C₀| * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e))) (by linarith :
        0 ≤ Real.log (r / m) + 1)
    have h3 := mul_nonneg (by linarith : 0 ≤ Real.log (r / m) + 1) hI
    linarith

end SeibergWitten.FlowAsymptotics
