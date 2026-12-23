/-
The spectral flow from a bounded term to a varying mass.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.DecreasingMass
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MassFlow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation

/-!
# The flow to an operator with a varying mass

The spectral flow of operators of Dirac type on a closed three-manifold from a bounded term to a
term close to a large varying mass is bounded by the integral of the density of the difference, up
to the logarithm of the quotient of the largest and the smallest mass.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_boundedFlow_le_mul_log`
-/

open Set MeasureTheory Manifold AffineMap
open scoped Manifold ContDiff NNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

section Line

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure X}
  {B : F →L[ℝ] F} {S T : Lp F 2 ν →L[ℝ] Lp F 2 ν} {v : Lp F 2 ν}

/-- The masses on the line from a constant to a varying mass. -/
private theorem ae_smul_add_smul_apply_sub (hT : ∀ᵐ y ∂ν, (T v : X → F) y = B (v y)) (μ : X → ℝ)
    (r s : ℝ) : ∀ᵐ y ∂ν, ((s • S + r • T) v : X → F) y - (s * μ y + r) • B (v y) =
      s • ((S v : X → F) y - μ y • B (v y)) := by
  filter_upwards [ae_add_smul_apply_sub (S := s • S) hT (fun y => s * μ y) r,
    Lp.coeFn_smul s (S v)] with y h1 h2
  rw [h1, _root_.smul_apply, h2, Pi.smul_apply, smul_sub, smul_smul]

/-- A term close to a mass is bounded by the mass. -/
private theorem norm_apply_le_of_ae (hB1 : ∀ v, ‖B v‖ = ‖v‖) {μ : X → ℝ} {c r : ℝ}
    (hμ : ∀ y, 0 ≤ μ y ∧ μ y ≤ r) (h : ∀ᵐ y ∂ν, ‖(S v : X → F) y - μ y • B (v y)‖ ≤ c * ‖v y‖) :
    ‖S v‖ ≤ (c + r) * ‖v‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (h.mono fun y h1 => ?_)
  have h2 := norm_sub_norm_le ((S v : X → F) y) (μ y • B (v y))
  rw [norm_smul, hB1, Real.norm_of_nonneg (hμ y).1] at h2
  linarith [mul_le_mul_of_nonneg_right (hμ y).2 (norm_nonneg (v y))]

end Line

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {σ : Fin 3 → F →L[ℝ] F}
  (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
  (hB' : ∀ k v, B (σ k v) = -σ k (B v)) (hB1 : ∀ v, ‖B v‖ = ‖v‖)
include hσ hB hB' hB1

/-- The flow from a constant mass to a varying mass which is larger. -/
private theorem exists_abs_boundedFlow_add_smul_le (C : ℝ≥0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ n ≠ 0, ∃ s, IsCellCover he C n s) → (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      ∀ r ≥ C', 0 < r → ∀ μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, 0 ≤ μ y ∧ μ y ≤ r) →
        (∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) → ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ y, 0 ≤ f y) → (∀ k y, |frameDeriv e k f y| ≤ K * r) → ∀ g : Y → ℝ, Continuous g →
            (∀ y, 0 ≤ g y) → ∀ S ∈ symmOps (Lp F 2 (frameVolume e)),
              (∀ v, ∀ᵐ y ∂frameVolume e, ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ K * r * ‖v y‖ ∧
                (f y < 1 →
                  ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
              ∀ T ∈ symmOps (Lp F 2 (frameVolume e)),
                (∀ v, ∀ᵐ y ∂frameVolume e, (T v : Y → F) y = B (v y)) →
                |(boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one)
                  (r • T) (S + r • T) : ℝ)| ≤ C' * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e) := by
  obtain ⟨C₀, hC₀⟩ := exists_eigenCount_le_integral (Y := Y) hσ hB hB' hB1 C K
  refine ⟨|C₀| + ⌈4 * (K + 1)⌉₊ * (8 * |C₀|), by positivity, fun {e} he hc hK' r hr hr0 μ hμ hμ1 hμ2
    f hf hf0 hf1 g hg hg0 S hS hS1 T hT hT1 => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he
  have hD := compactResolvent_diracL (F := F) hσ he isFrameChange_one
  have hN : 0 ≤ ⌈4 * (K + 1)⌉₊ * (8 * |C₀|) := by positivity
  have hI : 0 ≤ r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e :=
    mul_nonneg (by positivity) (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y))
  have hT' := smul_mem_symmOps hT r
  have h0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (v : Lp F 2 (frameVolume e)) : ∀ᵐ y ∂frameVolume e,
      ‖((s • S + r • T) v : Y → F) y - (s * μ y + r) • B (v y)‖ ≤ K * (2 * r) * ‖v y‖ ∧
        (f y < 1 → ‖((s • S + r • T) v : Y → F) y - (s * μ y + r) • B (v y)‖ ^ 2 ≤
          (s * μ y + r) ^ 2 * g y * ‖v y‖ ^ 2) := by
    filter_upwards [ae_smul_add_smul_apply_sub (S := S) (hT1 v) μ r s, hS1 v] with y h1 h2
    rw [h1, norm_smul, Real.norm_of_nonneg hs.1, mul_pow]
    refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (h2.1.trans ?_), fun hfy => ?_⟩
    · gcongr
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (h2.2 hfy) (sq_nonneg s)
      have h4 : (s * μ y) ^ 2 ≤ (s * μ y + r) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hs.1 (hμ1 y).1) (by linarith) 2
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hg0 y) (sq_nonneg ‖v y‖))
      linarith
  refine (abs_boundedFlow_le_mul_real hD hT' (add_mem_symmOps hS hT') (m := r / 4) (by positivity)
    (c := 4 * (K + 1)) (N := 8 * |C₀| * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e))
      (fun s hs => ?_) fun v => ?_).trans ?_
  · have hμs (y : Y) := mul_le_of_le_one_left (hμ1 y).1 hs.2
    have hμs' (y : Y) : 0 ≤ s * μ y := mul_nonneg hs.1 (hμ1 y).1
    have hL : lineMap (r • T) (S + r • T) s = s • S + r • T := by
      rw [lineMap_apply_module]
      module
    rw [hL]
    refine (hC₀ he hc hK' r (by linarith [le_abs_self C₀]) (2 * r) (fun y => s * μ y + r)
      ((contMDiff_const.mul hμ).add contMDiff_const) (fun y => ⟨by linarith [hμs' y],
        by linarith [hμs y, hμ1 y]⟩) (fun k y => ?_) f hf hf0 (fun k y => (hf1 k y).trans
          (by gcongr; linarith)) g hg hg0 _ (add_mem_symmOps (smul_mem_symmOps hS s) hT')
            (h0 s hs)).trans ?_
    · rw [frameDeriv_comp_real (h := fun x => s * x + r) k (hμ.mdifferentiableAt (by simp))
        (((hasDerivAt_id (μ y)).const_mul s).add_const r), mul_one, smul_eq_mul, abs_mul,
        abs_of_nonneg hs.1]
      have h1 := mul_le_mul_of_nonneg_right (hμ2 k y) hs.1
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hμ1 y).1 (hμ1 y).2 2) hs.1
      nlinarith [mul_le_of_le_one_left (sq_nonneg r) hs.2, hμs' y]
    · have h1 := mul_le_mul_of_nonneg_right (le_abs_self C₀) hI
      linarith
  · rw [_root_.add_apply, add_sub_cancel_right]
    exact (norm_apply_le_of_ae hB1 hμ1 ((hS1 v).mono fun y h1 => h1.1)).trans_eq (by ring)
  · linarith [mul_nonneg (abs_nonneg C₀) hI]

/-- The flow from a constant mass to a varying mass which is smaller. -/
private theorem exists_abs_boundedFlow_smul_le (C : ℝ≥0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ n ≠ 0, ∃ s, IsCellCover he C n s) → (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      ∀ m ≥ C', 1 ≤ m → ∀ r ≥ m, ∀ μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, m ≤ μ y ∧ μ y ≤ r) →
        (∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) → ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ y, 0 ≤ f y) → (∀ k y, |frameDeriv e k f y| ≤ K * r) → ∀ g : Y → ℝ, Continuous g →
            (∀ y, 0 ≤ g y) → ∀ S ∈ symmOps (Lp F 2 (frameVolume e)),
              (∀ v, ∀ᵐ y ∂frameVolume e, ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ K * r * ‖v y‖ ∧
                (f y < 1 →
                  ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
              ∀ T₁ ∈ symmOps (Lp F 2 (frameVolume e)),
                (∀ v, ∀ᵐ y ∂frameVolume e, (T₁ v : Y → F) y = B (v y)) →
                ∀ T ∈ symmOps (Lp F 2 (frameVolume e)), ‖T - S‖ ≤ K →
                  |(boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one)
                    (r • T₁) T : ℝ)| ≤ C' * ((Real.log (r / m) + 1) *
                      (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e)) := by
  obtain ⟨C₀, hC₀⟩ := exists_eigenCount_le_integral (Y := Y) hσ hB hB' hB1 C K
  obtain ⟨C₁, hC₁⟩ := exists_abs_boundedFlow_add_le_mul_log (Y := Y) hσ hB hB' hB1 C K
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_boundedFlow_add_smul_le (Y := Y) hσ hB hB' hB1 C hK
  refine ⟨C₂ + |C₁| + |C₀| + 4 * K, by positivity, fun {e} he hc hK' m hm hm1 r hmr μ hμ hμ1 hμ2 f
    hf hf0 hf1 g hg hg0 S hS hS1 T₁ hT₁ hT₁1 T hT hTS => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he
  have hD := compactResolvent_diracL (F := F) hσ he isFrameChange_one
  have h₀ : C₀ ≤ m := by linarith [le_abs_self C₀, abs_nonneg C₁]
  have h₁ : C₁ ≤ m := by linarith [le_abs_self C₁, abs_nonneg C₀]
  have h₂ : C₂ ≤ r := by linarith [abs_nonneg C₀, abs_nonneg C₁]
  have hKm : K ≤ m / 4 := by linarith [abs_nonneg C₀, abs_nonneg C₁]
  have hI : 0 ≤ r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e :=
    mul_nonneg (pow_nonneg (by linarith) 3) (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y))
  have hT₁' := smul_mem_symmOps hT₁ r
  have hS' := add_mem_symmOps hS hT₁'
  have h1 := hC₁ he hc hK' m h₁ r μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 S hS hS1 T₁ hT₁ hT₁1
  have h2 := hC₀ he hc hK' m h₀ r μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 S hS hS1
  have h3 := hC₂ he hc hK' r h₂ (by linarith) μ hμ (fun y => ⟨by linarith [hμ1 y], (hμ1 y).2⟩) hμ2 f
    hf hf0 hf1 g hg hg0 S hS hS1 T₁ hT₁ hT₁1
  have h4 := (Int.cast_le (R := ℝ)).2 (abs_boundedFlow_le hD hS hT (m := m / 4) (by positivity)
    fun v => (T - S).le_of_opNorm_le (hTS.trans hKm) v)
  have h5 : 0 ≤ Real.log (r / m) := Real.log_nonneg ((one_le_div (by linarith)).2 hmr)
  rw [← boundedFlow_add hD hT₁' hS' hT, ← boundedFlow_add hD hS' hS hT]
  push_cast at h4 ⊢
  refine (abs_add_le _ _).trans ((add_le_add h3 ((abs_add_le _ _).trans
    (add_le_add h1 (h4.trans h2)))).trans ?_)
  generalize r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e = I at hI ⊢
  have h7 := mul_nonneg h5 hI
  have h8 := mul_le_mul_of_nonneg_right (le_abs_self C₀) hI
  have h9 := mul_le_mul_of_nonneg_right (le_abs_self C₁) (add_nonneg h7 hI)
  have h10 := mul_nonneg (by positivity : 0 ≤ C₂ + |C₀| + 4 * K) h7
  have h11 := mul_nonneg hK hI
  linarith

/-- **The flow from a bounded term to a varying mass.** -/
theorem exists_abs_boundedFlow_le_mul_log {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) :
    ∃ C : ℝ, ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ m ≥ C, ∀ r ≥ m, ∀ μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, m ≤ μ y ∧ μ y ≤ r) →
        (∀ k y, |frameDeriv e' k μ y| ≤ μ y ^ 2 / 6) → ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ y, 0 ≤ f y) → (∀ k y, |frameDeriv e' k f y| ≤ K * r) → ∀ g : Y → ℝ, Continuous g →
            (∀ y, 0 ≤ g y) → ∀ Z ∈ symmOps (Lp F 2 (frameVolume e')),
              (∀ v, ∀ᵐ y ∂frameVolume e', ‖(Z v : Y → F) y‖ ≤ K * ‖v y‖) →
              ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
                (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ K * r * ‖v y‖ ∧
                  (f y < 1 →
                    ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
                ∀ T ∈ symmOps (Lp F 2 (frameVolume e')), ‖T - S‖ ≤ K →
                  |(boundedFlow (SeibergWitten.jetValue he' F) (diracL he' σ _ isFrameChange_one)
                    Z T : ℝ)| ≤ C * (1 + (Real.log (r / m) + 1) *
                      (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e')) := by
  by_cases hK : 0 ≤ K
  swap
  · exact ⟨0, fun {e'} he' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h =>
      absurd ((norm_nonneg _).trans h) hK⟩
  obtain ⟨N, hN⟩ := exists_isCellCover he K
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_boundedFlow_smul_le (Y := Y) hσ hB hB' hB1 N hK
  obtain ⟨C₂, hC₂⟩ := exists_abs_boundedFlow_le_integral hσ hB hB' hB1 he K
  refine ⟨C₁ + |C₂| + 1, fun {e'} he' hh m hm r hmr μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 Z hZ hZ1 S hS
    hS1 T hT hTS => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he'
  have hD := compactResolvent_diracL (F := F) hσ he' isFrameChange_one
  have hm1 : 1 ≤ m := by linarith [abs_nonneg C₂]
  have hr : 0 ≤ r := by linarith
  obtain ⟨T₁, hT₁, hT₁1⟩ := exists_mass hB he' 1
  simp only [one_smul] at hT₁1
  have hT₁' := smul_mem_symmOps hT₁ r
  have h1 := hC₁ he' (hN he' hh) hh.structureFunction_le m (by linarith [abs_nonneg C₂]) hm1 r hmr μ
    hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 S hS hS1 T₁ hT₁ hT₁1 T hT hTS
  have h2 (v) : ∀ᵐ y ∂frameVolume e', ‖((r • T₁) v : Y → F) y - r • B (v y)‖ ≤ 0 * ‖v y‖ := by
    filter_upwards [hT₁1 v, Lp.coeFn_smul r (T₁ v)] with y h5 h6
    rw [_root_.smul_apply, h6, Pi.smul_apply, h5, sub_self, norm_zero, zero_mul]
  have h3 := hC₂ he' hh r (by linarith [le_abs_self C₂]) (fun _ => 0) continuous_const
    (fun _ => ⟨le_rfl, by positivity⟩) Z hZ hZ1 _ hT₁' h2 _ hT₁' (by rwa [sub_self, norm_zero])
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero,
    add_zero, mul_one] at h3
  have h4 : 0 ≤ (Real.log (r / m) + 1) * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e') :=
    mul_nonneg (add_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 hmr)) zero_le_one)
      (mul_nonneg (by positivity) (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y)))
  rw [← boundedFlow_add hD hZ hT₁' hT, Int.cast_add]
  refine (abs_add_le _ _).trans ((add_le_add h3 h1).trans ?_)
  have h5 := mul_nonneg (by positivity : 0 ≤ |C₂| + 1) h4
  linarith [le_abs_self C₂]

end SeibergWitten.FlowAsymptotics
