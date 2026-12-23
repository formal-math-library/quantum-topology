/-
The value at the centre of a small ball of solutions of scalar equations on the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BallCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.BallEnergy

/-!
# The value at the centre of a small ball

On the product of the line with a closed framed three-manifold let `x` solve a scalar equation of
second order up to a small error, and let `p` be its gradient, up to an error. Then the values of
`x` and `p` at the centre of a small ball are bounded by their square integral over the ball, if the
values are not much larger elsewhere in the ball.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_sq_le_of_ball`: the bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem sq_le_of_pow_four_le {C₀ σ L m β A : ℝ} (hC₀ : 0 < C₀) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hQ : C₀ * σ * (512 * (8 * L + 1) + 8192 * L ^ 2) ≤ 1 / 2) (hA : 0 ≤ A)
    (h : m ^ 4 ≤ C₀ * (64 * m ^ 2 * A / σ ^ 4 + σ * (512 * m ^ 3 * (8 * L * m + 2 * β)) +
      σ ^ 2 * (64 * m ^ 2 * (8 * L * m + 2 * β) ^ 2))) :
    m ^ 2 ≤ 2 * C₀ * (64 / σ ^ 4 + 1024) * (A + β ^ 2) := by
  have h0 : 0 ≤ 2 * C₀ * (64 / σ ^ 4 + 1024) * (A + β ^ 2) := by positivity
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using h0
  have hm2 : 0 < m ^ 2 := by positivity
  have h1 : m ^ 2 ≤ C₀ * (64 / σ ^ 4 * A + σ * (512 * (m * (8 * L * m + 2 * β))) +
      σ ^ 2 * (64 * (8 * L * m + 2 * β) ^ 2)) := by
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans_eq ?_)) hm2 <;> ring
  have h2 : m * (8 * L * m + 2 * β) ≤ (8 * L + 1) * m ^ 2 + β ^ 2 := by
    nlinarith [sq_nonneg (m - β)]
  have h3 : (8 * L * m + 2 * β) ^ 2 ≤ 128 * L ^ 2 * m ^ 2 + 8 * β ^ 2 := by
    nlinarith [sq_nonneg (8 * L * m - 2 * β)]
  have h4 : σ ^ 2 * (64 * (8 * L * m + 2 * β) ^ 2) ≤
      σ * (64 * (128 * L ^ 2 * m ^ 2 + 8 * β ^ 2)) := by
    refine mul_le_mul ?_ (by linarith) (by positivity) hσ.le
    nlinarith
  have h5 : σ * (512 * (m * (8 * L * m + 2 * β))) ≤
      σ * (512 * ((8 * L + 1) * m ^ 2 + β ^ 2)) := by gcongr
  have h6 := mul_le_mul_of_nonneg_right hQ hm2.le
  have h7 : C₀ * σ * β ^ 2 ≤ C₀ * β ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg β)
    nlinarith
  have h8 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right h5 (64 / σ ^ 4 * A)) h4) hC₀.le
  have h9 : 0 ≤ C₀ * (64 / σ ^ 4) * β ^ 2 := by positivity
  have h10 : 0 ≤ C₀ * A := by positivity
  have h11 : 2 * C₀ * (64 / σ ^ 4 + 1024) * (A + β ^ 2) = 2 * (C₀ * (64 / σ ^ 4 * A)) +
    2 * (C₀ * (64 / σ ^ 4) * β ^ 2) + 2048 * (C₀ * A) + 2048 * (C₀ * β ^ 2) := by ring
  rw [h11]
  linarith

/-- A one-form and a function as a pair of quaternions. -/
private def coePair (q : ℍ[ℝ]) (a : ℝ) : SpinorPair := WithLp.toLp 2 (q, (a : ℍ[ℝ]))

private theorem norm_coePair_sq (q : ℍ[ℝ]) (a : ℝ) : ‖coePair q a‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 := by
  rw [coePair, WithLp.prod_norm_sq_eq_of_L2]
  change _ + ‖(a : ℍ[ℝ])‖ ^ 2 = _
  rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  rfl

private theorem norm_toLp_le (a b : ℍ[ℝ]) : ‖(WithLp.toLp 2 (a, b) : SpinorPair)‖ ≤ ‖a‖ + ‖b‖ := by
  have h := norm_add_le (WithLp.toLp 2 (a, 0) : SpinorPair) (WithLp.toLp 2 (0, b))
  rwa [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
    zero_add] at h

/-- The map to pairs is linear. -/
private theorem exists_coePair_eq (ρ : ℝ) : ∃ (F₁ : ℍ[ℝ] →L[ℝ] SpinorPair)
    (F₂ : ℝ →L[ℝ] SpinorPair), ∀ q a, coePair q (ρ * a) = F₁ q + F₂ a := by
  refine ⟨((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm :
    ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L .inl ℝ ℍ[ℝ] ℍ[ℝ],
      .toSpanSingleton ℝ (WithLp.toLp 2 (0, (ρ : ℍ[ℝ]))), fun q a => ?_⟩
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [coePair]
  · ext <;> simp [coePair, mul_comm]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

private theorem contMDiff_coePair {p : ℝ → Y → ℍ[ℝ]} {x : ℝ → Y → ℝ} (ρ : ℝ)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2))
    (hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun z : ℝ × Y => coePair (p z.1 z.2) (ρ * x z.1 z.2) := by
  obtain ⟨F₁, F₂, hF⟩ := exists_coePair_eq ρ
  simp only [hF]
  exact (F₁.contMDiff.comp hp).add (F₂.contMDiff.comp hx)

/-- The first-order operator on a one-form and a function with a cut-off. -/
private theorem sum_symbolBilin_smul_coePair {p : ℝ → Y → ℍ[ℝ]} {x ψ : ℝ → Y → ℝ} (ρ : ℝ)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2))
    (hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => ψ z.1 z.2)) (t : ℝ) (y : Y) :
    ∑ k, symbolBilin 1 (unit k)
      (pathDeriv e (fun t y => ψ t y ^ 3 • coePair (p t y) (ρ * x t y)) t y (unit k)) =
        symbolBilin 1 ((3 * ψ t y ^ 2) • pathGradient e ψ t y) (coePair (p t y) (ρ * x t y)) +
          ψ t y ^ 3 • WithLp.toLp 2 (∑ k, unit k * pathDeriv e p t y (unit k),
            ρ • star (pathGradient e x t y)) := by
  obtain ⟨F₁, F₂, hF⟩ := exists_coePair_eq ρ
  have h1 (h : ℍ[ℝ]) : pathDeriv e (fun t y => coePair (p t y) (ρ * x t y)) t y h =
      WithLp.toLp 2 (pathDeriv e p t y h, ((ρ * pathDeriv e x t y h : ℝ) : ℍ[ℝ])) := by
    have h2 := pathDeriv_comp (e := e) (hp.mdifferentiableAt (x := (t, y)) (by simp))
      F₁.differentiableAt h
    have h3 := pathDeriv_comp (e := e) (hx.mdifferentiableAt (x := (t, y)) (by simp))
      F₂.differentiableAt h
    rw [ContinuousLinearMap.fderiv] at h2 h3
    simp only [hF]
    refine (pathDeriv_add ((F₁.contMDiff.comp hp).mdifferentiableAt (by simp))
      ((F₂.contMDiff.comp hx).mdifferentiableAt (by simp)) h).trans ?_
    rw [h2, h3, ← hF]
    rfl
  have h2 (k : Fin 4) := pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) (f := fun t y => ψ t y ^ 3)
    (g := fun t y => coePair (p t y) (ρ * x t y)) ((hψ.pow 3).mdifferentiableAt (x := (t, y))
      (by simp)) ((contMDiff_coePair ρ hp hx).mdifferentiableAt (by simp)) (unit k)
  simp only [ContinuousLinearMap.lsmul_apply, h1] at h2
  have h3 : ∑ k, symbolBilin 1 (unit k) (WithLp.toLp 2 (pathDeriv e p t y (unit k),
      ((ρ * pathDeriv e x t y (unit k) : ℝ) : ℍ[ℝ]))) =
        WithLp.toLp 2 (∑ k, unit k * pathDeriv e p t y (unit k),
          ρ • star (pathGradient e x t y)) := by
    have h4 : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
    simp only [Fin.sum_univ_four, symbolBilin_apply, pathSymbol, pathGradient, h4]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h4 := pathGradient_pow (e := e) (hψ.mdifferentiableAt (x := (t, y)) (by simp)) 3
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at h4
  simp only [h2, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h3, ← h4]
  congr 1
  simp only [pathGradient, map_sum, map_smul, sum_apply, smul_apply]

/-- The size of the first-order operator on a one-form and a function with a cut-off. -/
private theorem norm_sum_symbolBilin_le {p : ℝ → Y → ℍ[ℝ]} {x ψ : ℝ → Y → ℝ}
    {K c C₁ ρ β r m f : ℝ} (hρ1 : 1 ≤ ρ) (hr : 0 < r) (hrρ : r * ρ ≤ 1) (hm : 0 ≤ m) (hβ : 0 ≤ β)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2))
    (hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => ψ z.1 z.2)) (t : ℝ) (y : Y)
    (hf0 : 0 ≤ f) (h3 : 0 ≤ ψ t y) (h4 : ψ t y ≤ 1) (h5 : ‖pathGradient e ψ t y‖ ≤ C₁ / r)
    (h6 : ψ t y ≠ 0 → f ≤ K * ρ ∧ ‖p t y - star (pathGradient e x t y)‖ ≤ β ∧
      ‖∑ k, unit k * pathDeriv e p t y (unit k) - (f ^ 2 * x t y : ℝ)‖ ≤
        ρ * β + c * (‖p t y‖ + |x t y|) ∧ ‖coePair (p t y) (ρ * x t y)‖ ≤ 8 * m) :
    ‖ψ t y ^ 3 • coePair (p t y) (ρ * x t y)‖ ≤ 8 * m ∧ ‖∑ k, symbolBilin 1 (unit k)
      (pathDeriv e (fun t y => ψ t y ^ 3 • coePair (p t y) (ρ * x t y)) t y (unit k))‖ ≤
        1 / r * ((K ^ 2 + 2 * |c| + 1 + 3 * |C₁|) * (8 * m) + 2 * β) := by
  rw [sum_symbolBilin_smul_coePair ρ hp hx hψ]
  by_cases hz : ψ t y = 0
  · simp only [hz]
    refine ⟨by simpa using hm, ?_⟩
    simpa using by positivity
  obtain ⟨hf, h1, h2, c1⟩ := h6 hz
  have c0 := norm_coePair_sq (p t y) (ρ * x t y)
  set V := coePair (p t y) (ρ * x t y)
  have c2 : ‖p t y‖ ≤ ‖V‖ := le_of_sq_le_sq (by linarith [sq_nonneg (ρ * x t y)]) (norm_nonneg _)
  have c3 : ρ * |x t y| ≤ ‖V‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [c0, mul_pow, sq_abs, ← mul_pow]
    linarith [sq_nonneg ‖p t y‖]
  have c4 : |x t y| ≤ ρ * |x t y| := le_mul_of_one_le_left (abs_nonneg _) hρ1
  have c5 : ψ t y ^ 3 ≤ 1 := pow_le_one₀ h3 h4
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h3 3)]
    exact (mul_le_of_le_one_left (norm_nonneg _) c5).trans c1
  have d1 : ‖pathGradient e x t y‖ ≤ ‖p t y‖ + β := by
    have h7 := norm_sub_le (p t y) (p t y - star (pathGradient e x t y))
    rw [sub_sub_cancel, norm_star] at h7
    linarith
  have d2 : ‖∑ k, unit k * pathDeriv e p t y (unit k)‖ ≤
      K ^ 2 * ρ * (8 * m) + (ρ * β + 2 * |c| * (8 * m)) := by
    have h7 := norm_add_le (((f ^ 2 * x t y : ℝ) : ℍ[ℝ]))
      (∑ k, unit k * pathDeriv e p t y (unit k) - ((f ^ 2 * x t y : ℝ) : ℍ[ℝ]))
    rw [add_sub_cancel, Quaternion.norm_coe, norm_mul, norm_pow, Real.norm_of_nonneg hf0,
      Real.norm_eq_abs] at h7
    refine h7.trans (add_le_add ?_ (h2.trans (add_le_add_right ?_ _)))
    · have h8 : f ^ 2 ≤ (K * ρ) ^ 2 := pow_le_pow_left₀ hf0 hf 2
      calc f ^ 2 * |x t y| ≤ (K * ρ) ^ 2 * |x t y| := by gcongr
        _ = K ^ 2 * ρ * (ρ * |x t y|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (c3.trans c1) (by positivity)
    · have h8 : ‖p t y‖ + |x t y| ≤ 2 * (8 * m) := by linarith
      calc c * (‖p t y‖ + |x t y|) ≤ |c| * (‖p t y‖ + |x t y|) := by gcongr; exact le_abs_self c
        _ ≤ |c| * (2 * (8 * m)) := by gcongr
        _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [symbolBilin_apply, norm_pathSymbol (.inl rfl), norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg h3 3), Real.norm_of_nonneg (by positivity)]
  have e1 : 3 * ψ t y ^ 2 * ‖pathGradient e ψ t y‖ * ‖V‖ ≤ 3 * |C₁| / r * (8 * m) := by
    have h7 : ψ t y ^ 2 ≤ 1 := pow_le_one₀ h3 h4
    have h8 : ‖pathGradient e ψ t y‖ ≤ |C₁| / r := h5.trans
      (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
    calc _ ≤ 3 * 1 * (|C₁| / r) * (8 * m) := by gcongr
      _ = _ := by ring
  have e2 : ψ t y ^ 3 * ‖(WithLp.toLp 2 (∑ k, unit k * pathDeriv e p t y (unit k),
      ρ • star (pathGradient e x t y)) : SpinorPair)‖ ≤
        ρ * ((K ^ 2 + 2 * |c| + 1) * (8 * m) + 2 * β) := by
    refine (mul_le_of_le_one_left (norm_nonneg _) c5).trans ((norm_toLp_le _ _).trans ?_)
    rw [norm_smul, norm_star, Real.norm_of_nonneg (by linarith)]
    have e3 := mul_le_mul_of_nonneg_left (d1.trans (add_le_add_left (c2.trans c1) β))
      (by linarith : 0 ≤ ρ)
    have e4 : 2 * |c| * (8 * m) ≤ ρ * (2 * |c| * (8 * m)) :=
      le_mul_of_one_le_left (by positivity) hρ1
    linarith
  have e3 : ρ ≤ 1 / r := (le_div_iff₀ hr).2 (by linarith)
  have e4 : 3 * |C₁| / r * (8 * m) = 1 / r * (3 * |C₁| * (8 * m)) := by ring
  have e5 := mul_le_mul_of_nonneg_right e3
    (by positivity : 0 ≤ (K ^ 2 + 2 * |c| + 1) * (8 * m) + 2 * β)
  linarith

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- The integral of a fourth power over a slab. -/
private theorem integral_norm_pow_four_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W : ℝ → Y → SpinorPair}
    {M a b : ℝ} (hW : IsTestField Set.univ W) (hab : a ≤ b) (hM : ∀ t y, ‖W t y‖ ≤ M) :
    ∫ t in a..b, ∫ y, ‖W t y‖ ^ 4 ∂frameVolume e ≤
      M ^ 2 * ∫ z : ℝ × Y, ‖W z.1 z.2‖ ^ 2 ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Integrable (fun z : ℝ × Y => ‖W z.1 z.2‖ ^ 4) (volume.prod (frameVolume e)) :=
    (hW.1.continuous.norm.pow 4).integrable_of_hasCompactSupport
      (hW.2.1.mono fun z hz h => hz (by simp [show W z.1 z.2 = 0 from h]))
  rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
  refine (setIntegral_le_integral h1.integral_prod_left (ae_of_all _ fun t =>
    integral_nonneg fun y => by positivity)).trans ?_
  rw [← integral_prod _ h1]
  refine integral_mono h1 ((hW.integrable_norm_sq he).const_mul _) fun z => ?_
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM z.1 z.2) 2)
    (sq_nonneg ‖W z.1 z.2‖)
  calc _ = ‖W z.1 z.2‖ ^ 2 * ‖W z.1 z.2‖ ^ 2 := by ring
    _ ≤ _ := h2

/-- The value at the centre of a small ball, with a free length. -/
private theorem exists_norm_pow_four_le_of_ball
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c C₁ : ℝ) :
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ (ρ β r s m : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (x ψ : ℝ → Y → ℝ) (t₀ : ℝ)
      (y₀ : Y), 1 ≤ ρ → 0 < r → r * ρ ≤ 1 → 0 < s → s ≤ s₀ → 0 ≤ m → 0 ≤ β →
      m ^ 2 = ‖p t₀ y₀‖ ^ 2 + (ρ * x t₀ y₀) ^ 2 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      IsTestField Set.univ ψ → ψ t₀ y₀ = 1 → (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧
        ‖pathGradient e ψ t y‖ ≤ C₁ / r) → (∀ t y, ψ t y ≠ 0 → ‖φ t y‖ ≤ K * ρ ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ β ∧
        ‖∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ)‖ ≤
          ρ * β + c * (‖p t y‖ + |x t y|) ∧ ‖p t y‖ ^ 2 + (ρ * x t y) ^ 2 ≤ 64 * m ^ 2) →
      m ^ 4 ≤ C * ((s ^ 4)⁻¹ * ((8 * m) ^ 2 * ∫ z : ℝ × Y, ψ z.1 z.2 ^ 6 *
        (‖p z.1 z.2‖ ^ 2 + (ρ * x z.1 z.2) ^ 2) ∂(volume.prod (frameVolume e))) +
          s * ((8 * m) ^ 3 * (1 / r * ((K ^ 2 + 2 * |c| + 1 + 3 * |C₁|) * (8 * m) + 2 * β))) +
          s ^ 2 * ((8 * m) ^ 2 *
            (1 / r * ((K ^ 2 + 2 * |c| + 1 + 3 * |C₁|) * (8 * m) + 2 * β)) ^ 2)) := by
  obtain ⟨C₀, s₀, hC₀, hs₀, H⟩ := exists_norm_pow_four_le he (c := fun k => symbolBilin 1 (unit k))
    fun j k x y => (inner_pathSymbol (.inl rfl) _ _ x y).trans
      (by rw [inner_unit, mul_ite, mul_one, mul_zero])
  refine ⟨C₀, s₀, hC₀, hs₀, fun ρ β r s m φ p x ψ t₀ y₀ hρ hr hrρ hs hss hm hβ hm2 hp hx hψ hψ0 hψ1
    hpx => ?_⟩
  have hW : IsTestField Set.univ fun t y => ψ t y ^ 3 • coePair (p t y) (ρ * x t y) :=
    ⟨(hψ.1.pow 3).smul (contMDiff_coePair ρ hp hx),
      hψ.2.1.mono fun z hz h => hz (by simp [show ψ z.1 z.2 = 0 from h]), Set.subset_univ _⟩
  have h1 (t : ℝ) (y : Y) := norm_sum_symbolBilin_le hρ hr hrρ hm hβ hp hx hψ.1 t y
    (norm_nonneg (φ t y)) (hψ1 t y).1 (hψ1 t y).2.1 (hψ1 t y).2.2 fun h => ⟨(hpx t y h).1,
      (hpx t y h).2.1, (hpx t y h).2.2.1, le_of_sq_le_sq ((norm_coePair_sq _ _).trans_le
        ((hpx t y h).2.2.2.trans_eq (by ring))) (by positivity)⟩
  have h2 := H _ _ _ s hW.1 hs hss h1 t₀ y₀
  have h3 := integral_norm_pow_four_le he hW (by linarith : t₀ - s ≤ t₀ + s) fun t y => (h1 t y).1
  have h4 (z : ℝ × Y) : ‖ψ z.1 z.2 ^ 3 • coePair (p z.1 z.2) (ρ * x z.1 z.2)‖ ^ 2 =
      ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (ρ * x z.1 z.2) ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hψ1 _ _).1 3), mul_pow, ← pow_mul,
      norm_coePair_sq]
  have h5 : ‖ψ t₀ y₀ ^ 3 • coePair (p t₀ y₀) (ρ * x t₀ y₀)‖ = m := by
    refine (sq_eq_sq₀ (norm_nonneg _) hm).1 ?_
    rw [hm2, hψ0, one_pow, one_smul, norm_coePair_sq]
  simp only [h4] at h3
  rw [h5] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left h3 (by positivity)) _) _) hC₀.le)

/-- **The value at the centre of a small ball**, for solutions that are not much larger elsewhere in
the ball. -/
theorem exists_norm_sq_le_of_ball
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (K c C₁ : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ ∀ (ρ β r : ℝ) (φ p : ℝ → Y → ℍ[ℝ]) (x ψ : ℝ → Y → ℝ) (t₀ : ℝ) (y₀ : Y),
      ρ₀ ≤ ρ → 0 < r → r * ρ ≤ 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × Y => p z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
      IsTestField Set.univ ψ → ψ t₀ y₀ = 1 → (∀ t y, 0 ≤ ψ t y ∧ ψ t y ≤ 1 ∧
        ‖pathGradient e ψ t y‖ ≤ C₁ / r) → (∀ t y, ψ t y ≠ 0 → ‖φ t y‖ ≤ K * ρ ∧
        ‖p t y - star (pathGradient e x t y)‖ ≤ β ∧
        ‖∑ k, unit k * pathDeriv e p t y (unit k) - (‖φ t y‖ ^ 2 * x t y : ℝ)‖ ≤
          ρ * β + c * (‖p t y‖ + |x t y|) ∧
        ‖p t y‖ ^ 2 + (ρ * x t y) ^ 2 ≤ 64 * (‖p t₀ y₀‖ ^ 2 + (ρ * x t₀ y₀) ^ 2)) →
      ‖p t₀ y₀‖ ^ 2 + (ρ * x t₀ y₀) ^ 2 ≤ C * ((1 / r) ^ 4 * ∫ z : ℝ × Y, ψ z.1 z.2 ^ 6 *
        (‖p z.1 z.2‖ ^ 2 + (ρ * x z.1 z.2) ^ 2) ∂(volume.prod (frameVolume e)) + β ^ 2) := by
  obtain ⟨C₀, s₀, hC₀, hs₀, H⟩ := exists_norm_pow_four_le_of_ball he K c C₁
  have hL : 0 ≤ K ^ 2 + 2 * |c| + 1 + 3 * |C₁| := by positivity
  generalize K ^ 2 + 2 * |c| + 1 + 3 * |C₁| = L at H hL
  set Q := 512 * (8 * L + 1) + 8192 * L ^ 2
  have hQ0 : 0 < Q := by positivity
  set σ := 1 / (2 * C₀ * Q + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [show 0 ≤ 2 * C₀ * Q by positivity])
  have hσQ : C₀ * σ * Q ≤ 1 / 2 := by
    rw [hσ, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  clear_value σ
  refine ⟨2 * C₀ * (64 / σ ^ 4 + 1024), 1 + 1 / s₀, by positivity,
    fun ρ β r φ p x ψ t₀ y₀ hρ hr hrρ hp hx hψ hψ0 hψ1 hpx => ?_⟩
  have hs₀' : 0 ≤ 1 / s₀ := by positivity
  have hρ1 : 1 ≤ ρ := by linarith
  have hβ : 0 ≤ β := (norm_nonneg _).trans (hpx t₀ y₀ (by rw [hψ0]; exact one_ne_zero)).2.1
  obtain ⟨m, hm, hm2⟩ : ∃ m, 0 ≤ m ∧ m ^ 2 = ‖p t₀ y₀‖ ^ 2 + (ρ * x t₀ y₀) ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  rw [← hm2] at hpx ⊢
  have hss : σ * r ≤ s₀ := by
    have h2 : σ * r * ρ ≤ 1 := (mul_assoc σ r ρ).trans_le
      ((mul_le_of_le_one_left (by positivity) hσ1).trans hrρ)
    have h3 : 1 / s₀ ≤ ρ := by linarith
    rw [div_le_iff₀ hs₀] at h3
    nlinarith [mul_pos hσ0 hr]
  have h1 := H ρ β r (σ * r) m φ p x ψ t₀ y₀ hρ1 hr hrρ (by positivity) hss hm hβ hm2 hp hx hψ hψ0
    hψ1 hpx
  have hI : 0 ≤ ∫ z : ℝ × Y, ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (ρ * x z.1 z.2) ^ 2)
    ∂(volume.prod (frameVolume e)) := integral_nonneg fun z => by positivity
  generalize ∫ z : ℝ × Y, ψ z.1 z.2 ^ 6 * (‖p z.1 z.2‖ ^ 2 + (ρ * x z.1 z.2) ^ 2)
    ∂(volume.prod (frameVolume e)) = I at h1 hI ⊢
  refine sq_le_of_pow_four_le hC₀ hσ0 hσ1 hσQ (by positivity) (h1.trans_eq ?_)
  congr 1
  field_simp
  ring

end SeibergWitten.VortexSurface
