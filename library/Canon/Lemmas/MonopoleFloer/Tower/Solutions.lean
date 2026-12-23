/-
The decaying solutions of the linearised equation for spinors over a reducible zero of monopole
Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Tower.SpinorVariation

/-!
# Decaying solutions over a flat connection

Along a path over a flat connection a solution of the linearised equation for the distance from the
boundary that grows less than every exponential at both ends vanishes.  A solution of the equation
for the spinors that grows less than every exponential at both ends is the variation by a sum of the
eigenvectors between the ends.

## Main results

* `MonopoleFloer.DiracBasis.eq_zero_of_rate`: the distance from the boundary.
* `MonopoleFloer.DiracBasis.exists_eq_variation`: the spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer.DiracBasis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (F : DiracBasis he u q a) (h : HasOneZero he u q a) {z : ℤ →₀ ℂ} (hz : z.support.Nonempty)

include h hz

/-- **The distance from the boundary** along a path over a flat connection: a solution of its
linearised equation that grows less than every exponential at both ends vanishes. -/
theorem eq_zero_of_rate {r : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (-(rate he u q (F.path z t) * r t)) t)
    (h₀ : ∀ c > 0, Tendsto (fun t => Real.exp (c * t) * r t) atBot (𝓝 0))
    (h₁ : ∀ c > 0, Tendsto (fun t => Real.exp (-c * t) * r t) atTop (𝓝 0)) (t : ℝ) : r t = 0 := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  have h0 (t : ℝ) : N t ≠ 0 := (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 t)).ne'
  have h1 (s : ℝ) : r s / N s = r t / N t := by
    refine is_const_of_deriv_eq_zero (f := fun s => r s / N s) (fun s => ((hr s).div
      (F.hasDerivAt_norm_flow h hz0 s) (h0 s)).differentiableAt) (fun s => ?_) s t
    refine ((hr s).div (F.hasDerivAt_norm_flow h hz0 s) (h0 s)).deriv.trans ?_
    ring
  have h2 {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {n : ℤ} (hn : n ∈ z.support)
      (hl : ∀ k ∈ z.support, k ≠ n →
        Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0))
      (h' : Tendsto (fun t => Real.exp (F.value n * t) * r t) l (𝓝 0)) : r t / N t = 0 := by
    have h3 := h'.div (F.tendsto_norm_flow h hl)
      (norm_ne_zero_iff.2 (Finsupp.mem_support_iff.1 hn))
    rw [zero_div] at h3
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_) h3
    rw [← h1 s, Pi.div_apply, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  refine (div_eq_zero_iff.1 ?_).resolve_right (h0 t)
  rcases lt_or_ge (z.support.max' hz) 0 with hM | hM
  · have h3 := h₁ _ (neg_pos.2 (F.value_neg _ ((z.support.min'_le_max' hz).trans_lt hM)))
    rw [neg_neg] at h3
    exact h2 (l := atTop) (z.support.min'_mem hz) (F.tendsto_exp_atTop fun k hk =>
      z.support.min'_le k hk) h3
  · exact h2 (l := atBot) (z.support.max'_mem hz) (F.tendsto_exp_atBot z.support.le_max')
      (h₀ _ (F.value_pos _ hM))

/-- **The spinors** along a path over a flat connection: a solution of the linearised equation that
grows less than every exponential at both ends comes from the eigenvectors between the ends. -/
theorem exists_eq_variation {η : ℝ → Y → ℍ[ℝ]} (hη : IsSmoothFunctionFamily η)
    (hη0 : ∀ t, ∫ y, ⟪(F.path z t).spinor y, η t y⟫ ∂frameVolume e = 0)
    (hη' : ∀ t y, HasDerivAt (fun s => η s y) (-(reducibleDirac he u q a (η t) y -
      rate he u q (F.path z t) • η t y -
        (2 * ∫ y, ⟪reducibleDirac he u q a (F.path z t).spinor y, η t y⟫ ∂frameVolume e) •
          (F.path z t).spinor y)) t)
    (h₀ : ∀ ζ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ζ → ∀ c > 0,
      Tendsto (fun t => Real.exp (c * t) * ∫ y, ⟪ζ y, η t y⟫ ∂frameVolume e) atBot (𝓝 0))
    (h₁ : ∀ ζ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ζ → ∀ c > 0,
      Tendsto (fun t => Real.exp (-c * t) * ∫ y, ⟪ζ y, η t y⟫ ∂frameVolume e) atTop (𝓝 0)) :
    ∃ x : ℤ →₀ ℂ, (∀ n ∈ x.support, z.support.min' hz ≤ n ∧ n ≤ z.support.max' hz) ∧
      ∀ t, η t = F.variation h z t x := by
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  have hD {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hψ
  have hint {ψ ρ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
      (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ) : Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hψ.continuous.inner hρ.continuous)
  set N : ℝ → ℝ := fun t => √(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e) with hN
  have h0 (t : ℝ) : N t ≠ 0 := (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 t)).ne'
  set κ : ℝ → ℝ := fun t =>
    2 * ∫ y, ⟪reducibleDirac he u q a (F.path z t).spinor y, η t y⟫ ∂frameVolume e with hκ
  have hκc : Continuous κ := by
    have h1 := (IsSmoothFunctionFamily.contDiff_integral he
      (hφ.deriv.inner hη)).continuous.const_mul (-2)
    refine h1.congr fun t => ?_
    have h2 (y : Y) : ⟪deriv (fun s => (F.path z s).spinor y) t, η t y⟫ =
        rate he u q (F.path z t) * ⟪(F.path z t).spinor y, η t y⟫ -
          ⟪reducibleDirac he u q a (F.path z t).spinor y, η t y⟫ := by
      rw [(F.hasDerivAt_path h hz0 t y).deriv, inner_neg_left, inner_sub_left, real_inner_smul_left,
        neg_sub]
    simp only [h2]
    rw [integral_sub ((hint (hφ.contMDiff t) (hη.contMDiff t)).const_mul _)
      (hint (hD (hφ.contMDiff t)) (hη.contMDiff t)), integral_const_mul, hη0, hκ]
    ring
  set τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, κ s
  have hτ (t : ℝ) : HasDerivAt τ (κ t) t := (hκc.integral_hasStrictDerivAt 0 t).hasDerivAt
  let c (n : ℤ) (w : ℂ) (t : ℝ) : ℝ := ∫ y, ⟪F.line n w y, η t y⟫ ∂frameVolume e
  have hc (n : ℤ) (w : ℂ) (t : ℝ) : HasDerivAt (c n w) (-(F.value n * c n w t -
      rate he u q (F.path z t) * c n w t -
        κ t * ∫ y, ⟪F.line n w y, (F.path z t).spinor y⟫ ∂frameVolume e)) t := by
    have hl := F.contMDiff_line h n w
    refine (hasDerivAt_integral_inner he (ξ := fun _ => F.line n w) (hl.comp contMDiff_snd) hη
      (ξ' := 0) (fun y => hasDerivAt_const t _) (hη' t)).congr_deriv ?_
    have h1 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      hl (hη.contMDiff t)
    rw [F.reducibleDirac_line h] at h1
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul] at h1
    have i1 := hint hl (hD (hη.contMDiff t))
    have i2 := (hint hl (hη.contMDiff t)).const_mul (rate he u q (F.path z t))
    have i3 := (hint hl (hφ.contMDiff t)).const_mul (κ t)
    have h2 (y : Y) : ⟪F.line n w y, -(reducibleDirac he u q a (η t) y -
        rate he u q (F.path z t) • η t y - κ t • (F.path z t).spinor y)⟫ =
          -(⟪F.line n w y, reducibleDirac he u q a (η t) y⟫ -
            rate he u q (F.path z t) * ⟪F.line n w y, η t y⟫ -
              κ t * ⟪F.line n w y, (F.path z t).spinor y⟫) := by
      rw [inner_neg_right, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right]
    simp only [Pi.zero_apply, inner_zero_left, integral_zero, add_zero]
    refine (integral_congr_ae (ae_of_all _ h2)).trans ?_
    have i12 : Integrable (fun y => ⟪F.line n w y, reducibleDirac he u q a (η t) y⟫ -
        rate he u q (F.path z t) * ⟪F.line n w y, η t y⟫) (frameVolume e) := i1.sub i2
    rw [integral_neg, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, ← h1]
  have hφn (n : ℤ) (w : ℂ) (t : ℝ) :
      N t * ∫ y, ⟪F.line n w y, (F.path z t).spinor y⟫ ∂frameVolume e =
        Real.exp (-(F.value n * t)) * (conj w * z n).re := by
    rw [← F.integral_inner_line_flow h, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [← real_inner_smul_right]
    exact congrArg (fun v => ⟪F.line n w y, v⟫) (congrFun (F.flow_eq_smul_path h hz0 t) y).symm
  let p (n : ℤ) (w : ℂ) (t : ℝ) : ℝ :=
    Real.exp (F.value n * t) * (N t * c n w t) - τ t * (conj w * z n).re
  have hp (n : ℤ) (w : ℂ) (t : ℝ) : p n w t = p n w 0 := by
    have h1 (t : ℝ) : HasDerivAt (p n w) 0 t := by
      refine ((((hasDerivAt_id t).const_mul (F.value n)).exp.mul ((F.hasDerivAt_norm_flow h hz0
        t).mul (hc n w t))).sub ((hτ t).mul_const _)).congr_deriv ?_
      have h2 := hφn n w t
      have h3 : Real.exp (F.value n * t) * Real.exp (-(F.value n * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [id, mul_one]
      change Real.exp (F.value n * t) * F.value n * (N t * c n w t) + Real.exp (F.value n * t) *
        (-(rate he u q (F.path z t) * N t) * c n w t + N t * -(F.value n * c n w t -
          rate he u q (F.path z t) * c n w t - κ t * ∫ y, ⟪F.line n w y, (F.path z t).spinor y⟫
            ∂frameVolume e)) - κ t * (conj w * z n).re = 0
      linear_combination Real.exp (F.value n * t) * κ t * h2 + κ t * (conj w * z n).re * h3
    exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have hout {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {m n : ℤ} (hn : z n = 0)
      (hl : ∀ k ∈ z.support, k ≠ m →
        Tendsto (fun t => Real.exp (-((F.value k - F.value m) * t))) l (𝓝 0)) {w : ℂ}
      (h' : Tendsto (fun t => Real.exp ((F.value n - F.value m) * t) * c n w t) l (𝓝 0)) :
      p n w 0 = 0 := by
    have h1 := (F.tendsto_norm_flow h hl).mul h'
    rw [mul_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) h1
    have h2 : Real.exp (F.value n * t) =
        Real.exp (F.value m * t) * Real.exp ((F.value n - F.value m) * t) := by
      rw [← Real.exp_add, ← add_mul, add_sub_cancel]
    rw [← hp n w t]
    simp only [p, h2, hn, mul_zero, Complex.zero_re, sub_zero]
    ring
  have hx (n : ℤ) (w : ℂ) : (conj w * ⟨p n 1 0, p n Complex.I 0⟩).re = p n w 0 := by
    have h1 : c n w 0 = w.re * c n 1 0 + w.im * c n Complex.I 0 := by
      have i1 := hint (F.contMDiff_line h n 1) (hη.contMDiff 0)
      have i2 := hint (F.contMDiff_line h n Complex.I) (hη.contMDiff 0)
      simp only [c, ← integral_const_mul]
      rw [← integral_add (i1.const_mul _) (i2.const_mul _), F.line_eq n w]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    have h2 : τ 0 = 0 := intervalIntegral.integral_same
    simp only [p, h1, h2]
    simp
    ring
  have hzero (n : ℤ) (hn : n ∉ Finset.Icc (z.support.min' hz) (z.support.max' hz)) (w : ℂ) :
      p n w 0 = 0 := by
    have hzn : z n = 0 := Finsupp.notMem_support_iff.1 fun h1 =>
      hn (Finset.mem_Icc.2 ⟨z.support.min'_le n h1, z.support.le_max' n h1⟩)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have h1 := h₁ _ (F.contMDiff_line h n w) _ (sub_pos.2 (F.strictMono_value hn))
      rw [neg_sub] at h1
      exact hout (l := atTop) hzn (F.tendsto_exp_atTop fun k hk => z.support.min'_le k hk) h1
    · exact hout (l := atBot) hzn (F.tendsto_exp_atBot z.support.le_max')
        (h₀ _ (F.contMDiff_line h n w) _ (sub_pos.2 (F.strictMono_value hn)))
  let x : ℤ →₀ ℂ := Finsupp.onFinset (Finset.Icc (z.support.min' hz) (z.support.max' hz))
    (fun n => ⟨p n 1 0, p n Complex.I 0⟩) fun n hn => by
      by_contra h1
      exact hn (Complex.ext (hzero n h1 1) (hzero n h1 Complex.I))
  refine ⟨x, fun n hn => Finset.mem_Icc.1 (Finsupp.support_onFinset_subset hn), fun t => ?_⟩
  have h1 : N t • η t = F.flow (x + τ t • z) t := by
    have hs := (F.isSmoothFunctionFamily_flow h (x + τ t • z)).contMDiff t
    have hηt : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (N t • η t) :=
      (N t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hη.contMDiff t)
    refine sub_eq_zero.1 (F.eq_zero _ (hηt.sub hs) fun n w => ?_)
    have h2 := hint (F.contMDiff_line h n w) hηt
    have h3 := hint (F.contMDiff_line h n w) hs
    have h4 := F.integral_inner_line_flow h n w (x + τ t • z) t
    have h5 : (conj w * x n).re = p n w t := (hx n w).trans (hp n w t).symm
    have h6 : Real.exp (-(F.value n * t)) * Real.exp (F.value n * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h7 : (conj w * (x + τ t • z) n).re = (conj w * x n).re + τ t * (conj w * z n).re := by
      rw [Finsupp.add_apply, Finsupp.smul_apply, mul_add, mul_smul_comm, Complex.add_re,
        Complex.smul_re, smul_eq_mul]
    have h8 : ∫ y, ⟪F.line n w y, (N t • η t) y⟫ ∂frameVolume e = N t * c n w t := by
      simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul, c]
    have h9 := integral_sub h2 h3
    rw [h4, h7, h8, h5] at h9
    simp only [← inner_sub_right] at h9
    refine h9.trans ?_
    simp only [p]
    linear_combination -(N t * c n w t) * h6
  have h2 : F.variation h z t (x + τ t • z) = η t := by
    rw [variation_apply, ← h1]
    simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul, hη0, mul_zero, zero_smul,
      sub_zero]
    exact inv_smul_smul₀ (h0 t) _
  have h3 : F.variation h z t (τ t • z) = 0 := by
    have h4 := F.variation_smul_self h hz0 1 t
    rw [one_smul, Complex.one_im] at h4
    rw [map_smul, h4]
    simp [funext_iff]
  rw [← h2, map_add, h3, add_zero]

end MonopoleFloer.DiracBasis
