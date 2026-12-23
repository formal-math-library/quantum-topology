/-
The gauge equation on a cylinder with weights.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeEquation

/-!
# The gauge equation with weights

The operator `-div (dF) + m F + p ∫ p F` of the gauge equation on a cylinder is bounded below in
square mean with a weight which changes slowly.  With such a weight its image is dense.

## Main results

* `MonopoleFloer.gaugeOperator`: the operator.
* `MonopoleFloer.exists_integral_weighted_le`: the bound.
* `MonopoleFloer.denseRange_weightedGauge`: the image is dense.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero)

noncomputable section

namespace MonopoleFloer

/-- The term with the derivative of a weight. -/
private theorem neg_le_mul_mul {r r' c f a A : ℝ} (hr : 0 ≤ r) (h : |r'| ≤ c * r)
    (ha : a ^ 2 ≤ A) : -(c * r ^ 2 * (f ^ 2 + A)) ≤ 2 * r * r' * f * a := by
  have h1 : |f * a| ≤ (f ^ 2 + A) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|f| - |a|), sq_abs f, sq_abs a]
  have h2 := (abs_le.1 ((abs_mul r' (f * a)).trans_le (mul_le_mul h h1 (abs_nonneg _)
    ((abs_nonneg _).trans h)))).1
  linarith [mul_le_mul_of_nonneg_left h2 hr]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m p F φ : ℝ × Y → ℝ}

/-- The operator `-div (dF) + m F + p ∫ p F` on the cylinder, the integral over the slice. -/
def gaugeOperator (m p F : ℝ × Y → ℝ) (x : ℝ × Y) : ℝ :=
  -cylinderLaplacian he F x + m x * F x + p x * ∫ y, p (x.1, y) * F (x.1, y) ∂frameVolume e

/-- The operator keeps the compact support. -/
theorem hasCompactSupport_gaugeOperator (hF : HasCompactSupport F) :
    HasCompactSupport (gaugeOperator he m p F) :=
  hasCompactSupport_of_forall_slice hF fun x hx => by
    have h (y : Y) : F (x.1, y) = 0 := image_eq_zero_of_notMem_tsupport (hx y)
    rw [gaugeOperator, cylinderLaplacian_eq_zero he (hx x.2), h x.2]
    simp [h]

section Smooth

variable (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m)
  (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)

include hm hp hF

omit [T2Space Y] in
/-- The result is continuous. -/
theorem continuous_gaugeOperator : Continuous (gaugeOperator he m p F) :=
  ((contMDiff_cylinderLaplacian he hF).continuous.neg.add (hm.continuous.mul hF.continuous)).add
    (hp.continuous.mul ((continuous_integral_frameVolume he
      (hp.continuous.mul hF.continuous)).comp continuous_fst))

/-- Integration by parts. -/
theorem integral_mul_gaugeOperator (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ x * gaugeOperator he m p F x ∂frameVolume (cylinderFrame e) =
      ∫ x, ∑ i, frameDeriv (cylinderFrame e) i φ x * frameDeriv (cylinderFrame e) i F x +
        φ x * (m x * F x + p x * ∫ y, p (x.1, y) * F (x.1, y) ∂frameVolume e)
          ∂frameVolume (cylinderFrame e) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have h2 := integral_sum_frameDeriv_mul_eq_neg (isLocalFrameOn_cylinderFrame he)
    (c := fun x i => frameDeriv (cylinderFrame e) i F x)
    (fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).of_le (by simp)) hφ hφc
  have hs : Continuous fun x : ℝ × Y => ∫ y, p (x.1, y) * F (x.1, y) ∂frameVolume e :=
    (continuous_integral_frameVolume he (hp.continuous.mul hF.continuous)).comp continuous_fst
  have i1 : Integrable (fun x => φ x * (m x * F x + p x * ∫ y, p (x.1, y) * F (x.1, y)
      ∂frameVolume e)) (frameVolume (cylinderFrame e)) := (hφ.continuous.mul
        ((hm.continuous.mul hF.continuous).add
          (hp.continuous.mul hs))).integrable_of_hasCompactSupport hφc.mul_right
  have i2 : Integrable (fun x => φ x * cylinderLaplacian he F x) (frameVolume (cylinderFrame e)) :=
    (hφ.continuous.mul
      (contMDiff_cylinderLaplacian he hF).continuous).integrable_of_hasCompactSupport hφc.mul_right
  have h3 (x : ℝ × Y) : φ x * gaugeOperator he m p F x = -(φ x * cylinderLaplacian he F x) +
      φ x * (m x * F x + p x * ∫ y, p (x.1, y) * F (x.1, y) ∂frameVolume e) := by
    simp only [gaugeOperator]
    ring
  simp only [h3]
  rw [integral_add i2.fun_neg i1, integral_add h2.1 i1, h2.2, integral_neg]
  rfl

end Smooth

/-- The operator with a weight on the test functions. -/
theorem exists_weightedGauge (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    ∃ τ : testFunctions Y →ₗ[ℝ] Lp ℝ 2 (frameVolume (cylinderFrame e)), ∀ F,
      τ F =ᵐ[frameVolume (cylinderFrame e)] fun x => ρ x.1 * gaugeOperator he m p F.1 x := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have h (F : testFunctions Y) : MemLp (fun x => ρ x.1 * gaugeOperator he m p F.1 x) 2
      (frameVolume (cylinderFrame e)) := by
    have k1 : Continuous fun x : ℝ × Y => ρ x.1 * gaugeOperator he m p F.1 x :=
      (hρ.comp continuous_fst).mul (continuous_gaugeOperator he hm hp F.2.1)
    have k2 : HasCompactSupport fun x : ℝ × Y => ρ x.1 * gaugeOperator he m p F.1 x :=
      (hasCompactSupport_gaugeOperator he F.2.2).mul_left
    exact k1.memLp_of_hasCompactSupport k2
  refine ⟨toLpMap h fun F G c => ?_, coeFn_toLpMap h _⟩
  funext x
  have i1 (F : testFunctions Y) : Integrable (fun y => p (x.1, y) * F.1 (x.1, y)) (frameVolume e) :=
    integrable_frameVolume he ((hp.continuous.mul F.2.1.continuous).comp (by fun_prop))
  have h1 : ∫ y, p (x.1, y) * (F + c • G).1 (x.1, y) ∂frameVolume e =
      ∫ y, p (x.1, y) * F.1 (x.1, y) ∂frameVolume e +
        c * ∫ y, p (x.1, y) * G.1 (x.1, y) ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_add (i1 F) ((i1 G).const_mul c)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change p (x.1, y) * (F.1 (x.1, y) + c * G.1 (x.1, y)) = _
    ring
  have h2 : cylinderLaplacian he (F + c • G).1 x =
      cylinderLaplacian he F.1 x + c * cylinderLaplacian he G.1 x :=
    congrFun (cylinderLaplacian_add_smul he F.2.1 G.2.1 c) x
  have h3 : (F + c • G).1 x = F.1 x + c * G.1 x := rfl
  change ρ x.1 * gaugeOperator he m p (F + c • G).1 x = ρ x.1 * gaugeOperator he m p F.1 x +
    c * (ρ x.1 * gaugeOperator he m p G.1 x)
  simp only [gaugeOperator, h1, h2, h3]
  ring

variable [ConnectedSpace Y]

include he

/-- The operator with a weight is bounded below. -/
theorem exists_integral_weighted_le_inner (C : ℝ) : ∃ c > 0, ∀ m p : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p →
    (∀ x, 0 ≤ m x) → (∀ x, 0 ≤ p x ∧ p x ≤ C) → (∀ t, ∫ y, p (t, y) ∂frameVolume e = 1) →
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, |deriv ρ t| ≤ c⁻¹ * ρ t) → ∀ F : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F → HasCompactSupport F →
    ∫ x, ρ x.1 ^ 2 * (∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 + F x ^ 2)
      ∂frameVolume (cylinderFrame e) ≤
        c * ∫ x, ρ x.1 ^ 2 * F x * gaugeOperator he m p F x ∂frameVolume (cylinderFrame e) := by
  obtain ⟨K, hK, hle⟩ := exists_integral_sq_le_energy_add_sq he C
  set c := 2 * (1 + K) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun m p hm hp hm0 hpC hp1 ρ hρ hρ' F hF hFc => ?_⟩
  have hρ0 (t : ℝ) : 0 ≤ ρ t :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hρ' t)) (inv_pos.2 hc0)
  have hσ : ContDiff ℝ ∞ fun t => ρ t ^ 2 := hρ.pow 2
  have hσ' (t : ℝ) : deriv (fun t => ρ t ^ 2) t = 2 * ρ t * deriv ρ t := by
    have h := ((hρ.differentiable (by simp) t).hasDerivAt.fun_pow 2).deriv
    simpa using h
  have hσm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun x : ℝ × Y => ρ x.1 ^ 2 :=
    hσ.contMDiff.comp contMDiff_fst
  have hd := fun i => (contMDiff_frameDeriv_cylinderFrame he hF i)
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, ∀ t, ∫ y, p (t, y) * F (t, y) ∂frameVolume e = s t :=
    ⟨_, fun _ => rfl⟩
  have hsc : Continuous s := by
    rw [← funext hs]
    exact continuous_integral_frameVolume he (hp.continuous.mul hF.continuous)
  -- the derivatives of the product
  have h0 (x : ℝ × Y) : ∑ i, frameDeriv (cylinderFrame e) i (fun x => ρ x.1 ^ 2 * F x) x *
      frameDeriv (cylinderFrame e) i F x = ρ x.1 ^ 2 * ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 +
        2 * ρ x.1 * deriv ρ x.1 * F x * frameDeriv (cylinderFrame e) 0 F x := by
    have h1 := fun i => frameDeriv_fun_mul (e := cylinderFrame e) i
      (hσm.mdifferentiable (by simp) x) (hF.mdifferentiable (by simp) x)
    have h2 (i : Fin 3) : frameDeriv e i (fun y => ρ (x.1, y).1 ^ 2) x.2 = 0 :=
      frameDeriv_fun_const e i (ρ x.1 ^ 2) x.2
    simp only [h1, Fin.sum_univ_succ (n := 3),
      frameDeriv_cylinderFrame_zero (hσm.mdifferentiable (by simp) x), hσ',
      frameDeriv_cylinderFrame_succ (hσm.mdifferentiable (by simp) x), h2, Finset.mul_sum, mul_add]
    have h3 : ∀ i : Fin 3, (ρ x.1 ^ 2 * frameDeriv (cylinderFrame e) i.succ F x + 0 * F x) *
        frameDeriv (cylinderFrame e) i.succ F x =
          ρ x.1 ^ 2 * frameDeriv (cylinderFrame e) i.succ F x ^ 2 := fun i => by ring
    simp only [h3]
    ring
  have k1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun x => ρ x.1 ^ 2 * F x) := hσm.mul hF
  have k2 : HasCompactSupport (fun x => ρ x.1 ^ 2 * F x) := hFc.mul_left
  have h1 := integral_mul_gaugeOperator he hm hp hF k1 k2
  simp only [h0, hs] at h1
  rw [h1, ← integral_const_mul]
  have hz {x : ℝ × Y} (hx : ∀ y, (x.1, y) ∉ tsupport F) : F x = 0 ∧
      ∀ i, frameDeriv (cylinderFrame e) i F x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (hx x.2), fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport _ _ (hx x.2)⟩
  set A : ℝ × Y → ℝ := fun x => ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2
  set D₀ : ℝ × Y → ℝ := frameDeriv (cylinderFrame e) 0 F
  have hA : Continuous A := continuous_finsetSum _ fun i _ => (hd i).continuous.pow 2
  have hD₀ : Continuous D₀ := (hd 0).continuous
  have hρc := hρ.continuous
  have hρ'c : Continuous (deriv ρ) := hρ.continuous_deriv (by simp)
  have hmc := hm.continuous
  have hpc := hp.continuous
  have hFc' := hF.continuous
  have c1 : Continuous fun x : ℝ × Y => ρ x.1 ^ 2 * (A x + F x ^ 2) := by fun_prop
  have c2 : Continuous fun x : ℝ × Y => c * (ρ x.1 ^ 2 * A x +
      2 * ρ x.1 * deriv ρ x.1 * F x * D₀ x + ρ x.1 ^ 2 * F x * (m x * F x + p x * s x.1)) := by
    fun_prop
  have k3 : HasCompactSupport fun x : ℝ × Y => ρ x.1 ^ 2 * (A x + F x ^ 2) :=
    hasCompactSupport_of_forall_slice hFc fun x hx => by simp [A, hz hx]
  have k4 : HasCompactSupport fun x : ℝ × Y => c * (ρ x.1 ^ 2 * A x +
      2 * ρ x.1 * deriv ρ x.1 * F x * D₀ x + ρ x.1 ^ 2 * F x * (m x * F x + p x * s x.1)) :=
    hasCompactSupport_of_forall_slice hFc fun x hx => by simp [A, hz hx]
  refine integral_cylinderFrame_mono he c1 k3 c2 k4 fun t => ?_
  have hct (u : ℝ × Y → ℝ) (hu : Continuous u) :
      Integrable (fun y => u (t, y)) (frameVolume e) :=
    integrable_frameVolume he (hu.comp (Continuous.prodMk_right t))
  have i1 : Integrable (fun y => A (t, y)) (frameVolume e) := hct A hA
  have i2 : Integrable (fun y => F (t, y) ^ 2) (frameVolume e) :=
    hct (fun x => F x ^ 2) (hFc'.pow 2)
  have i3 : Integrable (fun y => s t * (p (t, y) * F (t, y))) (frameVolume e) :=
    (hct (fun x => p x * F x) (hpc.mul hFc')).const_mul (s t)
  set D := ∫ y, A (t, y) ∂frameVolume e with hD
  set N := ∫ y, F (t, y) ^ 2 ∂frameVolume e with hN
  have i4 : Integrable (fun y => (1 - c⁻¹) * A (t, y) - c⁻¹ * F (t, y) ^ 2) (frameVolume e) :=
    (i1.const_mul (1 - c⁻¹)).sub (i2.const_mul c⁻¹)
  have h3 : N ≤ K * (D + s t * s t) := by
    have k5 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => F (t, y) :=
      hF.comp (contMDiff_const.prodMk contMDiff_id)
    have h4 := hle _ (hpc.comp (Continuous.prodMk_right t)) (fun y => hpC _) (hp1 t) _ k5
    have i5 : Integrable (fun y => ∑ i, frameDeriv e i (fun y => F (t, y)) y ^ 2) (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun i _ => (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) k5).continuous.pow 2)
    have h5 : ∫ y, ∑ i, frameDeriv e i (fun y => F (t, y)) y ^ 2 ∂frameVolume e ≤ D := by
      refine integral_mono i5 i1 fun y => ?_
      simp only [A]
      rw [Fin.sum_univ_succ (n := 3)]
      refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
      rw [frameDeriv_cylinderFrame_succ (hF.mdifferentiable (by simp) _)]
    simp only [Function.comp_apply, hs, sq (s t)] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (add_le_add_left h5 _) hK.le)
  have e2 : ∫ y, c * (ρ t ^ 2 * ((1 - c⁻¹) * A (t, y) - c⁻¹ * F (t, y) ^ 2 +
      s t * (p (t, y) * F (t, y)))) ∂frameVolume e =
        c * (ρ t ^ 2 * ((1 - c⁻¹) * D - c⁻¹ * N + s t * s t)) := by
    rw [integral_const_mul, integral_const_mul, integral_add i4 i3, integral_sub
      (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hs]
  have i6 := ((i4.fun_add i3).const_mul (ρ t ^ 2)).const_mul c
  have i7 := hct _ c2
  calc ∫ y, ρ t ^ 2 * (A (t, y) + F (t, y) ^ 2) ∂frameVolume e = ρ t ^ 2 * (D + N) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ ρ t ^ 2 * ((c - 1) * D - N + c * (s t * s t)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_self_nonneg (s t)]) (sq_nonneg _)
    _ = c * (ρ t ^ 2 * ((1 - c⁻¹) * D - c⁻¹ * N + s t * s t)) := by field_simp
    _ ≤ _ := by
      rw [← e2]
      refine integral_mono i6 i7 fun y => mul_le_mul_of_nonneg_left ?_ hc0.le
      have h4 := neg_le_mul_mul (f := F (t, y)) (hρ0 t) (hρ' t) (Finset.single_le_sum
        (f := fun i => frameDeriv (cylinderFrame e) i F (t, y) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
      have h5 := mul_nonneg (hm0 (t, y)) (mul_self_nonneg (ρ t * F (t, y)))
      simp only [A, D₀]
      linarith

/-- **The weighted bound.** -/
theorem exists_integral_weighted_le (C : ℝ) : ∃ η > 0, ∃ K : ℝ, ∀ m p : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p →
    (∀ x, 0 ≤ m x) → (∀ x, 0 ≤ p x ∧ p x ≤ C) → (∀ t, ∫ y, p (t, y) ∂frameVolume e = 1) →
    ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ t, |deriv ρ t| ≤ η * ρ t) → ∀ F : ℝ × Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F → HasCompactSupport F →
    ∫ x, ρ x.1 ^ 2 * (∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 + F x ^ 2)
      ∂frameVolume (cylinderFrame e) ≤
        K * ∫ x, (ρ x.1 * gaugeOperator he m p F x) ^ 2 ∂frameVolume (cylinderFrame e) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  obtain ⟨c, hc, h⟩ := exists_integral_weighted_le_inner he C
  refine ⟨c⁻¹, inv_pos.2 hc, c ^ 2, fun m p hm hp hm0 hpC hp1 ρ hρ hρ' F hF hFc => ?_⟩
  have h1 := h m p hm hp hm0 hpC hp1 ρ hρ hρ' F hF hFc
  have hφ : Continuous fun x : ℝ × Y => ρ x.1 := hρ.continuous.comp continuous_fst
  have hT := continuous_gaugeOperator he hm hp hF
  have hTc := hasCompactSupport_gaugeOperator he (m := m) (p := p) hFc
  have hFc' := hF.continuous
  have hA : Continuous fun x => ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 :=
    continuous_finsetSum _ fun i _ => (contMDiff_frameDeriv_cylinderFrame he hF i).continuous.pow 2
  have i1 : Integrable (fun x => ρ x.1 ^ 2 * (∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 +
      F x ^ 2)) (frameVolume (cylinderFrame e)) :=
    ((hφ.pow 2).mul (hA.add (hFc'.pow 2))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_forall_slice hFc fun x hx => by
        have h2 : F x = 0 := image_eq_zero_of_notMem_tsupport (hx x.2)
        simp [h2, frameDeriv_eq_zero_of_notMem_tsupport _ _ (hx x.2)])
  have k1 : HasCompactSupport fun x => ρ x.1 * gaugeOperator he m p F x := hTc.mul_left
  have k2 : HasCompactSupport fun x => (ρ x.1 * gaugeOperator he m p F x) ^ 2 :=
    k1.comp_left (g := fun r : ℝ => r ^ 2) (zero_pow two_ne_zero)
  have k3 : HasCompactSupport fun x => ρ x.1 ^ 2 * F x * gaugeOperator he m p F x := hTc.mul_left
  have c1 : Continuous fun x => (ρ x.1 * gaugeOperator he m p F x) ^ 2 := (hφ.mul hT).pow 2
  have c2 : Continuous fun x => ρ x.1 ^ 2 * F x * gaugeOperator he m p F x :=
    ((hφ.pow 2).mul hFc').mul hT
  have i2 := c1.integrable_of_hasCompactSupport (μ := frameVolume (cylinderFrame e)) k2
  have i3 := c2.integrable_of_hasCompactSupport (μ := frameVolume (cylinderFrame e)) k3
  have h2 := integral_mono i3 ((i1.const_mul (2 * c)⁻¹).fun_add (i2.const_mul (c / 2))) fun x => by
    have h3 : 0 ≤ ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h4 (A r f T : ℝ) (hA : 0 ≤ A) :
        r ^ 2 * f * T ≤ (2 * c)⁻¹ * (r ^ 2 * (A + f ^ 2)) + c / 2 * (r * T) ^ 2 := by
      have h5 : (2 * c)⁻¹ * (r ^ 2 * A + (r * f - c * (r * T)) ^ 2) =
          (2 * c)⁻¹ * (r ^ 2 * (A + f ^ 2)) + c / 2 * (r * T) ^ 2 - r ^ 2 * f * T := by
        field_simp
        ring
      exact sub_nonneg.1 (h5 ▸ by positivity)
    exact h4 _ _ _ _ h3
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)
  set I := ∫ x, ρ x.1 ^ 2 * (∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 + F x ^ 2)
      ∂frameVolume (cylinderFrame e)
  set J := ∫ x, (ρ x.1 * gaugeOperator he m p F x) ^ 2 ∂frameVolume (cylinderFrame e)
  have h4 : c * ((2 * c)⁻¹ * I + c / 2 * J) = I / 2 + c ^ 2 * J / 2 := by
    field_simp
  linarith

/-- **The operator has a dense image** also with a weight. -/
theorem denseRange_weightedGauge (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m)
    (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) {C : ℝ} (hmC : ∀ x, 0 ≤ m x ∧ m x ≤ C)
    (hpC : ∀ x, 0 ≤ p x ∧ p x ≤ C) (hp1 : ∀ t, ∫ y, p (t, y) ∂frameVolume e = 1) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) (hρ1 : ∀ t, ρ t ≤ 1)
    {τ : testFunctions Y →ₗ[ℝ] Lp ℝ 2 (frameVolume (cylinderFrame e))}
    (hτ : ∀ F, τ F =ᵐ[frameVolume (cylinderFrame e)] fun x =>
      ρ x.1 * gaugeOperator he m p F.1 x) : DenseRange τ := by
  refine (LinearMap.range τ).dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 (Submodule.eq_bot_iff _ |>.2 fun z hz => ?_))
  have hρ' : Continuous fun x : ℝ × Y => ρ x.1 := hρ.comp continuous_fst
  have h1 : MemLp (fun x => ρ x.1 * z x) 2 (frameVolume (cylinderFrame e)) :=
    (Lp.memLp z).mono (hρ'.aestronglyMeasurable.mul (Lp.aestronglyMeasurable z))
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hρ0 _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 _))
  have h2 := ae_eq_zero_of_forall_integral_mul_eq_zero he hm hp hmC hpC hp1 h1 fun F hF hFc => by
    have h3 := (Submodule.mem_orthogonal _ _).1 hz _ ⟨⟨F, hF, hFc⟩, rfl⟩
    rw [(inner_eq_integral_mul (hτ _) (.refl _ _)).2] at h3
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h3
    simp only [gaugeOperator, cylinderLaplacian]
    ring
  refine (Lp.eq_zero_iff_ae_eq_zero).2 (h2.mono fun x hx => ?_)
  exact (mul_eq_zero.1 hx).resolve_left (hρ0 _).ne'

end MonopoleFloer
