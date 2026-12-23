/-
Spinors of static pairs whose difference is small in the mean.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallPhase

/-!
# Spinors that are near each other in the mean

Two static pairs with the scale `ρ` have spinors of size `ρ`, with covariant derivatives of size
`ρ ^ 2`. If the pairs are near each other in the norm with exponent four, then the square of the
difference of the spinors has a small derivative. So the spinors are near each other at all points.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_snd_sub_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed
open FurtherProofs.MonopoleKnot (SpinorPair)
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Vectors are orthogonal to their products with imaginary quaternions. -/
private theorem inner_mul_imQ (p : ℍ[ℝ]) (a : Fin 3 → ℝ) : ⟪p, p * imQ a⟫ = 0 := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK]
  ring

private theorem inner_imQ_unit (a : Fin 3 → ℝ) (k : Fin 3) : ⟪imQ a, unit k.succ⟫ = a k := by
  rw [real_inner_comm]
  obtain ⟨-, h1, h2, h3⟩ := inner_unit_left (imQ a)
  fin_cases k
  exacts [h1, h2, h3]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- **Spinors that are near each other in the mean** are near each other at all points. Over the
open set `O` the static pairs `x` and `x'` are small variations of the same pair. -/
theorem exists_norm_snd_sub_le (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {B O : Set Y}
    (hB : IsClosed B) (hO : IsOpen O) (hBO : B ⊆ O) {K : ℝ} (hK : 0 ≤ K) : ∃ C, ∀ {ρ τ : ℝ}
      {A φ : Y → ℍ[ℝ]} {V V' : Y → SpinorPair} {x x' : MonopoleFloer.Field Y}, 1 ≤ ρ → 0 ≤ τ →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V → ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V' →
      l4Norm e V ≤ ρ ^ (τ - 1 / 2) → l4Norm e V' ≤ ρ ^ (τ - 1 / 2) →
      (∀ y ∈ O, A y - 2 * star (V y).fst = imQ (x.1 y) ∧ φ y + (V y).snd = x.2 y) →
      (∀ y ∈ O, A y - 2 * star (V' y).fst = imQ (x'.1 y) ∧ φ y + (V' y).snd = x'.2 y) →
      (∀ z ∈ ({x, x'} : Set (MonopoleFloer.Field Y)), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ z.2 ∧
        ∀ y ∈ O, ‖z.2 y‖ ≤ K * ρ ∧ ∀ k,
          ‖spinorDeriv he u (fun _ p => imQ (z.1 p)) (fun _ => z.2) 0 y (unit k)‖ ≤ K * ρ ^ 2) →
      ∀ y ∈ B, ‖(V' y).snd - (V y).snd‖ ≤ C * ρ ^ (3 / 4 + τ / 2) := by
  obtain ⟨O₁, hO₁, hBO₁, hO₁O⟩ := normal_exists_closure_subset hB hO hBO
  obtain ⟨ψ, -, hψ, hψ1, hψO, hψI, -⟩ := exists_cutoff he isClosed_closure hO hO₁O
  obtain ⟨C₁, hC₁, H⟩ := exists_norm_le_of_frameDeriv he hB hO₁ hBO₁
  obtain ⟨C₂, hC₂, H'⟩ := exists_meanNorm_le_l4Norm he ℍ[ℝ]
  refine ⟨√(C₁ * (8 * (K + K ^ 2) + 4 * K * C₂ + √(16 * K ^ 3 * C₂))),
    fun {ρ τ A φ V V' x x'} hρ hτ hV hV' hV4 hV4' hx hx' hz y hy => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨T, hT⟩ : ∃ T : Y → ℍ[ℝ], T = fun y => (V' y).snd - (V y).snd := ⟨_, rfl⟩
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ T := by
    rw [hT]
    exact (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp (hV'.sub hV)
  have hTO (y : Y) (hy : y ∈ O) : T y = x'.2 y - x.2 y := by
    rw [hT, ← (hx y hy).2, ← (hx' y hy).2, add_sub_add_left_eq_sub]
  have hTn (y : Y) : ‖T y‖ ≤ ‖V' y‖ + ‖V y‖ := by
    rw [hT]
    exact (norm_sub_le _ _).trans (add_le_add (WithLp.norm_snd_le _ _) (WithLp.norm_snd_le _ _))
  obtain ⟨hxs', hd'⟩ := hz x' (.inr rfl)
  obtain ⟨hxs, hd⟩ := hz x (.inl rfl)
  have hTK (y : Y) (hy : y ∈ O) : ‖T y‖ ≤ 2 * K * ρ := by
    rw [hTO y hy]
    exact (norm_sub_le _ _).trans (by linarith [(hd y hy).1, (hd' y hy).1])
  -- the derivative of the square
  have key (k : Fin 3) (y : Y) (hy : y ∈ O) : |2 * ⟪T y, frameDeriv e k T y⟫| ≤
      4 * (K + K ^ 2) * ρ ^ 2 * (‖V' y‖ + ‖V y‖) := by
    obtain ⟨n, hn⟩ : ∃ n, n = imQ (direction he u y) := ⟨_, rfl⟩
    have h1 (z : MonopoleFloer.Field Y) : frameDeriv e k z.2 y =
        spinorDeriv he u (fun _ p => imQ (z.1 p)) (fun _ => z.2) 0 y (unit k.succ) +
          (1 / 2 * z.1 y k) • (z.2 y * n) := by
      rw [spinorDeriv, pathDeriv_unit_succ, inner_imQ_unit, ← hn, sub_add_cancel]
    have h2 : frameDeriv e k x'.2 y = frameDeriv e k T y + frameDeriv e k x.2 y := by
      rw [← frameDeriv_fun_add e k (hTs.mdifferentiableAt (by simp))
        (hxs.mdifferentiableAt (by simp))]
      refine frameDeriv_eq_of_eventuallyEq (eventually_of_mem (hO.mem_nhds hy) fun p hp => ?_) k
      rw [hTO p hp, sub_add_cancel]
    have h3 : x'.2 y = T y + x.2 y := by rw [hTO y hy, sub_add_cancel]
    rw [h1, h1, h3] at h2
    obtain ⟨D, hD⟩ : ∃ D, D = spinorDeriv he u (fun _ p => imQ (x.1 p)) (fun _ => x.2) 0 y
      (unit k.succ) := ⟨_, rfl⟩
    obtain ⟨D', hD'⟩ : ∃ D, D = spinorDeriv he u (fun _ p => imQ (x'.1 p)) (fun _ => x'.2) 0 y
      (unit k.succ) := ⟨_, rfl⟩
    rw [← hD, ← hD'] at h2
    have h4 : frameDeriv e k T y = D' - D + (1 / 2 * x'.1 y k) • (T y * n) +
        (1 / 2 * (x'.1 y k - x.1 y k)) • (x.2 y * n) := by
      rw [← sub_eq_iff_eq_add] at h2
      rw [← h2, add_mul]
      module
    have h5 : |x'.1 y k - x.1 y k| ≤ 2 * (‖V' y‖ + ‖V y‖) := by
      have h6 : imQCLM (x'.1 y - x.1 y) = 2 * star (V y).fst - 2 * star (V' y).fst := by
        have e1 : imQCLM (x.1 y) = A y - 2 * star (V y).fst := (hx y hy).1.symm
        have e2 : imQCLM (x'.1 y) = A y - 2 * star (V' y).fst := (hx' y hy).1.symm
        rw [map_sub, e1, e2, sub_sub_sub_cancel_left]
      have h7 (W : SpinorPair) : ‖2 * star W.fst‖ ≤ 2 * ‖W‖ := by
        rw [two_mul, two_mul]
        exact (norm_add_le _ _).trans (by
          rw [norm_star]
          exact add_le_add (WithLp.norm_fst_le _ _) (WithLp.norm_fst_le _ _))
      have h8 := abs_real_inner_le_norm (imQ (x'.1 y - x.1 y)) (unit k.succ)
      rw [inner_imQ_unit, norm_unit, mul_one, show imQ _ = _ from h6] at h8
      exact h8.trans ((norm_sub_le _ _).trans (by linarith [h7 (V y), h7 (V' y)]))
    have h6 : ‖x.2 y * n‖ ≤ K * ρ := by
      rw [norm_mul, hn, LargeField.norm_imQ (hu1 y), mul_one]
      exact (hd y hy).1
    rw [h4, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hn, inner_mul_imQ,
      mul_zero, add_zero, ← hn]
    have h7 : ‖D' - D‖ ≤ 2 * K * ρ ^ 2 := by
      rw [hD, hD']
      exact (norm_sub_le _ _).trans (by linarith [(hd y hy).2 k.succ, (hd' y hy).2 k.succ])
    have h8 := (abs_real_inner_le_norm (T y) (D' - D)).trans (mul_le_mul (hTn y) h7 (norm_nonneg _)
      (by positivity))
    have h9 := (abs_real_inner_le_norm (T y) (x.2 y * n)).trans (mul_le_mul (hTK y hy) h6
      (norm_nonneg _) (by positivity))
    have h10 := mul_le_mul h5 h9 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h10
    rw [mul_add, ← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  -- the square, cut off
  obtain ⟨h, hh⟩ : ∃ h : Y → ℂ, h = fun y => Complex.ofRealCLM (ψ y * ‖T y‖ ^ 2) := ⟨_, rfl⟩
  have hsq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => ‖T y‖ ^ 2 := (contDiff_norm_sq ℝ).comp_contMDiff hTs
  have hhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h := by
    rw [hh]
    exact Complex.ofRealCLM.contMDiff.comp (hψ.mul hsq)
  have hhn (y : Y) : ‖h y‖ = ψ y * ‖T y‖ ^ 2 := by
    rw [hh]
    exact (Complex.norm_real _).trans
      (Real.norm_of_nonneg (mul_nonneg (hψI y).1 (sq_nonneg _)))
  have hhT (y : Y) : ‖h y‖ ≤ 2 * K * ρ * ‖T y‖ ∧ ‖h y‖ ≤ (2 * K * ρ) ^ 2 := by
    rw [hhn]
    by_cases hy : y ∈ O
    · have h1 := mul_le_of_le_one_left (sq_nonneg ‖T y‖) (hψI y).2
      have h2 := hTK y hy
      exact ⟨h1.trans (by nlinarith [norm_nonneg (T y)]),
        h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hψO h), zero_mul]
      exact ⟨by positivity, by positivity⟩
  obtain ⟨g, hg⟩ : ∃ g : Y → ℝ, g = (fun y => ‖V' y‖) + fun y => ‖V y‖ := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ hV'.continuous.norm.add hV.continuous.norm
  have hg4 : l4Norm e g ≤ 2 * ρ ^ (τ - 1 / 2) := by
    have h1 := l4Norm_add_le he hV'.continuous.norm hV.continuous.norm
    have h2 (V : Y → SpinorPair) : l4Norm e (fun y => ‖V y‖) = l4Norm e V := by
      rw [l4Norm, eLpNorm_norm, l4Norm]
    rw [h2, h2, ← hg] at h1
    linarith
  have hgy (y : Y) : g y = ‖V' y‖ + ‖V y‖ := congrFun hg y
  have hgn (y : Y) : ‖g y‖ = g y := Real.norm_of_nonneg (by rw [hgy]; positivity)
  have hT4 : l4Norm e T ≤ 2 * ρ ^ (τ - 1 / 2) := by
    refine (l4Norm_le_mul he zero_le_one hgc fun y => ?_).trans ((one_mul _).trans_le hg4)
    rw [one_mul, hgn, hgy]
    exact hTn y
  have hone {y : Y} (hy : y ∈ O₁) : ψ =ᶠ[𝓝 y] fun _ => 1 :=
    eventually_nhdsSet_iff_forall.1 hψ1 y (subset_closure hy)
  have h1 := H (w := fun y => 4 * (K + K ^ 2) * ρ ^ 2 * g y) (S := (2 * K * ρ) ^ 2)
    (a := 4 * (K + K ^ 2) * ρ ^ 2 * (2 * ρ ^ (τ - 1 / 2)))
    (b := 2 * K * ρ * (C₂ * (2 * ρ ^ (τ - 1 / 2)))) hhs (continuous_const.mul hgc)
    (fun y hy k => ?_) ?_ (fun y => (hhT y).2) ?_ y hy
  · obtain ⟨p, hp⟩ : ∃ p, p = ρ ^ (3 / 2 + τ) := ⟨_, rfl⟩
    have e1 : ρ ^ 2 * ρ ^ (τ - 1 / 2) = p := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
      norm_num
      ring_nf
    have hp0 : 0 < p := hp ▸ Real.rpow_pos_of_pos hρ0 _
    have e2 : ρ * ρ ^ (τ - 1 / 2) ≤ p := by
      rw [← e1]
      gcongr
      exact le_self_pow₀ hρ two_ne_zero
    have e3 : √((2 * K * ρ) ^ 2 * (2 * K * ρ * (C₂ * (2 * ρ ^ (τ - 1 / 2))))) ≤
        √(16 * K ^ 3 * C₂) * p := by
      rw [← Real.sqrt_sq hp0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have e4 : ρ ≤ p := by
        rw [hp]
        exact Real.self_le_rpow_of_one_le hρ (by linarith)
      calc _ = 16 * K ^ 3 * C₂ * (ρ * (ρ ^ 2 * ρ ^ (τ - 1 / 2))) := by ring
        _ ≤ 16 * K ^ 3 * C₂ * (p * p) := by rw [e1]; gcongr
        _ = _ := by ring
    have e4 : (ρ ^ (3 / 4 + τ / 2)) ^ 2 = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, hp]
      norm_num
      ring_nf
    rw [hhn, (hone (hBO₁ hy)).self_of_nhds, one_mul] at h1
    have h2 : ‖T y‖ ^ 2 ≤ C₁ * (8 * (K + K ^ 2) + 4 * K * C₂ + √(16 * K ^ 3 * C₂)) * p := by
      rw [mul_assoc C₁]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
      have e5 : 4 * (K + K ^ 2) * ρ ^ 2 * (2 * ρ ^ (τ - 1 / 2)) = 8 * (K + K ^ 2) * p := by
        rw [← e1]
        ring
      have e6 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 4 * K * C₂)
      linarith
    rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (a := √_ * _) (by positivity)]
    refine sq_le_sq.1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), e4]
    rwa [hT] at h2
  · have h2 : h =ᶠ[𝓝 y] fun p => Complex.ofRealCLM (‖T p‖ ^ 2) := (hone hy).mono fun p hp => by
      rw [hh]
      simp only [hp, one_mul]
    have hTy := hTs.mdifferentiableAt (by simp) (x := y)
    have h3 : frameDeriv e k (fun p => ‖T p‖ ^ 2) y = 2 * ⟪T y, frameDeriv e k T y⟫ := by
      have h4 : frameDeriv e k (fun p => ⟪T p, T p⟫) y = ⟪frameDeriv e k T y, T y⟫ +
        ⟪T y, frameDeriv e k T y⟫ := frameDeriv_fun_bilin e k (innerSL ℝ) hTy hTy
      simp only [real_inner_self_eq_norm_sq] at h4
      rw [h4, real_inner_comm, two_mul]
    rw [frameDeriv_eq_of_eventuallyEq h2, frameDeriv_clm_apply e k Complex.ofRealCLM
      (hsq.mdifferentiableAt (by simp)), h3]
    rw [hgy]
    exact (Complex.norm_real _).trans_le (key k y (hO₁O (subset_closure hy)))
  · refine (l4Norm_le_mul he (c := 4 * (K + K ^ 2) * ρ ^ 2) (by positivity) hgc fun y => ?_).trans
      (mul_le_mul_of_nonneg_left hg4 (by positivity))
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  · refine (meanNorm_le_mul he hTs.continuous (by positivity) fun y => (hhT y).1).trans
      (mul_le_mul_of_nonneg_left ((H' T hTs.continuous).trans
        (mul_le_mul_of_nonneg_left hT4 hC₂)) (by positivity))

end SeibergWitten.VortexSurface
