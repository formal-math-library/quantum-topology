/-
Small variations near a zero of the perturbation, off the ray of vortices.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatParts
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinMeans
import Canon.Lemmas.SeibergWitten.ZeroLine.MassiveBound
import Canon.Lemmas.SeibergWitten.ZeroLine.NearPairs
import Canon.Lemmas.SeibergWitten.ZeroLine.PieceCutoff
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small variations off the ray of vortices

Near a zero of the perturbation, but off the ray of vortices, the part `β` of the spinor is as large
as the spinor. There the linearised Seiberg-Witten equations have mass, so they bound a small
variation and all of its derivatives.

## Main results

* `SeibergWitten.ZeroLine.IsNearSlices.exists_pathMean_le_of_massive`: test fields.
* `SeibergWitten.ZeroLine.IsNearSlices.exists_hasLocalSquares_of_massive`: small variations.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Test fields where the part `β` of the spinor is large.** -/
theorem IsNearSlices.exists_pathMean_le_of_massive {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
      {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]},
      IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ∀ {W : ℝ → Y → SpinorPair}, IsTestField {q | q.2 ∈ f '' D} W →
      (∀ t, ∀ p ∈ D, W t (f p) ≠ 0 → c p.1 ≤ K * (‖μ‖ * ‖p.2‖ + ‖μ‖ ^ (2 / 3 : ℝ))) →
        (∀ {s : ℝ}, s = 1 ∨ s = -1 → ∀ {F : ℝ → Y → SpinorPair} {a : ℝ}, IsCompactPath F → 0 ≤ a →
          (∀ t, ∀ y ∉ f '' D, F t y = 0) →
          (∀ t, ∀ p ∈ D, ‖F t (f p)‖ ≤ a * √(fieldSize (c p.1) μ p.2) * ‖W t (f p)‖) →
            pathMean e F ≤ C * (a * pathMean e (pathHessian he u s A φ W))) ∧
        pathFour e W ≤ C * (pathMean e W + pathMean e (pathHessian he u 1 A φ W)) := by
  obtain ⟨ε, C₂, hε, hC₂, h2⟩ := IsNearSlices.exists_pair_le (Y := Y) hκ
  obtain ⟨C₃, hC₃, h3⟩ := IsFlatRegion.exists_pathFour_parts_le (Y := Y)
  refine ⟨ε, hε, fun K => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := exists_fieldSize_le hκ K
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C₁ * C₂ + C₂ * (2 + C₁ * C₂) + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ by positivity
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact le_add_of_nonneg_left (by positivity)
  have hBB : B ≤ B ^ 2 := le_self_pow₀ hB1 two_ne_zero
  refine ⟨B * (2 * (C₃ + 1)), by positivity,
    fun {e he u v m n w D f μ c g A φ} hN hn hA hφ W hW hWc =>
      ⟨fun {s} hs F a hF ha hF0 hFa => ?_, ?_⟩⟩
  · obtain ⟨x, y, S, E, -, -, -, -, -, hD, -, hEi, -, hE, -, -, -, iE, -⟩ :=
      h2 hN hn hA hφ hs hW
    obtain ⟨N, hN0⟩ : ∃ N, N = pathMean e (pathHessian he u s A φ W) := ⟨_, rfl⟩
    have hN1 : 0 ≤ N := hN0 ▸ pathMean_nonneg _
    rw [← hN0] at iE ⊢
    have k1 : pathMean e F ^ 2 ≤ 2 * a ^ 2 * C₁ * (C₂ * N ^ 2) := by
      rw [hN.isFlatRegion.pathMean_sq_eq he hN.injOn hF.1 hF.2 hF0 hs]
      refine (integral_integral_mono (g := fun b z => 2 * a ^ 2 * C₁ * E b z) (hEi.const_mul _)
        (fun b z => indicator_nonneg (fun _ _ => sq_nonneg _) _) fun b z => ?_).trans ?_
      · have l1 : 0 ≤ 2 * a ^ 2 * C₁ * E b z :=
          mul_nonneg (by positivity) ((sq_nonneg _).trans (hE b z).1)
        by_cases hb : (b.im, z) ∈ D
        · rw [indicator_of_mem hb]
          refine (pow_le_pow_left₀ (norm_nonneg _) (hFa (s * b.re) _ hb) 2).trans ?_
          rcases eq_or_ne (W (s * b.re) (f (b.im, z))) 0 with l3 | l3
          · rw [l3, norm_zero, mul_zero, zero_pow two_ne_zero]
            exact l1
          · have l4 : ‖W (s * b.re) (f (b.im, z))‖ ^ 2 ≤ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) := by
              have l5 := norm_le_norm_add_norm_sub' (W (s * b.re) (f (b.im, z)))
                (slowHalf s v (-v) n (W (s * b.re) (f (b.im, z))))
              rw [(hD b z hb).1, (hD b z hb).2] at l5
              refine (pow_le_pow_left₀ (norm_nonneg _) l5 2).trans ?_
              linarith [sq_nonneg (‖x b z‖ - ‖y b z‖)]
            rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold fieldSize; positivity)]
            calc a ^ 2 * fieldSize (c b.im) μ z * ‖W (s * b.re) (f (b.im, z))‖ ^ 2
                ≤ a ^ 2 * (C₁ * ‖betaSection μ (g b.im) z‖ ^ 2) *
                    (2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (h1 hN.rate_ne_zero (hN.isPotential _) z
                    (hWc _ _ hb l3)) (sq_nonneg _)) l4 (sq_nonneg _) (by positivity)
              _ = 2 * a ^ 2 * C₁ *
                  (‖betaSection μ (g b.im) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hE b z).2.2.2 (by positivity)
        · rwa [indicator_of_notMem hb]
      · simp only [integral_const_mul]
        exact mul_le_mul_of_nonneg_left iE (by positivity)
    refine le_trans (le_of_sq_le_sq (b := B * (a * N)) (k1.trans ?_) (by positivity)) ?_
    · rw [mul_pow, mul_pow,
        show 2 * a ^ 2 * C₁ * (C₂ * N ^ 2) = 2 * C₁ * C₂ * (a ^ 2 * N ^ 2) by ring]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hBB) (by positivity)
      rw [hB]
      have : 0 ≤ C₂ * (2 + C₁ * C₂) := by positivity
      linarith
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB0.le (by linarith)) (by positivity)
  · obtain ⟨x, y, S, E, hx, hy, hxc, hyc, h0, hD, hSi, hEi, hS0, hE, hxi, ix, iS, iE, iz⟩ :=
      h2 hN hn hA hφ (.inl rfl) hW
    simp only [slowHalf, if_pos one_pos, one_mul] at hD
    have hW0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : W t y = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun p : ℝ × Y => W p.1 p.2) (x := (t, y)) fun h => hy (hW.2.2 h)
    obtain ⟨k1, k2⟩ := h3 he hN.isFlatRegion hN.injOn hN.isFlatFrame.spinorDirection W x y
      hW.isCompactPath hW0 hx hy hxc hyc h0 hD
    obtain ⟨N, hN0⟩ : ∃ N, N = pathMean e (pathHessian he u 1 A φ W) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = pathMean e W := ⟨_, rfl⟩
    have hN1 : 0 ≤ N := hN0 ▸ pathMean_nonneg _
    have hM1 : 0 ≤ M := hM ▸ pathMean_nonneg _
    rw [← hN0] at iS iE ⊢
    rw [← hM] at ix k1 k2 ⊢
    have hc {r : ℝ} (hr : r ≤ C₂ * (N ^ 2 + M ^ 2 + C₁ * (C₂ * N ^ 2))) : √r ≤ B * (M + N) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hr.trans ?_⟩
      have l1 : C₂ * (1 + C₁ * C₂) ≤ B ^ 2 := by
        refine le_trans ?_ hBB
        rw [hB]
        have : 0 ≤ 2 * C₁ * C₂ := by positivity
        linarith
      have l2 : M ^ 2 + N ^ 2 ≤ (M + N) ^ 2 := by
        rw [add_sq]
        linarith [mul_nonneg hM1 hN1]
      have l3 : 0 ≤ C₂ * (C₁ * C₂) * M ^ 2 := by positivity
      have l4 := mul_le_mul l1 l2 (by positivity) (by positivity)
      rw [mul_pow]
      linarith
    have h4 {r : ℝ} (hr : r ≤ ∫ b, ∫ z, E b z) : √r ≤ B * (M + N) := by
      refine hc ((hr.trans iE).trans (mul_le_mul_of_nonneg_left ?_ hC₂.le))
      have : 0 ≤ M ^ 2 + C₁ * (C₂ * N ^ 2) := by positivity
      linarith
    have h5 := h4 (integral_integral_mono hEi (fun _ _ => sq_nonneg _) fun b z => (hE b z).1)
    have h6 := h4 (integral_integral_mono hEi (fun _ _ => sq_nonneg _) fun b z => (hE b z).2.1)
    have h7 := h4 (integral_integral_mono hEi (fun _ _ => sq_nonneg _) fun b z => (hE b z).2.2.1)
    have h8 : √(∫ b, ∫ z, ‖fderiv ℝ (x b) z‖ ^ 2) ≤ B * (M + N) := by
      refine hc (iz.trans (mul_le_mul_of_nonneg_left ?_ hC₂.le))
      have l0 (F : ℂ → ℂ → ℝ) (hF : Integrable fun p : ℂ × ℂ => F p.1 p.2) :
          ∫ b, ∫ z, F b z = ∫ p : ℂ × ℂ, F p.1 p.2 := (integral_prod _ hF).symm
      have l1 := (hxi.fun_add (hEi.const_mul C₁))
      refine (integral_integral_mono (g := fun b z => S b z + (‖x b z‖ ^ 2 + C₁ * E b z))
        (hSi.fun_add l1) (fun b z => add_nonneg (hS0 b z)
          (mul_nonneg (by unfold fieldSize; positivity) (sq_nonneg _)))
            fun b z => add_le_add_right ?_ _).trans ?_
      · rw [add_mul, one_mul]
        refine add_le_add_right ?_ _
        have l2 := mul_nonneg hC₁.le ((sq_nonneg _).trans (hE b z).1)
        rcases eq_or_ne (x b z) 0 with l3 | l3
        · simpa [l3] using l2
        · have hb : (b.im, z) ∈ D := by_contra fun hb => l3 (h0 b z hb).1
          have l4 : W b.re (f (b.im, z)) ≠ 0 := fun l5 => l3 (by
            rw [← norm_eq_zero, ← (hD b z hb).1, l5, (isLinearMap_slowPart _ _ _).map_zero,
              norm_zero])
          have l5 := h1 hN.rate_ne_zero (hN.isPotential _) z (hWc _ _ hb l4)
          have l6 := mul_le_mul_of_nonneg_right l5 (sq_nonneg ‖x b z‖)
          have l7 := mul_le_mul_of_nonneg_left (hE b z).2.2.2 hC₁.le
          have l8 : 0 ≤ C₁ * ‖betaSection μ (g b.im) z‖ ^ 2 * ‖y b z‖ ^ 2 := by positivity
          linarith
      · rw [l0 (fun b z => S b z + (‖x b z‖ ^ 2 + C₁ * E b z)) (hSi.fun_add l1),
          integral_add hSi l1, integral_add hxi (hEi.const_mul C₁), integral_const_mul, ← l0 S hSi,
          ← l0 (fun b z => ‖x b z‖ ^ 2) hxi, ← l0 E hEi, iS, add_assoc]
        have l2 := mul_le_mul_of_nonneg_left iE hC₁.le
        linarith
    have h9 {P r r' : ℝ} (hP : P ^ 2 ≤ C₃ * (√r + M) * √r') (hr : √r ≤ B * (M + N))
        (hr' : √r' ≤ B * (M + N)) : P ≤ (C₃ + 1) * (B * (M + N)) := by
      have l1 : M ≤ B * (M + N) := (le_add_of_nonneg_right hN1).trans
        (le_mul_of_one_le_left (by positivity) hB1)
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * (M + N) := ⟨_, rfl⟩
      have hQ0 : 0 ≤ Q := hQ ▸ by positivity
      rw [← hQ] at hr hr' l1 ⊢
      refine le_of_sq_le_sq (hP.trans ?_) (by positivity)
      calc C₃ * (√r + M) * √r' ≤ C₃ * (Q + Q) * Q :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hr l1) hC₃) hr' (Real.sqrt_nonneg _)
              (by positivity)
        _ ≤ ((C₃ + 1) * Q) ^ 2 := by
          have l2 : 0 ≤ (C₃ ^ 2 + 1) * Q ^ 2 := by positivity
          linarith
    have h10 := (hW.isCompactPath.slowPart (v := fun _ _ => v) (m := fun _ _ => -v)
      (n := fun _ => n) continuous_const continuous_const continuous_const).1
    have h11 := (h10.norm_le_add he (hW.isCompactPath.sub h10) zero_le_one zero_le_one (h := W)
      fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _).2
    have h12 := h9 k1 h5 h8
    have h13 := h9 k2 h6 h7
    rw [one_mul, one_mul] at h11
    refine h11.trans ((add_le_add h12 h13).trans_eq (by ring))

/-- **Small variations on a piece off the ray of vortices.** -/
theorem IsNearSlices.exists_hasLocalSquares_of_massive {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u x ≠ 0) →
    ∀ K : ℝ, ∃ C : ℝ, ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ}
      {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {v' m' : ℝ → Y → Fin 3 → ℝ}
      {ξ Λ : ℝ → Y → ℝ} {l : ℝ}, IsNearSlices he u v m n w D f κ ε μ c g A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      Continuous (fun p : ℝ × Y => v' p.1 p.2) → Continuous (fun p : ℝ × Y => m' p.1 p.2) →
      0 < l → l ≤ 1 → IsZeroPiece e D f μ c K l ξ Λ →
      (∀ t, ∀ p ∈ D, (t, f p) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) →
        c p.1 ≤ K * (‖μ‖ * ‖p.2‖ + ‖μ‖ ^ (2 / 3 : ℝ)) ∧ ‖v' t (f p)‖ ≤ K ∧ ‖m' t (f p)‖ ≤ K) →
        HasLocalSquares he u v' m' C C C l (fun _ _ => 1) ξ Λ A φ ∧
          HasLocalMeans he u C l ξ Λ A φ := by
  obtain ⟨ε, hε, h0⟩ := IsNearSlices.exists_pathMean_le_of_massive (Y := Y) hκ
  refine ⟨ε, hε, fun {e he u} hu hu0 K₀ => ?_⟩
  obtain ⟨C₀, hC₀, h1⟩ := h0 K₀
  obtain ⟨K, hK⟩ : ∃ K, K = |K₀| + 1 := ⟨_, rfl⟩
  have hKK : K₀ ≤ K := (le_abs_self K₀).trans (by linarith)
  have hK1 : 1 ≤ K := by linarith [abs_nonneg K₀]
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC⟩ : ∃ C, C = 200 * (C₀ + 1) * K ^ 4 := ⟨_, rfl⟩
  refine ⟨C, fun {v m n w D f μ c g A φ v' m' ξ Λ l} hN hA hφ hv' hm' hl hl1 hp hT => ?_⟩
  have hξ0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => ξ p.1 p.2) : ξ t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ξ p.1 p.2) h
  have hVK {V : ℝ → Y → SpinorPair} {δ : ℝ} (hδ : 0 ≤ δ) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
      {W : ℝ → Y → SpinorPair}
      (hW : ∀ t y, (t, y) ∉ tsupport (fun p : ℝ × Y => ξ p.1 p.2) → W t y = 0)
      (t : ℝ) (p : ℝ × ℂ) (hpD : p ∈ D) : ‖V t (f p)‖ * ‖W t (f p)‖ ≤
        δ * K * √(fieldSize (c p.1) μ p.2) * ‖W t (f p)‖ := by
    by_cases k1 : (t, f p) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
    · obtain ⟨s, hs⟩ := hp.exists_near
      refine mul_le_mul_of_nonneg_right ((hVδ t (f p)).trans ?_) (norm_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hs t p hpD k1).2.2.2.1.trans
        (mul_le_mul_of_nonneg_right hKK (Real.sqrt_nonneg _))) hδ
    · rw [hW t _ k1, norm_zero, mul_zero, mul_zero]
  -- products with cut-off functions
  have key {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} {δ R : ℝ} (hb : ContDiff ℝ ∞ b)
      (hb0 : HasCompactSupport b)
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
      (hδ : 0 ≤ δ) (hCδ : C * δ ≤ 1) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ t y)
      (hR1 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ≤ l * R)
      (hR2 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
      (hR3 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t •
        (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
      IsCompactPath (fun t y => (ξ t y * b t) • V t y) ∧
      pathMean e (fun t y => (ξ t y * b t) • V t y) ≤ l * R ∧
      pathFour e (fun t y => (ξ t y * b t) • V t y) ≤ 23 * C₀ * K * R ∧
      pathMean e (fun t y => ‖V t y‖ • (ξ t y * b t) • V t y) ≤ 22 * C₀ * K ^ 2 * δ * R := by
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    obtain ⟨i1, i2, -, i3⟩ := hp.pathMean_cutoff_le (he := he) hu hu0 hKK hK1 hl hl1 hA hφ hb hb0 hV
      hR1 hR2 hR3
    have hMt : IsTestField {q | q.2 ∈ f '' D} fun t y => (ξ t y * b t) • V t y :=
      i1.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hV
    have hQt : IsTestField {q | q.2 ∈ f '' D} fun t y =>
        (ξ t y * b t) • pathQuadratic (direction he u y) (V t y) (V t y) :=
      i1.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
        ((((contMDiff_quadraticBilin hn).comp contMDiff_snd).clm_apply hV).clm_apply hV)
    have hQM (t : ℝ) (y : Y) : ‖(ξ t y * b t) • pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤
        2 * (‖V t y‖ * ‖(ξ t y * b t) • V t y‖) := by
      have k1 := mul_le_mul_of_nonneg_left (norm_pathQuadratic_le_mul
        (dotProduct_direction_self he u (hu0 y)) (V t y) (V t y)) (norm_nonneg (ξ t y * b t))
      rw [norm_smul, norm_smul]
      linarith
    obtain ⟨M, hM⟩ : ∃ M, M = fun t y => (ξ t y * b t) • V t y := ⟨_, rfl⟩
    have hMT (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => ξ p.1 p.2) : M t y = 0 := by
      simp only [hM, hξ0 t y h, zero_mul, zero_smul]
    have hVM := hVK hδ hVδ hMT
    have hM0 (t : ℝ) (y : Y) (hy : y ∉ f '' D) : M t y = 0 := by
      rw [hM]
      exact hMt.apply_eq_zero hy
    simp only [← congrFun (congrFun hM _) _] at hQM
    rw [← hM] at i2 i3 hMt ⊢
    simp only [← congrFun (congrFun hM _) _]
    have hVc : IsCompactPath fun t y => ‖V t y‖ • M t y :=
      hMt.isCompactPath.of_eq_zero (hV.continuous.norm.smul hMt.1.continuous) fun t y h => by
        rw [h, smul_zero]
    obtain ⟨j1, j2⟩ := h1 hN hn hA hφ hMt fun t p hpD k =>
      (hT t p hpD (by_contra fun k' => k (hMT t _ k'))).1
    obtain ⟨N, hN0⟩ : ∃ N, N = pathMean e (pathHessian he u 1 A φ M) := ⟨_, rfl⟩
    have hN1 : 0 ≤ N := hN0 ▸ pathMean_nonneg _
    have k1 := j1 (.inl rfl) hQt.isCompactPath (by positivity : 0 ≤ 2 * (δ * K))
      (fun t y hy => hQt.apply_eq_zero hy) fun t p hpD => (hQM t (f p)).trans (by
        linarith [hVM t p hpD])
    have k2 := j1 (.inl rfl) hVc (by positivity : 0 ≤ δ * K)
      (fun t y hy => by rw [hM0 t y hy, smul_zero]) fun t p hpD => by
        rw [norm_smul, norm_norm]
        exact hVM t p hpD
    have k3 := ((hMt.pathHessian (he := he) hu hu0 hA hφ 1).isCompactPath.add
      hQt.isCompactPath).norm_le_add he hQt.isCompactPath zero_le_one zero_le_one
        (h := pathHessian he u 1 A φ M) fun t y => by
          rw [one_mul, one_mul]
          exact norm_le_add_norm_add _ _
    rw [← hN0] at k1 k2 j2
    have k4 : N ≤ 22 * (K * R) := by
      have l1 : 4 * C₀ * K * δ ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right ?_ hδ).trans hCδ
        have l2 : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
        rw [hC]
        exact mul_le_mul (by linarith) l2 (by positivity) (by positivity)
      have l2 := mul_le_mul_of_nonneg_right l1 hN1
      have l3 := k3.1
      rw [← hN0, one_mul, one_mul] at l3
      linarith [l3.trans (add_le_add i3 k1)]
    refine ⟨hMt.isCompactPath, i2, j2.trans ?_, k2.trans ?_⟩
    · have l1 : l * R ≤ K * R := mul_le_mul_of_nonneg_right (hl1.trans hK1) hR
      rw [show 23 * C₀ * K * R = C₀ * (K * R + 22 * (K * R)) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add (i2.trans l1) k4) hC₀.le
    · rw [show 22 * C₀ * K ^ 2 * δ * R = C₀ * (δ * K * (22 * (K * R))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k4 (by positivity)) hC₀.le
  refine ⟨fun b V δ R hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3 => ?_,
    fun b V δ R s hb hb0 hV hδ hCδ hs hVδ hR1 hR2 hR3 => ?_⟩
  · obtain ⟨i0, i1, i2, i3⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    have hCK (i : ℕ) (hi : i ≤ 4) : 200 * C₀ * K ^ i ≤ C := by
      rw [hC]
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ hK1 hi) (by positivity) (by positivity)
    refine ⟨i2.trans ?_, ?_, fun U hU => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hR
      have k1 := hCK 1 (by norm_num)
      have k2 : 0 ≤ C₀ * K ^ 1 := by positivity
      linarith
    · refine (i0.pathFour_le_mul he (by positivity : 0 ≤ 5 * K ^ 2) fun t y => ?_).trans ?_
      · by_cases k1 : (t, y) ∈ tsupport fun p : ℝ × Y => ξ p.1 p.2
        · obtain ⟨p, hpD, rfl⟩ := hp.subset k1
          obtain ⟨-, k2, k3⟩ := hT t p hpD k1
          have hn1 := dotProduct_direction_self he u (hu0 (f p))
          have k4 := norm_slowPart_sub_slowPart_le (v := 0) (m := 0) hn1 (v' t (f p)) (m' t (f p))
            (V t (f p))
          have k5 : ‖slowPart 0 0 (direction he u (f p)) (V t (f p))‖ ≤ ‖V t (f p)‖ := by
            have l1 := norm_slowHalf_le (v := 0) (m := 0) (by simp) (by simp) hn1.le 1 (V t (f p))
            rwa [slowHalf, if_pos one_pos] at l1
          rw [norm_smul, norm_smul, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have k6 := mul_le_mul (k3.trans hKK) (k2.trans hKK) (norm_nonneg _) (by linarith)
          have k7 : K ≤ K ^ 2 := le_self_pow₀ hK1 two_ne_zero
          have k8 : (2 * (‖m' t (f p)‖ * ‖v' t (f p)‖) + ‖v' t (f p)‖) * ‖V t (f p)‖ ≤
              3 * K ^ 2 * ‖V t (f p)‖ :=
            mul_le_mul_of_nonneg_right (by linarith [k2.trans hKK]) (norm_nonneg _)
          have k9 : 1 * ‖V t (f p)‖ ≤ K ^ 2 * ‖V t (f p)‖ :=
            mul_le_mul_of_nonneg_right (hK1.trans k7) (norm_nonneg _)
          rw [sub_zero, sub_zero, norm_zero, zero_mul, add_zero] at k4
          have k10 := norm_sub_le (V t (f p)) (slowPart (v' t (f p)) (m' t (f p))
            (direction he u (f p)) (V t (f p)))
          have k11 := norm_le_norm_add_norm_sub' (slowPart (v' t (f p)) (m' t (f p))
            (direction he u (f p)) (V t (f p))) (slowPart 0 0 (direction he u (f p)) (V t (f p)))
          rw [fastVariation, one_smul]
          linarith
        · rw [hξ0 t y k1, zero_mul, zero_smul, zero_smul, norm_zero, mul_zero]
      · have k1 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 5 * K ^ 2)
        have k2 := mul_le_mul_of_nonneg_right (hCK 3 (by norm_num)) hR
        have k3 : 0 ≤ C₀ * K ^ 3 * R := by positivity
        linarith
    · obtain ⟨j1, -, j3⟩ := hp.pathMean_pathHessian_cutoff_le (he := he) hu hu0 hKK hK1 hl hl1 hA
        hφ hU
      obtain ⟨a, ha⟩ : ∃ a, a = meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U + l *
          meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (pathHessian he u (-1) A φ U) := ⟨_, rfl⟩
      have hZ0 (t : ℝ) (y : Y) (h : (t, y) ∉ tsupport fun p : ℝ × Y => ξ p.1 p.2) :
          ξ t y • U t y = 0 := by rw [hξ0 t y h, zero_smul]
      have hZc : IsCompactPath fun t y => ‖V t y‖ • ξ t y • U t y :=
        j1.isCompactPath.of_eq_zero (hV.continuous.norm.smul j1.1.continuous) fun t y h => by
          rw [h, smul_zero]
      have k1 := (h1 hN hn hA hφ j1 fun t p hpD k =>
        (hT t p hpD (by_contra fun k' => k (hZ0 t _ k'))).1).1 (.inr rfl) hZc
        (by positivity : 0 ≤ δ * K) (fun t y hy => by rw [j1.apply_eq_zero hy, smul_zero])
        fun t p hpD => by
          rw [norm_smul, norm_norm]
          exact hVK hδ hVδ hZ0 t p hpD
      rw [← ha] at j3 ⊢
      have k2 : |∫ p : ℝ × Y, ξ p.1 p.2 ^ 2 * b p.1 *
          ⟪pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2), U p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤
            2 * (pathMean e (fun t y => (ξ t y * b t) • V t y) *
              pathMean e fun t y => ‖V t y‖ • ξ t y • U t y) := by
        refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (.of_forall fun _ => abs_nonneg _) ((i0.integrable_norm_mul_norm he hZc).const_mul 2)
          (.of_forall fun p => ?_))).trans ((integral_const_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (i0.integral_norm_mul_norm_le he hZc) zero_le_two))
        have l1 := (abs_real_inner_le_norm (pathQuadratic (direction he u p.2) (V p.1 p.2)
          (V p.1 p.2)) (U p.1 p.2)).trans (mul_le_mul_of_nonneg_right (norm_pathQuadratic_le_mul
            (dotProduct_direction_self he u (hu0 p.2)) _ _) (norm_nonneg _))
        have l2 := mul_le_mul_of_nonneg_left l1 (abs_nonneg (ξ p.1 p.2 ^ 2 * b p.1))
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm] at l2 ⊢
        linarith
      have hN' := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ fun t y => ξ t y • U t y)
      have k3 := mul_le_mul i1 k1 (pathMean_nonneg _) (by positivity)
      have k4 := mul_le_mul_of_nonneg_left j3 (by positivity : 0 ≤ 2 * C₀ * δ * K * R)
      have k5 := mul_le_mul_of_nonneg_right (hCK 2 (by norm_num))
        (mul_nonneg (mul_nonneg hδ hR) (ha ▸ add_nonneg (meanOn_nonneg _)
          (mul_nonneg hl.le (meanOn_nonneg _)) : 0 ≤ a))
      have k6 := mul_nonneg (by positivity : 0 ≤ C₀ * K ^ 2)
        (mul_nonneg (mul_nonneg hδ hR) (ha ▸ add_nonneg (meanOn_nonneg _)
          (mul_nonneg hl.le (meanOn_nonneg _)) : 0 ≤ a))
      linarith
  · obtain ⟨i0, i1, i2, i3⟩ := key hb hb0 hV hδ hCδ hVδ hR1 hR2 hR3
    have hR : 0 ≤ R := (meanOn_nonneg _).trans hR2
    obtain ⟨T, hT'⟩ : ∃ T, T = tsupport fun p : ℝ × Y => ξ p.1 p.2 := ⟨_, rfl⟩
    have hTc : IsClosed T := hT' ▸ isClosed_tsupport _
    rw [← hT'] at hξ0 hT
    have hs0 : 0 < s := by linarith
    have hVc : IsCompactPath fun t y => ‖V t y‖ • (ξ t y * b t) • V t y :=
      i0.of_eq_zero (hV.continuous.norm.smul i0.1) fun t y h => by rw [h, smul_zero]
    obtain ⟨s₀, hs₀⟩ := hp.exists_near
    rw [← hT'] at hs₀
    have := isFiniteMeasure_frameVolume he
    have hS : IsClosed {p : ℝ × Y | p ∈ T ∧ l * ‖V p.1 p.2‖ ≤ δ * s} :=
      hTc.inter (isClosed_le (continuous_const.mul hV.continuous.norm) continuous_const)
    have k1 := pathMean_le_of_thin he (f := fun t y => (ξ t y * b t) • V t y) (a := l / (δ * s))
      (c := δ * s / l) (S := {p | p ∈ T ∧ l * ‖V p.1 p.2‖ ≤ δ * s})
      (k := 2 * Real.pi * (K * l * (K * l) ^ 2)) hVc hb hb0 hS (by positivity) (by positivity)
      (measureReal_inter_Icc_le hS.measurableSet fun t => ?_) (fun t y hq => ?_) (fun t y hq => ?_)
    · refine k1.trans ?_
      obtain ⟨X, hX⟩ : ∃ X, X = ∫ t, (b t ^ 2 + deriv b t ^ 2) := ⟨_, rfl⟩
      have hX0 : 0 ≤ X := hX ▸ integral_nonneg fun _ => by positivity
      rw [← hX]
      have l1 : √(2 * Real.pi * (K * l * (K * l) ^ 2) * X) ≤ 3 * K ^ 2 * l * √(l * X) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * K ^ 2 * l), ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have l2 : 2 * Real.pi * K ^ 3 ≤ 9 * K ^ 4 :=
          mul_le_mul (by linarith [Real.pi_lt_four]) (pow_le_pow_right₀ hK1 (by norm_num))
            (by positivity) (by norm_num)
        have l3 := mul_le_mul_of_nonneg_right l2 (by positivity : 0 ≤ l ^ 3 * X)
        linarith
      have l2 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ 2 * (δ * s / l))
      have l3 : l / (δ * s) * pathMean e (fun t y => ‖V t y‖ • (ξ t y * b t) • V t y) ≤
          22 * C₀ * K ^ 2 * (l * R / s) := by
        refine (mul_le_mul_of_nonneg_left i3 (by positivity)).trans ?_
        rcases eq_or_ne δ 0 with l4 | l4
        · rw [l4, zero_mul, div_zero, zero_mul]
          positivity
        · exact (by field_simp : _ = _).le
      have l4 : 2 * (δ * s / l) * (3 * K ^ 2 * l * √(l * X)) = 6 * K ^ 2 * (s * δ * √(l * X)) := by
        field_simp
        ring
      have l5 : 6 * K ^ 2 ≤ C ∧ 22 * C₀ * K ^ 2 ≤ C := by
        have l6 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
        rw [hC]
        exact ⟨mul_le_mul (by linarith) l6 (by positivity) (by positivity),
          mul_le_mul (by linarith) l6 (by positivity) (by positivity)⟩
      rw [mul_add]
      exact add_le_add (l2.trans (l4.trans_le (mul_le_mul_of_nonneg_right l5.1 (by positivity))))
        (l3.trans (mul_le_mul_of_nonneg_right l5.2 (by positivity)))
    · refine hN.isFlatRegion.measureReal_le he hN.injOn
        (hS.preimage (Continuous.prodMk_right t)).measurableSet (by positivity) (by positivity)
        (s := s₀) fun y hy => ?_
      obtain ⟨p, hpD, rfl⟩ := hp.subset (hT' ▸ hy.1)
      obtain ⟨l1, l2, -⟩ := hs₀ t p hpD hy.1
      exact ⟨p, hpD, rfl, l1.trans (mul_le_mul_of_nonneg_right hKK hl.le),
        l2.trans (mul_le_mul_of_nonneg_right hKK hl.le)⟩
    · by_cases l1 : (t, y) ∈ T
      · have l2 : δ * s < l * ‖V t y‖ := lt_of_not_ge fun l2 => hq ⟨l1, l2⟩
        have l3 : δ ≠ 0 := fun l3 => by
          have l4 := hVδ t y
          rw [l3, zero_mul] at l2 l4
          exact absurd (mul_nonpos_of_nonneg_of_nonpos hl.le l4) l2.not_ge
        rw [norm_smul (‖V t y‖), norm_norm, ← mul_assoc, div_mul_eq_mul_div]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div (by positivity)).2 l2.le)
      · rw [hξ0 t y l1, zero_mul, zero_smul, norm_zero]
        positivity
    · rw [norm_smul, norm_mul, Real.norm_eq_abs (b t), mul_comm (δ * s / l), mul_right_comm,
        mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [le_div_iff₀' hl]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hp.abs_le t y 0).1)
        hl.le).trans hq.2

end SeibergWitten.ZeroLine
