/-
Separate estimates for slow and fast parts near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FastMassive
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowFast
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart

/-!
# Slow and fast parts are bounded separately

If the connection and the spinor change slowly along planes, then the linearised Seiberg-Witten
equations bound the slow and the fast part of a variation separately.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_add`: the linearised equations are additive.
* `SeibergWitten.VortexSurface.IsSlowAlong.exists_pathMean_slow_le`: the estimate.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The parts of a vector in two directions that are nearly orthogonal. -/
private theorem add_le_of_nearly_orthogonal {a b l w w₁ w₂ P₁ P₂ ρ R I : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hl : 0 ≤ l) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hρ : 0 ≤ ρ) (hR : 1 ≤ R)
    (h : a ^ 2 + b ^ 2 + 2 * I = l ^ 2) (h1 : |I| ≤ R * (P₁ + ρ * w₁) * w₂)
    (h2 : P₁ ≤ R * (a + ρ * w₁)) (h3 : P₂ + ρ * w₂ ≤ R * (b + w₂)) (hP₂ : 0 ≤ P₂) (h4 : w₁ ≤ w)
    (h5 : w₂ ≤ 2 * w) : a + P₂ + ρ * w₂ ≤ 36 * R ^ 4 * (l + w) := by
  have hw : 0 ≤ w := hw₁.trans h4
  have hr : 0 ≤ ρ * w₁ := by positivity
  have e1 : ρ * w₂ ≤ R * (b + 2 * w) := by nlinarith
  have e2 : P₁ + ρ * w₁ ≤ 2 * R * (a + ρ * w₁) := by nlinarith
  have e3 : (a + ρ * w₁) * w₂ ≤ 2 * R * (a + b + w) * w := by
    have e4 : ρ * w₁ * w₂ ≤ w * (R * (b + 2 * w)) := by
      have := mul_le_mul h4 e1 (by positivity) hw
      linarith
    have e5 : a * w₂ ≤ R * (a * (2 * w)) := by
      have := mul_le_mul_of_nonneg_left h5 ha
      have e6 : 0 ≤ a * (2 * w) := by positivity
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ R) hb) hw]
  have e4 : |I| ≤ 4 * R ^ 3 * ((a + b + w) * w) := by
    refine h1.trans ?_
    have e5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ R)) hw₂
    have e6 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 2 * R ^ 2)
    nlinarith
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  set T := R ^ 3 * w with hT
  have hTw : w ≤ T := le_mul_of_one_le_left hw hR3
  have e5 : a + b ≤ 2 * l + 17 * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e6 : a ^ 2 + b ^ 2 ≤ l ^ 2 + 8 * T * (a + b + w) := by
      have e7 := (abs_le.1 e4).1
      rw [hT]
      linarith
    nlinarith [sq_nonneg (a - 8 * T), sq_nonneg (b - 8 * T), sq_nonneg (a - b),
      mul_le_mul_of_nonneg_left hTw (by positivity : 0 ≤ T), mul_nonneg hl (hw.trans hTw)]
  have e6 : R * (b + 2 * w) ≤ R * (2 * l + 19 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e7 : 2 * l + 17 * T + R * (2 * l + 19 * T) ≤ 36 * R ^ 4 * (l + w) := by
    have e8 : R ≤ R ^ 4 := le_self_pow₀ hR four_ne_zero
    have e9 : R * T = R ^ 4 * w := by rw [hT]; ring
    have e10 : T ≤ R ^ 4 * w := by
      rw [← e9]
      exact le_mul_of_one_le_left (hw.trans hTw) hR
    have e11 : l ≤ R ^ 4 * l := le_mul_of_one_le_left hl (one_le_pow₀ hR)
    have e12 := mul_le_mul_of_nonneg_right e8 hl
    have e13 : 0 ≤ R ^ 4 * l := by positivity
    linarith
  have e8 : R * (b + w₂) ≤ R * (b + 2 * w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Slow parts are linear. -/
theorem isLinearMap_slowHalf (s : ℝ) (v m n : Fin 3 → ℝ) : IsLinearMap ℝ (slowHalf s v m n) := by
  unfold slowHalf
  split_ifs
  exacts [isLinearMap_slowPart v m n, isLinearMap_slowValue v m n]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equations are additive. -/
theorem pathHessian_add {s : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V W : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => W p.1 p.2)
      (t, y)) : pathHessian he u s A φ (fun t y => V t y + W t y) t y =
        pathHessian he u s A φ V t y + pathHessian he u s A φ W t y := by
  simp only [pathHessian, pathDeriv_add hV hW, fieldTerm_eq_sub, ← symbolBilin_apply, map_add,
    Finset.sum_add_distrib, smul_add]
  abel

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

/-- **Slow and fast parts are bounded separately.** -/
theorem IsSlowAlong.exists_pathMean_slow_le : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V V₁ V₂ : ℝ → Y → SpinorPair),
      1 ≤ K → 1 ≤ ρ → s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → HasMass Ω K ρ φ e → IsTestField Ω V →
      V₁ = (fun t y => slowHalf s (v t y) (m t y) (direction he u y) (V t y)) → V₂ = V - V₁ →
      pathMean e (pathHessian he u s A φ V₁) + pathMeanOne e V₂ + ρ * pathMean e V₂ ≤
        C * K ^ N * (pathMean e (pathHessian he u s A φ V) + pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨C₂, h2⟩ := exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₃, N₃, h3⟩ := exists_abs_integral_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₄, N₄, h4⟩ := exists_pathMeanOne_fast_le (he := he) hu hu0 hv1
  set c := 1 + |C₂| + |C₃| + |C₄|
  refine ⟨36 * c ^ 4, 4 * (N₃ + N₄ + 1), fun K ρ s Ω m A φ V V₁ V₂ hK hρ hs hm hA hφ h hM hV hV₁
    hV₂ => ?_⟩
  set R := c * K ^ (N₃ + N₄ + 1)
  have t1 : IsTestField Ω V₁ := hV₁ ▸ hV.slowHalf hv hm hn s
  have t2 : IsTestField Ω V₂ := hV₂ ▸ hV.sub t1
  have hp (t : ℝ) (y : Y) : slowHalf s (v t y) (m t y) (direction he u y) (V₁ t y) = V₁ t y ∧
      slowHalf s (v t y) (m t y) (direction he u y) (V₂ t y) = 0 ∧ ‖V₁ t y‖ ≤ 1 * ‖V t y‖ ∧
        ‖V₂ t y‖ ≤ 2 * ‖V t y‖ := by
    have hL := isLinearMap_slowHalf s (v t y) (m t y) (direction he u y)
    have h5 : V₂ t y = V t y - V₁ t y := by rw [hV₂]; rfl
    have h6 : V₁ t y = slowHalf s (v t y) (m t y) (direction he u y) (V t y) := by rw [hV₁]
    by_cases h0 : V t y = 0
    · rw [h5, h6, h0, hL.map_zero, sub_zero, hL.map_zero]
      simp
    · have hp : (t, y) ∈ Ω := hV.2.2 (subset_tsupport _ h0)
      have hm1 := h.dotProduct_plane t y hp
      have h7 : ‖V₁ t y‖ ≤ ‖V t y‖ := by
        rw [h6]
        exact norm_slowHalf_le (hv1 t y).le hm1.le (hn1 y).le s _
      have h8 : slowHalf s (v t y) (m t y) (direction he u y) (V₁ t y) = V₁ t y := by
        rw [h6, slowHalf_slowHalf (hv1 t y) hm1 (hn1 y)]
      refine ⟨h8, ?_, by rwa [one_mul], ?_⟩
      · rw [h5, hL.map_sub, h8, ← h6, sub_self]
      · rw [h5]
        linarith [norm_sub_le (V t y) (V₁ t y)]
  have h5 := h2 (K * ρ) s Ω A φ V₁ (one_le_mul_of_one_le_of_one_le hK hρ) hs hA hφ
    (fun t y => h.norm_le t y) t1
  have h6 := h3 K ρ s Ω m A φ V₁ V₂ hK hρ hs hm hA hφ h t1 t2 (fun t y => (hp t y).1)
    fun t y => (hp t y).2.1
  have h7 := h4 K ρ s Ω m A φ V₂ hK hρ hs hA hφ h hM t2 fun t y => (hp t y).2.1
  have h8 : 36 * c ^ 4 * K ^ (4 * (N₃ + N₄ + 1)) = 36 * R ^ 4 := by
    rw [mul_pow, ← pow_mul, mul_comm 4 (N₃ + N₄ + 1), mul_assoc]
  rw [h8]
  have h9 : pathMean e (pathHessian he u s A φ V₁) ^ 2 +
      pathMean e (pathHessian he u s A φ V₂) ^ 2 +
      2 * ∫ p : ℝ × Y, ⟪pathHessian he u s A φ V₁ p.1 p.2, pathHessian he u s A φ V₂ p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) = pathMean e (pathHessian he u s A φ V) ^ 2 := by
    have q1 := IsTestField.pathHessian (he := he) hu hu0 hA hφ t1 s
    have q2 := IsTestField.pathHessian (he := he) hu hu0 hA hφ t2 s
    have q3 := (q1.isCompactPath.integrable_inner he q2.isCompactPath).const_mul 2
    have q4 := (q1.integrable_norm_sq he).add (q2.integrable_norm_sq he)
    have q5 (t : ℝ) (y : Y) : pathHessian he u s A φ V t y =
        pathHessian he u s A φ V₁ t y + pathHessian he u s A φ V₂ t y := by
      rw [← pathHessian_add (t1.1.mdifferentiableAt (by simp)) (t2.1.mdifferentiableAt (by simp))]
      congr 1
      rw [hV₂]
      funext t y
      exact (add_sub_cancel _ _).symm
    rw [pathMean_sq, pathMean_sq, pathMean_sq, ← integral_add (q1.integrable_norm_sq he)
      (q2.integrable_norm_sq he), ← integral_const_mul]
    refine (integral_add q4 q3).symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
    simp only [q5, norm_add_sq_real, Pi.add_apply]
    ring
  have hc : 1 ≤ c := by linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hr {x : ℝ} {n : ℕ} (hx : |x| ≤ c) (hn : n ≤ N₃ + N₄ + 1) : x * K ^ n ≤ R :=
    (mul_le_mul_of_nonneg_right (le_abs_self x) (by positivity)).trans
      (mul_le_mul hx (pow_le_pow_right₀ hK hn) (by positivity) (by linarith))
  have r1 := hr (x := 1) (n := 0) (by simpa using hc) (Nat.zero_le _)
  have r2 := hr (x := C₂) (n := 0) (by linarith [abs_nonneg C₃, abs_nonneg C₄]) (Nat.zero_le _)
  have r3 := hr (x := C₂) (n := 1) (by linarith [abs_nonneg C₃, abs_nonneg C₄]) (by omega)
  have r4 := hr (x := C₃) (n := N₃) (by linarith [abs_nonneg C₂, abs_nonneg C₄]) (by omega)
  have r5 := hr (x := C₄) (n := N₄) (by linarith [abs_nonneg C₂, abs_nonneg C₃]) (by omega)
  have w1 := pathMean_nonneg (e := e) V₁
  have w2 := pathMean_nonneg (e := e) V₂
  have w3 := pathMean_nonneg (e := e) (pathHessian he u s A φ V₁)
  have w4 := pathMean_nonneg (e := e) (pathHessian he u s A φ V₂)
  have w5 (V : ℝ → Y → SpinorPair) : 0 ≤ pathMeanOne e V :=
    add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun k _ => pathMean_nonneg _)
  have w6 : 0 ≤ ρ * pathMean e V₁ := by positivity
  refine add_le_of_nearly_orthogonal w3 w4 (pathMean_nonneg _) w1 w2 (by linarith)
    (by simpa using r1) h9 (h6.trans ?_) (h5.trans ?_) (h7.trans ?_) (w5 V₂) ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r4 (add_nonneg (w5 V₁) w6)) w2
  · rw [pow_zero, mul_one] at r2
    rw [pow_one] at r3
    linarith [mul_le_mul_of_nonneg_right r2 w3, mul_le_mul_of_nonneg_right r3 w6]
  · exact mul_le_mul_of_nonneg_right r5 (add_nonneg w4 w2)
  · simpa using pathMean_le_mul he zero_le_one hV fun t y => (hp t y).2.2.1
  · exact pathMean_le_mul he zero_le_two hV fun t y => (hp t y).2.2.2

end SeibergWitten.VortexSurface
