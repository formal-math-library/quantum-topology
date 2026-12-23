/-
Estimates for fields that change slowly along planes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Decouple
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMeans

/-!
# Estimates on regions with slow directions

If a field changes slowly along planes then slow and fast parts of variations are bounded
separately, and slow variations satisfy an estimate with exponent four. Both together are the
estimates `HasSlowEstimates`.

## Main result

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_hasSlowEstimates`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate with exponent four. -/
private theorem sq_le_of_bounds {B K P Q ρ a l a₁ l₁ x y f f₁ f₂ : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hρ : 1 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a) (hl : 0 ≤ l)
    (h₁ : l₁ ≤ B * P * (l + a)) (hx : x ≤ l₁ + 7 * K * a₁ + B * Q * (l₁ + a₁)) (hy₀ : 0 ≤ y)
    (hy : y ≤ B * (l₁ + K * ρ * a₁) + ρ * a₁) (hf₀ : 0 ≤ f) (hf : f ≤ f₁ + f₂)
    (hf₁ : f₁ ^ 2 ≤ K * x * y) (hf₂₀ : 0 ≤ f₂) (hf₂ : f₂ ≤ B * (B * P * (l + a))) :
    f ^ 2 ≤ 124 * B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (ρ * a * (a + l) + l ^ 2) := by
  have ha₀ : 0 ≤ a := ha₁.trans ha
  set D := l + a with hD
  have hD₀ : 0 ≤ D := add_nonneg hl ha₀
  have hBP : 1 ≤ B * P := one_le_mul_of_one_le_of_one_le hB hP
  have hG : a₁ ≤ B * P * D := by nlinarith
  have hG₀ : 0 ≤ B * P * D := by positivity
  generalize hGG : B * P * D = G at *
  have hBK : 1 ≤ B * K := one_le_mul_of_one_le_of_one_le hB hK
  have h1 : x ≤ 10 * (B * K * Q) * G := by
    have h2 : 1 ≤ B * K * Q := one_le_mul_of_one_le_of_one_le hBK hQ
    have h3 : K ≤ B * K * Q := by nlinarith [mul_le_mul hB hQ zero_le_one (by linarith)]
    have h4 : B * Q ≤ B * K * Q :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK) (by positivity)
    calc x ≤ G + 7 * K * G + B * Q * (G + G) := hx.trans (by gcongr)
      _ = (1 + 7 * K + 2 * (B * Q)) * G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hG₀
  have h2 : y ≤ 2 * (B * K) * (B * P * (D + ρ * a)) := by
    have h3 : ρ * a ≤ B * P * (ρ * a) := le_mul_of_one_le_left (by positivity) hBP
    calc y ≤ B * (G + K * ρ * a) + ρ * a := hy.trans (by gcongr)
      _ = B * G + (B * K + 1) * (ρ * a) := by ring
      _ ≤ 2 * (B * K) * G + 2 * (B * K) * (B * P * (ρ * a)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hG₀) ?_
          exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
      _ = _ := by rw [← hGG]; ring
  have h3 : D ^ 2 ≤ 2 * (ρ * a * (a + l) + l ^ 2) := by
    have : a * (a + l) ≤ ρ * (a * (a + l)) := le_mul_of_one_le_left (by positivity) hρ
    nlinarith
  have h4 : D * (D + ρ * a) ≤ 3 * (ρ * a * (a + l) + l ^ 2) := by nlinarith
  have h5 : f₁ ^ 2 ≤ 60 * B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (ρ * a * (a + l) + l ^ 2) :=
    calc f₁ ^ 2 ≤ K * (10 * (B * K * Q) * G) * (2 * (B * K) * (B * P * (D + ρ * a))) :=
          hf₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 hy₀
            (by positivity))
      _ = 20 * B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (D * (D + ρ * a)) := by rw [← hGG]; ring
      _ ≤ 20 * B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (3 * (ρ * a * (a + l) + l ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have h6 : f₂ ^ 2 ≤ 2 * B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (ρ * a * (a + l) + l ^ 2) :=
    calc f₂ ^ 2 ≤ (B * G) ^ 2 := pow_le_pow_left₀ hf₂₀ hf₂ 2
      _ = B ^ 4 * (1 * P ^ 2 * 1) * D ^ 2 := by rw [← hGG]; ring
      _ ≤ B ^ 4 * (K ^ 3 * P ^ 2 * Q) * (2 * (ρ * a * (a + l) + l ^ 2)) := by
          gcongr
          exact one_le_pow₀ hK
      _ = _ := by ring
  linarith [pow_le_pow_left₀ hf₀ hf 2, add_sq_le (a := f₁) (b := f₂)]

/-- The first factor in the estimate with exponent four. -/
private theorem add_add_le {B K Q C ρ l₁ a₁ x y b c : ℝ} (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hC : C ≤ B)
    (hρ : 1 ≤ ρ) (ha₁ : 0 ≤ a₁) (hl₁ : 0 ≤ l₁) (hb : 0 ≤ b) (hx : x ≤ l₁ + 2 * K * a₁)
    (hy : y ≤ c + 4 * K * a₁) (h : ρ * b + c ≤ C * Q * (l₁ + a₁)) :
    x + y + a₁ ≤ l₁ + 7 * K * a₁ + B * Q * (l₁ + a₁) := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hQ) (add_nonneg hl₁ ha₁)
  have h2 := mul_nonneg (zero_le_one.trans hρ) hb
  have h3 := mul_le_mul_of_nonneg_right hK ha₁
  linarith

/-- The arithmetic of the other estimates. -/
private theorem le_of_bound {B K x a l : ℝ} {N N' : ℕ} (hB : 1 ≤ B) (hK : 1 ≤ K) (hN : N ≤ N')
    (ha : 0 ≤ a) (hl : 0 ≤ l) (h : x ≤ B * (B * K ^ N * (l + a))) :
    x ≤ 124 * B ^ 4 * K ^ N' * (a + l) := by
  have h1 : B ^ 2 ≤ 124 * B ^ 4 := by
    linarith [pow_le_pow_right₀ hB (by norm_num : 2 ≤ 4), sq_nonneg (B ^ 2)]
  calc x ≤ B ^ 2 * K ^ N * (a + l) := h.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_right₀ hK hN) (by positivity)
      (by positivity)) (by positivity)

private theorem le_of_add_add_le {x y z c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z ≤ c) : x ≤ c ∧ y ≤ c ∧ z ≤ c :=
  ⟨by linarith, by linarith, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv1

variable [T2Space Y]

include hv hvl

/-- Slow and fast parts are bounded separately. -/
theorem exists_slowHalf : ∃ (B : ℝ) (N : ℕ), ∀ (K ρ s : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
    1 ≤ K → 1 ≤ ρ → s = 1 ∨ s = -1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → HasMass Ω K ρ φ e → IsTestField Ω V →
      ∃ V₁ : ℝ → Y → SpinorPair, (∀ t y, V₁ t y = slowHalf s (v t y) (m t y) (direction he u y)
        (V t y)) ∧ IsTestField Ω V₁ ∧ pathMean e V₁ ≤ pathMean e V ∧
        pathMean e (pathHessian he u s A φ V₁) + pathMeanOne e (fun t y => V t y - V₁ t y) +
          ρ * pathMean e (fun t y => V t y - V₁ t y) ≤
            B * K ^ N * (pathMean e (pathHessian he u s A φ V) + pathMean e V) := by
  obtain ⟨B, N, h1⟩ := IsSlowAlong.exists_pathMean_slow_le (he := he) hu hu0 hv hvl hv1
  refine ⟨B, N, fun K ρ s Ω m A φ V hK hρ hs hm hA hφ h hM hV => ?_⟩
  have h2 := hV.slowHalf hv hm (contMDiff_direction he u hu hu0) s
  refine ⟨_, fun t y => rfl, h2, ?_, h1 K ρ s Ω m A φ V _ _ hK hρ hs hm hA hφ h hM hV rfl rfl⟩
  refine (pathMean_le_mul he zero_le_one hV fun t y => ?_).trans_eq (one_mul _)
  rw [one_mul]
  by_cases hy : (t, y) ∈ Ω
  · exact norm_slowHalf_le (hv1 t y).le (h.dotProduct_plane t y hy).le
      (dotProduct_direction_self he u (hu0 y)).le s _
  · have h3 : slowHalf s (v t y) (m t y) (direction he u y) (V t y) = 0 := by
      by_contra h3
      exact hy (h2.2.2 (subset_tsupport _ h3))
    rw [h3, norm_zero]
    positivity

/-- **The estimates for fields that change slowly along planes.** -/
theorem IsSlowAlong.exists_hasSlowEstimates : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → HasMass Ω K ρ φ e → IsMassiveWeight he u Ω K ρ A φ w →
      (∀ V : ℝ → Y → SpinorPair, IsTestField Ω V →
        (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) →
        pathFour e V ^ 2 ≤ K * (pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
            (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
          (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V) *
            (pathMeanOne e V + ρ * pathMean e V)) →
      HasSlowEstimates he u v m Ω (C * K ^ N) ρ A φ := by
  obtain ⟨C₂, h2⟩ := VortexSurface.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₅, N₅, h5⟩ := exists_slowHalf (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₆, N₆, h6⟩ := IsMassiveWeight.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₇, h7⟩ := exists_pathFour_le he SpinorPair
  obtain ⟨B, hB1, hB2, hB5, hB6, hB7⟩ : ∃ B, 1 ≤ B ∧ C₂ ≤ B ∧ C₅ ≤ B ∧ C₆ ≤ B ∧ C₇ ≤ B := by
    refine ⟨1 + |C₂| + |C₅| + |C₆| + |C₇|, ?_⟩
    have h8 := abs_nonneg C₂
    have h9 := abs_nonneg C₅
    have h10 := abs_nonneg C₆
    have h11 := abs_nonneg C₇
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self C₂, le_abs_self C₅, le_abs_self C₆, le_abs_self C₇]
  refine ⟨124 * B ^ 4, 3 + 2 * N₅ + N₆, fun K ρ Ω m A φ w hK hρ hm hA hφ hw h hM hW hF => ?_⟩
  have hN : K ^ (3 + 2 * N₅ + N₆) = K ^ 3 * (K ^ N₅) ^ 2 * K ^ N₆ := by ring
  have hP : 1 ≤ K ^ N₅ := one_le_pow₀ hK
  have hQ : 1 ≤ K ^ N₆ := one_le_pow₀ hK
  have h8 (V : ℝ → Y → SpinorPair) (hV : IsTestField Ω V) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∃ V₁ : ℝ → Y → SpinorPair, (∀ t y, V₁ t y = slowHalf s (v t y) (m t y) (direction he u y)
        (V t y)) ∧ IsTestField Ω V₁ ∧ pathMean e V₁ ≤ pathMean e V ∧
        pathMean e (pathHessian he u s A φ V₁) ≤
          B * K ^ N₅ * (pathMean e (pathHessian he u s A φ V) + pathMean e V) ∧
        pathFour e (fun t y => V t y - V₁ t y) ≤
          B * (B * K ^ N₅ * (pathMean e (pathHessian he u s A φ V) + pathMean e V)) ∧
        ρ * pathMean e (fun t y => V t y - V₁ t y) ≤
          B * K ^ N₅ * (pathMean e (pathHessian he u s A φ V) + pathMean e V) := by
    obtain ⟨V₁, h9, h10, h11, h12⟩ := h5 K ρ s Ω m A φ V hK hρ hs hm hA hφ h hM hV
    have h13 := add_nonneg (pathMean_nonneg (e := e) (pathHessian he u s A φ V))
      (pathMean_nonneg (e := e) V)
    have h14 := pathMeanOne_nonneg (e := e) fun t y => V t y - V₁ t y
    obtain ⟨h15, h16, h17⟩ := le_of_add_add_le (pathMean_nonneg _) h14
      (mul_nonneg (zero_le_one.trans hρ) (pathMean_nonneg _)) (h12.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB5 (zero_le_one.trans hP)) h13))
    have h18 : IsTestField Set.univ fun t y => V t y - V₁ t y :=
      ⟨hV.1.sub h10.1, (hV.isCompactPath.sub h10.isCompactPath).2, Set.subset_univ _⟩
    exact ⟨V₁, h9, h10, h11, h15, (h7 _ h18).trans ((mul_le_mul_of_nonneg_right hB7 h14).trans
      (mul_le_mul_of_nonneg_left h16 (zero_le_one.trans hB1))), h17⟩
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · obtain ⟨V₁, hV₁, hT, h9, h10, h11, -⟩ := h8 V hV 1 (.inl rfl)
    have h12 (t : ℝ) (y : Y) : slowPart (v t y) (m t y) (direction he u y) (V₁ t y) = V₁ t y := by
      by_cases hy : (t, y) ∈ Ω
      · have h13 := slowHalf_slowHalf (hv1 t y) (h.dotProduct_plane t y hy)
          (dotProduct_direction_self he u (hu0 y)) 1 (V t y)
        rwa [← hV₁, slowHalf, if_pos one_pos] at h13
      · have h13 : V₁ t y = 0 := by
          by_contra h13
          exact hy (hT.2.2 (subset_tsupport _ h13))
        rw [h13, (isLinearMap_slowPart _ _ _).map_zero]
    have hK₀ := zero_le_one.trans hK
    have h13 := h2 (K * ρ) 1 Ω A φ V₁ (one_le_mul_of_one_le_of_one_le hK hρ) (.inl rfl) hA hφ
      h.norm_le hT
    have h14 := h6 K ρ 1 Ω A φ w V₁ hK hρ (.inl rfl) hA hφ hw h.norm_le hW hT
    have h15 := add_add_le hK (zero_le_one.trans hQ) hB6 hρ (pathMean_nonneg _) (pathMean_nonneg _)
      (pathMean_nonneg _) (pathMean_slowValue_le (he := he) hu hu0 hv1 hK₀ hA hφ h hT h12)
      (sum_pathMean_smul_le (he := he) hK₀ hw hW hT) h14
    have h16 : pathFour e V ≤ pathFour e V₁ + pathFour e fun t y => V t y - V₁ t y := by
      have h16 := hT.isCompactPath.pathFour_add_le he (hV.isCompactPath.sub hT.isCompactPath)
      simpa only [add_sub_cancel] using h16
    have h17 : pathMeanOne e V₁ + ρ * pathMean e V₁ ≤
        B * (pathMean e (pathHessian he u 1 A φ V₁) + K * ρ * pathMean e V₁) +
          ρ * pathMean e V₁ :=
      add_le_add (h13.trans (mul_le_mul_of_nonneg_right hB2 (add_nonneg (pathMean_nonneg _)
        (mul_nonneg (by positivity) (pathMean_nonneg _))))) le_rfl
    rw [hN]
    exact sq_le_of_bounds hB1 hK hP hQ hρ (pathMean_nonneg V₁) h9 (pathMean_nonneg _) h10 h15
      (add_nonneg (pathMeanOne_nonneg _) (mul_nonneg (by linarith) (pathMean_nonneg _))) h17
      (Real.sqrt_nonneg _) h16 (hF V₁ hT h12) (Real.sqrt_nonneg _) h11
  · obtain ⟨V₁, hV₁, -, -, -, h9, -⟩ := h8 V hV 1 (.inl rfl)
    simp only [slowHalf, if_pos one_pos] at hV₁
    simp only [← hV₁]
    exact le_of_bound hB1 hK (by omega) (pathMean_nonneg _) (pathMean_nonneg _) h9
  · obtain ⟨V₁, hV₁, -, -, -, -, h9⟩ := h8 V hV (-1) (.inr rfl)
    simp only [slowHalf, if_neg (by norm_num : ¬(0 : ℝ) < -1)] at hV₁
    simp only [← hV₁]
    exact le_of_bound hB1 hK (by omega) (pathMean_nonneg _) (pathMean_nonneg _)
      (h9.trans (le_mul_of_one_le_left (mul_nonneg (by positivity)
        (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))) hB1))

/-- **The estimates on regions with slow directions.** -/
theorem IsSlowRegion.exists_hasSlowEstimates : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
      IsSlowRegion he u v m Ω K ρ A φ w → HasSlowEstimates he u v m Ω (C * K ^ N) ρ A φ := by
  obtain ⟨C, N, h⟩ := IsSlowAlong.exists_hasSlowEstimates (he := he) hu hu0 hv hvl hv1
  exact ⟨C, N, fun K ρ Ω m A φ w hK hρ h' => h K ρ Ω m A φ w hK hρ h'.contMDiff_plane
    h'.contMDiff_form h'.contMDiff_spinor h'.contMDiff_weight h'.isSlowAlong h'.hasMass
    h'.isMassiveWeight h'.pathFour_sq_le⟩

end SeibergWitten.VortexSurface
