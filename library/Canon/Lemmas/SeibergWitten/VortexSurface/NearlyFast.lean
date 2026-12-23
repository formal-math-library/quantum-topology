/-
Variations whose value under the linearised Seiberg-Witten equations is nearly fast.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FastValue
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowEstimates

/-!
# Variations with a nearly fast value

The quadratic part of the Seiberg-Witten equations is not small on variations that are smaller than
the spinor by a constant factor only, but its slow value contains a fast factor. We estimate
variations `M` near vortices whose value under the linearised equations is bounded up to a term `q`
that is large, but changes slowly along the planes and has a bounded slow value.

## Main results

* `SeibergWitten.VortexSurface.IsSlowAlong.exists_pathMean_fastPart_le`: the fast part of `M`.
* `SeibergWitten.VortexSurface.IsSlowRegion.exists_nearlyFast_le`: all estimates.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The arithmetic of the estimate of the fast part. -/
private theorem fast_bounds {P ρ R x y l₁ o₁ o₂ a b : ℝ} (hP : 1 ≤ P) (hρ : 1 ≤ ρ) (hR : 0 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy2 : y ≤ 2 * R) (ho₂ : 0 ≤ o₂) (h5 : l₁ ≤ P * (3 * (ρ * R)))
    (h2 : o₁ ≤ P * (l₁ + P * (ρ * R))) (h4 : o₂ + ρ * y ≤ P * (x + y))
    (ha : a ≤ P * ((o₁ + ρ * R) * y)) (hb : b ≤ P * (y * (5 * (ρ * R))))
    (hsq : x ^ 2 ≤ 2 * (x * R) + a + b) :
    x ≤ 50 * P ^ 5 * R ∧ o₂ + ρ * y ≤ 50 * P ^ 5 * R ∧ o₁ ≤ 50 * P ^ 5 * (ρ * R) := by
  have hρR : 0 ≤ ρ * R := by positivity
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hP25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hP45 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hP24 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
  have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP
  have h6 : o₁ ≤ 4 * P ^ 2 * (ρ * R) := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ P)
    linarith
  have h7 : o₁ + ρ * R ≤ 5 * P ^ 2 * (ρ * R) := by
    linarith [le_mul_of_one_le_left hρR hP2]
  have h8 : ρ * y ≤ P * (x + 2 * R) := by
    have := mul_le_mul_of_nonneg_left hy2 (by linarith : 0 ≤ P)
    linarith
  have h9 : 0 ≤ x + 2 * R := by positivity
  have h10 : a ≤ 5 * P ^ 4 * (R * (x + 2 * R)) := by
    have i1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hy) (by linarith : 0 ≤ P)
    have i2 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 5 * P ^ 3 * R)
    linarith
  have h11 : b ≤ 5 * P ^ 4 * (R * (x + 2 * R)) := by
    have i2 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 5 * P * R)
    have i3 := mul_le_mul_of_nonneg_right hP24 (by positivity : 0 ≤ 5 * (R * (x + 2 * R)))
    linarith
  have h12 : x ≤ (1 + 20 * P ^ 4 + 12 * P ^ 4) * R := by
    refine le_mul_of_sq_le hx hR (by positivity) (by positivity) ?_
    have i3 := mul_le_mul_of_nonneg_right hP4 (by positivity : 0 ≤ 2 * (R * x))
    linarith
  have h13 : x ≤ 33 * P ^ 4 * R := by
    linarith [mul_le_mul_of_nonneg_right hP4 hR]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hP45 hR
    have i1 : 0 ≤ P ^ 5 * R := by positivity
    linarith
  · have i1 := mul_le_mul_of_nonneg_left h13 (by linarith : 0 ≤ P)
    have i2 := mul_le_mul_of_nonneg_left hy2 (by linarith : 0 ≤ P)
    have i3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by norm_num) : P ^ 1 ≤ P ^ 5) hR
    have i4 : 0 ≤ P ^ 5 * R := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right hP25 hρR
    have i1 : 0 ≤ P ^ 5 * (ρ * R) := by positivity
    linarith

/-- The arithmetic of the estimates of slow parts. -/
private theorem slow_bounds {X K ρ R n₁ o₁ o₂ W a b d d₁ d₂ f f₁ f₂ : ℝ} (hK : 1 ≤ K) (hX : K ≤ X)
    (hρ : 1 ≤ ρ) (hR : 0 ≤ R) (hn₁ : 0 ≤ n₁) (hn₁R : n₁ ≤ R) (ho₁ : 0 ≤ o₁)
    (ho₁R : o₁ ≤ X * (ρ * R))
    (ho₂ : 0 ≤ o₂) (ho₂R : o₂ ≤ X * R) (hW : W ≤ 3 * X ^ 2 * R) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a)
    (ha : a ≤ (2 * R + X * R) + 2 * K * n₁) (hb : b ≤ W + 4 * K * R + K * o₂)
    (hd₁ : d₁ ≤ K * (a + b + n₁)) (hd₂ : d₂ ≤ o₂) (hd : d ≤ d₁ + d₂)
    (hf₁ : f₁ ^ 2 ≤ K * (a + b + n₁) * (o₁ + ρ * n₁)) (hf₂ : f₂ ≤ X * o₂) (hf : f ≤ f₁ + f₂) :
    d ≤ 15 * X ^ 3 * R ∧ f₂ ≤ 15 * X ^ 3 * R ∧ f ≤ 15 * X ^ 3 * (√ρ * R) := by
  have hX1 : 1 ≤ X := hK.trans hX
  have hX2 : X ≤ X ^ 2 := le_self_pow₀ hX1 two_ne_zero
  have hX12 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hX23 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h1 : a + b + n₁ ≤ 14 * X ^ 2 * R := by
    have i1 : 2 * K * n₁ ≤ 2 * X * R := by gcongr
    have i2 : K * o₂ ≤ X * (X * R) := mul_le_mul hX ho₂R ho₂ (by linarith)
    have i3 : K * R ≤ X * R := by gcongr
    have i4 : X * R ≤ X ^ 2 * R := by gcongr
    have i5 : 1 * R ≤ X ^ 2 * R := by gcongr
    nlinarith
  have h2 : K * (a + b + n₁) ≤ 14 * X ^ 3 * R :=
    (mul_le_mul hX h1 (by positivity) (by linarith)).trans_eq (by ring)
  have h3 : X * R ≤ X ^ 3 * R := by
    gcongr
    exact hX2.trans hX23
  have h4 : f₂ ≤ X ^ 2 * R := hf₂.trans ((mul_le_mul_of_nonneg_left ho₂R (by linarith)).trans_eq
    (by ring))
  have h5 : X ^ 2 * R ≤ X ^ 3 * R := by gcongr
  have h6 : 0 ≤ X ^ 3 * R := by positivity
  have h7 : √ρ ^ 2 = ρ := Real.sq_sqrt (by linarith)
  have h8 : 1 ≤ √ρ := Real.one_le_sqrt.2 hρ
  have h9 : f₁ ≤ 6 * X ^ 2 * (√ρ * R) := by
    refine le_of_sq_le_sq (hf₁.trans ?_) (by positivity)
    have i1 : o₁ + ρ * n₁ ≤ 2 * X * (ρ * R) := by
      have i2 : ρ * n₁ ≤ ρ * R := by gcongr
      have i3 : 1 * (ρ * R) ≤ X * (ρ * R) := by gcongr
      linarith
    calc K * (a + b + n₁) * (o₁ + ρ * n₁) ≤ 14 * X ^ 3 * R * (2 * X * (ρ * R)) :=
          mul_le_mul h2 i1 (by positivity) (by positivity)
      _ = 28 * X ^ 4 * (ρ * R ^ 2) := by ring
      _ ≤ 36 * X ^ 4 * (ρ * R ^ 2) := by
          gcongr
          norm_num
      _ = (6 * X ^ 2 * (√ρ * R)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, h7]
          ring
  refine ⟨by linarith, by linarith, ?_⟩
  have i1 : X ^ 2 * R ≤ X ^ 2 * (√ρ * R) := by
    gcongr
    exact le_mul_of_one_le_left hR h8
  have i2 : X ^ 2 * (√ρ * R) ≤ X ^ 3 * (√ρ * R) := by gcongr
  have i3 : 0 ≤ X ^ 3 * (√ρ * R) := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

omit [T2Space Y] in
include he in
/-- The derivatives of a test field in directions of bounded length. -/
theorem pathMean_pathDeriv_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set (ℝ × Y)} {f : ℝ → Y → W} (hf : IsTestField Ω f) {a : ℝ → Y → ℍ[ℝ]}
    (ha : ∀ t y, (t, y) ∈ Ω → ‖a t y‖ ≤ 1) :
    pathMean e (fun t y => pathDeriv e f t y (a t y)) ≤
      ∑ i, pathMean e fun t y => pathDeriv e f t y (unit i) := by
  have h1 (i : Fin 4) : IsCompactPath fun t y => ‖pathDeriv e f t y (unit i)‖ :=
    (hf.pathDeriv he (unit i)).isCompactPath.of_eq_zero (hf.pathDeriv he (unit i)).1.continuous.norm
      fun t y h => by rw [h, norm_zero]
  have h2 := IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h1 i
  have h3 := (IsCompactPath.sum Finset.univ fun i _ => h1 i).pathMean_le_mul he zero_le_one
    (f := fun t y => pathDeriv e f t y (a t y)) fun t y => ?_
  · rw [one_mul] at h3
    refine h3.trans (h2.trans_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp only [pathMean, norm_norm]
  · rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    by_cases hp : (t, y) ∈ Ω
    · rw [pathDeriv_eq_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
      rw [norm_unit, one_mul]
      exact ha t y hp
    · have h4 (h : ℍ[ℝ]) : pathDeriv e f t y h = 0 := (hf.pathDeriv he h).apply_eq_zero hp
      rw [h4, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _

include hu hu0 hv hvl hv1

omit [T2Space Y] hvl in
/-- The slow part of a test field. -/
theorem IsSlowAlong.isTestField_slowPart {K ρ : ℝ} {Ω : Set (ℝ × Y)}
    {m : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {M M₁ : ℝ → Y → SpinorPair}
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hsl : IsSlowAlong he u v m Ω K ρ A φ) (hMt : IsTestField Ω M)
    (hM₁ : M₁ = fun t y => slowPart (v t y) (m t y) (direction he u y) (M t y)) :
    IsTestField Ω M₁ ∧
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (M₁ t y) = M₁ t y) ∧
        pathMean e M₁ ≤ pathMean e M := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hM₁t : IsTestField Ω M₁ := by
    have h := hMt.slowHalf hv hm (contMDiff_direction he u hu hu0) 1
    simp only [slowHalf, if_pos one_pos] at h
    rwa [hM₁]
  refine ⟨hM₁t, fun t y => ?_, (pathMean_le_mul he zero_le_one hMt fun t y => ?_).trans_eq
    (one_mul _)⟩
  · by_cases hp : (t, y) ∈ Ω
    · have h := slowHalf_slowHalf (hv1 t y) (hsl.dotProduct_plane t y hp) (hn1 y) 1 (M t y)
      simp only [slowHalf, if_pos one_pos] at h
      rw [hM₁, h]
    · rw [hM₁t.apply_eq_zero hp, (isLinearMap_slowPart _ _ _).map_zero]
  · rw [one_mul]
    by_cases hp : (t, y) ∈ Ω
    · have h := norm_slowHalf_le (hv1 t y).le (hsl.dotProduct_plane t y hp).le (hn1 y).le 1 (M t y)
      rw [hM₁]
      simpa only [slowHalf, if_pos one_pos] using h
    · rw [hM₁t.apply_eq_zero hp, norm_zero]
      positivity

/-- The fast part of a variation whose value is nearly fast. -/
theorem IsSlowAlong.exists_pathMean_fastPart_le : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ R : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (M M₁ q : ℝ → Y → SpinorPair),
      1 ≤ K → 1 ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowAlong he u v m Ω K ρ A φ → HasMass Ω K ρ φ e → IsTestField Ω M → IsTestField Ω q →
      M₁ = (fun t y => slowPart (v t y) (m t y) (direction he u y) (M t y)) →
      pathMean e M ≤ R → pathMean e (pathHessian he u 1 A φ M - q) ≤ R →
      pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (q t y)) ≤ R →
      pathMean e q ≤ ρ * R → (∀ k, pathMean e (planeDeriv e v m q k) ≤ ρ * R) →
      pathMean e (pathHessian he u 1 A φ (M - M₁)) ≤ C * K ^ N * R ∧
        pathMeanOne e (M - M₁) + ρ * pathMean e (M - M₁) ≤ C * K ^ N * R ∧
        pathMeanOne e M₁ ≤ C * K ^ N * (ρ * R) := by
  obtain ⟨C₂, h2⟩ := VortexSurface.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₃, N₃, h3⟩ := IsSlowAlong.exists_abs_integral_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₄, N₄, h4⟩ := IsSlowAlong.exists_pathMeanOne_fast_le (he := he) (v := v) hu hu0 hv1
  obtain ⟨C₅, N₅, h5⟩ := IsSlowAlong.exists_pathMean_slow_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₆, hC₆, h6⟩ := IsSlowAlong.exists_abs_integral_fast_le (he := he) hu hu0 hv hvl hv1
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  set B := 1 + |C₂| + |C₃| + |C₄| + |C₅| + C₆ with hB
  set N := N₃ + N₄ + N₅ + 1 with hN
  refine ⟨50 * B ^ 5, 5 * N, fun K ρ R Ω m A φ M M₁ q hK hρ hm hA hφ hsl hM hMt hqt hM₁ hMR hLR hSR
    hqR hXR => ?_⟩
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ :
      1 ≤ B ∧ C₂ ≤ B ∧ C₃ ≤ B ∧ C₄ ≤ B ∧ C₅ ≤ B ∧ C₆ ≤ B := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄, abs_nonneg C₅, le_abs_self C₂,
        le_abs_self C₃, le_abs_self C₄, le_abs_self C₅]
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hMR
  have hP {C : ℝ} {n : ℕ} (hC : C ≤ B) (hn : n ≤ N) : C * K ^ n ≤ B * K ^ N :=
    mul_le_mul hC (pow_le_pow_right₀ hK hn) (by positivity) (by positivity)
  have hPz {C x z : ℝ} {n : ℕ} (hC : C ≤ B) (hn : n ≤ N) (hz : 0 ≤ z) (hx : x ≤ C * K ^ n * z) :
      x ≤ B * K ^ N * z := hx.trans (mul_le_mul_of_nonneg_right (hP hC hn) hz)
  -- the slow and the fast part
  obtain ⟨hM₁t, hM₁s, hM₁R⟩ := hsl.isTestField_slowPart hu hu0 hv hv1 hm hMt hM₁
  replace hM₁R := hM₁R.trans hMR
  have hM₂t : IsTestField Ω (M - M₁) := hMt.sub hM₁t
  have hM₂0 (t : ℝ) (y : Y) :
      slowPart (v t y) (m t y) (direction he u y) ((M - M₁) t y) = 0 := by
    rw [Pi.sub_apply, Pi.sub_apply, (isLinearMap_slowPart _ _ _).map_sub, hM₁s, hM₁, sub_self]
  have hM₂R : pathMean e (M - M₁) ≤ 2 * R := by
    have h := hMt.pathMean_le_add he hM₁t zero_le_one zero_le_one (F := M - M₁) fun t y => by
      rw [one_mul, one_mul]
      exact norm_sub_le _ _
    linarith
  have hLt := hMt.pathHessian (he := he) hu hu0 hA hφ 1
  have hL₁t := hM₁t.pathHessian (he := he) hu hu0 hA hφ 1
  have hL₂t := hM₂t.pathHessian (he := he) hu hu0 hA hφ 1
  have hL₀R : pathMean e (pathHessian he u 1 A φ M) ≤ R + ρ * R := by
    have h := (hLt.sub hqt).pathMean_le_add he hqt zero_le_one zero_le_one
      (F := pathHessian he u 1 A φ M) fun t y => by
        rw [one_mul, one_mul]
        exact (congrArg norm (sub_add_cancel _ (q t y)).symm).trans_le (norm_add_le _ _)
    rw [one_mul, one_mul] at h
    exact h.trans (add_le_add hLR hqR)
  have hPK : K ≤ B * K ^ N := by
    have h := hP (C := 1) (n := 1) hB1 (by omega)
    rwa [one_mul, pow_one] at h
  have hP1 : 1 ≤ B * K ^ N := hK.trans hPK
  have hρR : R ≤ ρ * R := le_mul_of_one_le_left hR hρ
  have i5 := h5 K ρ 1 Ω m A φ M M₁ (M - M₁) hK hρ (Or.inl rfl) hm hA hφ hsl hM hMt
    (by rw [hM₁]; simp only [slowHalf, if_pos one_pos]) rfl
  have i2 := h2 (K * ρ) 1 Ω A φ M₁ (one_le_mul_of_one_le_of_one_le hK hρ) (Or.inl rfl) hA hφ
    hsl.norm_le hM₁t
  have i4 := h4 K ρ 1 Ω m A φ (M - M₁) hK hρ (Or.inl rfl) hA hφ hsl hM hM₂t
    fun t y => (if_pos one_pos).trans (hM₂0 t y)
  have i3 := h3 K ρ 1 Ω m A φ M₁ (M - M₁) hK hρ (Or.inl rfl) hm hA hφ hsl hM₁t hM₂t
    (fun t y => (if_pos one_pos).trans (hM₁s t y)) fun t y => (if_pos one_pos).trans (hM₂0 t y)
  have i6 := h6 K ρ Ω m A φ (M - M₁) q hK hm hA hφ hsl hM₂t hqt hM₂0
  have hx0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ (M - M₁))
  have hy0 := pathMean_nonneg (e := e) (M - M₁)
  have hl0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ M₁)
  have ho₁0 := pathMeanOne_nonneg (e := e) M₁
  have ho₂0 := pathMeanOne_nonneg (e := e) (M - M₁)
  have hXR' : ∑ k, pathMean e (planeDeriv e v m q k) ≤ 4 * (ρ * R) :=
    (Finset.sum_le_sum fun k _ => hXR k).trans_eq (by simp)
  have hsq : pathMean e (pathHessian he u 1 A φ (M - M₁)) ^ 2 ≤
      2 * (pathMean e (pathHessian he u 1 A φ (M - M₁)) * R) +
        |∫ p : ℝ × Y, ⟪pathHessian he u 1 A φ M₁ p.1 p.2, pathHessian he u 1 A φ (M - M₁) p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| +
        |∫ p : ℝ × Y, ⟪pathHessian he u 1 A φ (M - M₁) p.1 p.2 - slowValue (v p.1 p.2) (m p.1 p.2)
          (direction he u p.2) (pathHessian he u 1 A φ (M - M₁) p.1 p.2), q p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| := by
    have j1 (t : ℝ) (y : Y) : pathHessian he u 1 A φ (M - M₁) t y =
        pathHessian he u 1 A φ M t y - pathHessian he u 1 A φ M₁ t y :=
      pathHessian_sub (hMt.1.mdifferentiableAt (by simp)) (hM₁t.1.mdifferentiableAt (by simp))
    have hqS := hqt.slowHalf hv hm hn (-1)
    have hLS := hL₂t.slowHalf hv hm hn (-1)
    simp only [slowHalf, if_neg (by norm_num : ¬(0 : ℝ) < -1)] at hqS hLS
    generalize hL₂ : pathHessian he u 1 A φ (M - M₁) = L₂ at *
    generalize pathHessian he u 1 A φ M₁ = L₁ at *
    generalize pathHessian he u 1 A φ M = L₀ at *
    have k0 (t : ℝ) (y : Y) : ‖L₂ t y‖ ^ 2 = ⟪L₂ t y, (L₀ - q) t y⟫ +
        ⟪L₂ t y, slowValue (v t y) (m t y) (direction he u y) (q t y)⟫ +
          ⟪L₂ t y - slowValue (v t y) (m t y) (direction he u y) (L₂ t y), q t y⟫ -
            ⟪L₁ t y, L₂ t y⟫ := by
      have k1 : ⟪L₂ t y, L₂ t y⟫ = ⟪L₂ t y, L₀ t y⟫ - ⟪L₂ t y, L₁ t y⟫ := by
        rw [← inner_sub_right, ← j1]
      rw [← real_inner_self_eq_norm_sq, k1, Pi.sub_apply, Pi.sub_apply, inner_sub_right,
        inner_sub_left, inner_slowValue, real_inner_comm (L₂ t y) (L₁ t y)]
      ring
    have hLq : IsTestField Ω (L₀ - q) := hLt.sub hqt
    have k1 := hL₂t.isCompactPath.integrable_inner he hLq.isCompactPath
    have k2 := hL₂t.isCompactPath.integrable_inner he hqS.isCompactPath
    have k3 := (hL₂t.sub hLS).isCompactPath.integrable_inner he hqt.isCompactPath
    have k4 := hL₁t.isCompactPath.integrable_inner he hL₂t.isCompactPath
    have k5 := (hL₂t.isCompactPath.abs_integral_inner_le he hLq.isCompactPath).trans
      (mul_le_mul_of_nonneg_left hLR hx0)
    have k6 := (hL₂t.isCompactPath.abs_integral_inner_le he hqS.isCompactPath).trans
      (mul_le_mul_of_nonneg_left hSR hx0)
    rw [pathMean_sq]
    simp only [k0]
    rw [integral_sub ((k1.fun_add k2).fun_add k3) k4, integral_add (k1.fun_add k2) k3,
      integral_add k1 k2]
    have k7 := le_abs_self (∫ p : ℝ × Y, ⟪L₂ p.1 p.2 - slowValue (v p.1 p.2) (m p.1 p.2)
      (direction he u p.2) (L₂ p.1 p.2), q p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    have k8 := neg_abs_le (∫ p : ℝ × Y, ⟪L₁ p.1 p.2, L₂ p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    linarith [(abs_le.1 k5).2, (abs_le.1 k6).2]
  have hfin := fast_bounds hP1 hρ hR hx0 hy0 hM₂R ho₂0
    (l₁ := pathMean e (pathHessian he u 1 A φ M₁)) (o₁ := pathMeanOne e M₁) ?_ ?_ ?_ ?_ ?_ hsq
  · rw [mul_pow, ← pow_mul, mul_comm N, ← mul_assoc] at hfin
    exact hfin
  · refine (hPz hB5 (by omega : N₅ ≤ N) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
      (le_trans ?_ i5)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [add_assoc]
      exact le_add_of_nonneg_right (add_nonneg ho₂0 (mul_nonneg (by positivity) hy0))
    · linarith
  · have h := hP hB2 (by omega : 0 ≤ N)
    rw [pow_zero, mul_one] at h
    refine (i2.trans (mul_le_mul_of_nonneg_right h (add_nonneg hl0 (mul_nonneg (by positivity)
      (pathMean_nonneg _))))).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
        (by positivity))
    rw [mul_assoc]
    exact mul_le_mul hPK (mul_le_mul_of_nonneg_left hM₁R (by positivity))
      (mul_nonneg (by positivity) (pathMean_nonneg _)) (by positivity)
  · exact hPz hB4 (by omega : N₄ ≤ N) (add_nonneg hx0 hy0) i4
  · rw [mul_assoc] at i3
    exact (hPz hB3 (by omega : N₃ ≤ N) (mul_nonneg (add_nonneg ho₁0 (mul_nonneg (by positivity)
      (pathMean_nonneg _))) hy0) i3).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM₁R (by positivity))) hy0) (by positivity))
  · refine (hPz hB6 (by omega : 1 ≤ N) (mul_nonneg hy0 (add_nonneg (pathMean_nonneg _)
      (Finset.sum_nonneg fun _ _ => pathMean_nonneg _))) (i6.trans_eq (by rw [pow_one]))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hy0) (by positivity))
    linarith

/-- **Variations whose value is nearly fast.** -/
theorem IsSlowRegion.exists_nearlyFast_le : ∃ (C : ℝ) (N : ℕ), ∀ (K ρ R : ℝ) (Ω : Set (ℝ × Y))
    (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ) (M M₁ q : ℝ → Y → SpinorPair),
      1 ≤ K → 1 ≤ ρ → IsSlowRegion he u v m Ω K ρ A φ w → IsTestField Ω M → IsTestField Ω q →
      M₁ = (fun t y => slowPart (v t y) (m t y) (direction he u y) (M t y)) →
      pathMean e M ≤ R → pathMean e (pathHessian he u 1 A φ M - q) ≤ R →
      pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y) (q t y)) ≤ R →
      pathMean e q ≤ ρ * R → (∀ k, pathMean e (planeDeriv e v m q k) ≤ ρ * R) →
      pathMean e (fun t y => w t y • q t y) ≤ R →
      ρ * pathMean e (M - M₁) ≤ C * K ^ N * R ∧
        ρ * pathMean e (fun t y => w t y • M t y) + pathMeanOne e (fun t y => w t y • M t y) ≤
          C * K ^ N * R ∧
        (∀ k, pathMean e (planeDeriv e v m M k) ≤ C * K ^ N * R) ∧
        pathFour e (M - M₁) ≤ C * K ^ N * R ∧ pathFour e M ≤ C * K ^ N * (√ρ * R) := by
  obtain ⟨C₁, N₁, h1⟩ := IsSlowAlong.exists_pathMean_fastPart_le (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₂, N₂, h2⟩ := IsMassiveWeight.exists_pathMeanOne_smul_le (he := he) hu hu0
  obtain ⟨C₃, h3⟩ := exists_pathFour_le he SpinorPair
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  set B := 1 + |C₁| + |C₂| + |C₃| with hB
  set N := N₁ + N₂ + 1 with hN
  refine ⟨15 * B ^ 3, 3 * N, fun K ρ R Ω m A φ w M M₁ q hK hρ hr hMt hqt hM₁ hMR hLR hSR hqR hXR
    hwR => ?_⟩
  obtain ⟨hB1, hB2, hB3, hB4⟩ : 1 ≤ B ∧ C₁ ≤ B ∧ C₂ ≤ B ∧ C₃ ≤ B := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, le_abs_self C₁, le_abs_self C₂,
        le_abs_self C₃]
  have hR : 0 ≤ R := (pathMean_nonneg _).trans hMR
  have hK0 : 0 ≤ K := by linarith
  have hP {C : ℝ} {n : ℕ} (hC : C ≤ B) (hn : n ≤ N) : C * K ^ n ≤ B * K ^ N :=
    mul_le_mul hC (pow_le_pow_right₀ hK hn) (by positivity) (by positivity)
  have hPz {C x z : ℝ} {n : ℕ} (hC : C ≤ B) (hn : n ≤ N) (hz : 0 ≤ z) (hx : x ≤ C * K ^ n * z) :
      x ≤ B * K ^ N * z := hx.trans (mul_le_mul_of_nonneg_right (hP hC hn) hz)
  have hPK : K ≤ B * K ^ N := by
    have h := hP (C := 1) (n := 1) hB1 (by omega)
    rwa [one_mul, pow_one] at h
  have hm := hr.contMDiff_plane
  have hw := hr.contMDiff_weight
  have hsl := hr.isSlowAlong
  obtain ⟨i1, i2, i3⟩ := h1 K ρ R Ω m A φ M M₁ q hK hρ hm hr.contMDiff_form hr.contMDiff_spinor hsl
    hr.hasMass hMt hqt hM₁ hMR hLR hSR hqR hXR
  obtain ⟨hM₁t, hM₁s, hM₁R⟩ := hsl.isTestField_slowPart hu hu0 hv hv1 hm hMt hM₁
  replace hM₁R := hM₁R.trans hMR
  have hM₂t : IsTestField Ω (M - M₁) := hMt.sub hM₁t
  have hA := hr.contMDiff_form
  have hφ := hr.contMDiff_spinor
  have hLt := hMt.pathHessian (he := he) hu hu0 hA hφ 1
  have hL₂t := hM₂t.pathHessian (he := he) hu hu0 hA hφ 1
  have hsm {f : ℝ → Y → SpinorPair} (hf : IsTestField Ω f) :
      IsTestField Ω fun t y => w t y • f t y :=
    hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  -- the weight
  have hwL : pathMean e (fun t y => w t y • pathHessian he u 1 A φ M t y) ≤ K * R + R := by
    have h := (hLt.sub hqt).pathMean_le_add he (hsm hqt) hK0 zero_le_one
      (F := fun t y => w t y • pathHessian he u 1 A φ M t y) fun t y => by
        by_cases hp : (t, y) ∈ Ω
        · have h := norm_add_le (w t y • (pathHessian he u 1 A φ M t y - q t y)) (w t y • q t y)
          rw [← smul_add, sub_add_cancel, norm_smul (w t y) (_ - _)] at h
          rw [one_mul]
          exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs _).trans_le (hr.isMassiveWeight.abs_le t y 0 hp).1)
              (norm_nonneg _)) le_rfl)
        · rw [hLt.apply_eq_zero hp, smul_zero, norm_zero]
          positivity
    rw [one_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hLR hK0) hwR)
  have i4 := h2 K ρ 1 Ω A φ w M hK hρ (Or.inl rfl) hA hφ hw hsl.norm_le hr.isMassiveWeight hMt
  have i5 : ρ * pathMean e (fun t y => w t y • M t y) + pathMeanOne e (fun t y => w t y • M t y) ≤
      3 * (B * K ^ N) ^ 2 * R := by
    refine (hPz hB3 (by omega : N₂ ≤ N) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
      i4).trans ((mul_le_mul_of_nonneg_left (add_le_add hwL hMR) (by positivity)).trans ?_)
    have j1 : 1 * R ≤ B * K ^ N * R := mul_le_mul_of_nonneg_right (hK.trans hPK) hR
    have j2 : K * R ≤ B * K ^ N * R := mul_le_mul_of_nonneg_right hPK hR
    have j3 := mul_le_mul_of_nonneg_left (by linarith : K * R + R + R ≤ 3 * (B * K ^ N * R))
      (by positivity : 0 ≤ B * K ^ N)
    exact j3.trans_eq (by ring)
  -- the slow value
  have hPS (f : ℝ → Y → SpinorPair) (hf : IsTestField Ω f) :
      IsTestField Ω fun t y => slowValue (v t y) (m t y) (direction he u y) (f t y) := by
    have h := hf.slowHalf hv hm hn (-1)
    simpa only [slowHalf, if_neg (by norm_num : ¬(0 : ℝ) < -1)] using h
  have hPn (f : ℝ → Y → SpinorPair) (hf : IsTestField Ω f) (t : ℝ) (y : Y) :
      ‖slowValue (v t y) (m t y) (direction he u y) (f t y)‖ ≤ ‖f t y‖ := by
    by_cases hp : (t, y) ∈ Ω
    · exact norm_slowValue_le (hv1 t y) (hsl.dotProduct_plane t y hp) (hn1 y) _
    · rw [(hPS f hf).apply_eq_zero hp, norm_zero]
      positivity
  have i6 : pathMean e (fun t y => slowValue (v t y) (m t y) (direction he u y)
      (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) M₁ t y)) ≤
        (2 * R + B * K ^ N * R) + 2 * K * pathMean e M₁ := by
    have hL₁t := hM₁t.pathHessian (he := he) hu hu0 hA hφ 1
    have hL₀t := hM₁t.pathHessian (he := he) hu hu0 contMDiff_const contMDiff_const 1
      (A := fun _ _ => 0) (φ := fun _ _ => 0)
    have j1 := (hPS _ hL₁t).pathMean_le_add he hM₁t zero_le_one (by linarith : 0 ≤ 2 * K)
      (F := fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) M₁ t y)) fun t y => by
        by_cases hp : (t, y) ∈ Ω
        · rw [one_mul]
          exact norm_slowValue_le_add hu0 hv1 hK0 hsl hM₁s hp
        · rw [(hPS _ hL₀t).apply_eq_zero hp, norm_zero]
          positivity
    have j2 := (hPS _ hLt).pathMean_le_add he hL₂t zero_le_one zero_le_one
      (F := fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 A φ M₁ t y)) fun t y => by
        have k1 : pathHessian he u 1 A φ M₁ t y =
            pathHessian he u 1 A φ M t y - pathHessian he u 1 A φ (M - M₁) t y := by
          rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
          exact pathHessian_sub (hMt.1.mdifferentiableAt (by simp))
            (hM₁t.1.mdifferentiableAt (by simp))
        rw [k1, (isLinearMap_slowValue _ _ _).map_sub, one_mul, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hPn _ hL₂t t y))
    have j3 := (hLt.sub hqt).pathMean_le_add he (hPS _ hqt) zero_le_one zero_le_one
      (F := fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 A φ M t y)) fun t y => by
        have k1 : pathHessian he u 1 A φ M t y = (pathHessian he u 1 A φ M t y - q t y) + q t y :=
          (sub_add_cancel _ _).symm
        rw [k1, (isLinearMap_slowValue _ _ _).map_add, one_mul, one_mul, ← k1]
        exact (norm_add_le _ _).trans (add_le_add (hPn _ (hLt.sub hqt) t y) le_rfl)
    have j4 := hPz hB2 (by omega : N₁ ≤ N) hR i1
    have j5 : pathMean e (fun t y => pathHessian he u 1 A φ M t y - q t y) ≤ R := hLR
    rw [one_mul] at j1 j2 j3
    rw [one_mul] at j2 j3
    linarith
  have i7 : ∑ i, pathMean e (fun t y => w t y • pathDeriv e M₁ t y (unit i)) ≤
      pathMeanOne e (fun t y => w t y • M t y) + 4 * K * R + K * pathMeanOne e (M - M₁) := by
    have j1 (i : Fin 4) : pathMean e (fun t y => w t y • pathDeriv e M₁ t y (unit i)) ≤
        pathMean e (fun t y => w t y • pathDeriv e M t y (unit i)) +
          K * pathMean e (fun t y => pathDeriv e (M - M₁) t y (unit i)) := by
      have h := (hsm (hMt.pathDeriv he (unit i))).pathMean_le_add he (hM₂t.pathDeriv he (unit i))
        zero_le_one hK0 (F := fun t y => w t y • pathDeriv e M₁ t y (unit i)) fun t y => by
          by_cases hp : (t, y) ∈ Ω
          · have k1 : pathDeriv e M₁ t y (unit i) =
                pathDeriv e M t y (unit i) - pathDeriv e (M - M₁) t y (unit i) := by
              have k2 := pathDeriv_add (e := e) (hM₁t.1.mdifferentiableAt (x := (t, y)) (by simp))
                (hM₂t.1.mdifferentiableAt (by simp)) (unit i)
              simp only [Pi.sub_apply, add_sub_cancel] at k2
              exact eq_sub_of_add_eq k2.symm
            rw [k1, smul_sub, one_mul]
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le
              (hr.isMassiveWeight.abs_le t y 0 hp).1) (norm_nonneg _)
          · rw [(hM₁t.pathDeriv he (unit i)).apply_eq_zero hp, smul_zero, norm_zero]
            positivity
      rwa [one_mul] at h
    have j2 := sum_pathMean_smul_le (he := he) hK0 hw hr.isMassiveWeight hMt
    have j3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => j1 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at j3
    have j4 : ∑ i, pathMean e (fun t y => pathDeriv e (M - M₁) t y (unit i)) ≤
        pathMeanOne e (M - M₁) := le_add_of_nonneg_left (pathMean_nonneg _)
    have j5 := mul_le_mul_of_nonneg_left j4 hK0
    have j6 := mul_le_mul_of_nonneg_left hMR (by positivity : 0 ≤ 4 * K)
    linarith
  have i8 := hr.pathFour_sq_le M₁ hM₁t hM₁s
  have i9 := h3 (M - M₁) ⟨hM₂t.1, hM₂t.2.1, Set.subset_univ _⟩
  have i10 : pathFour e M ≤ pathFour e M₁ + pathFour e (M - M₁) := by
    have h := hM₁t.isCompactPath.pathFour_add_le he hM₂t.isCompactPath
    simpa only [Pi.sub_apply, add_sub_cancel] using h
  have i11 := hPz hB2 (by omega : N₁ ≤ N) hR i2
  have i12 := hPz hB2 (by omega : N₁ ≤ N) (by positivity) i3
  have ho₂ := pathMeanOne_nonneg (e := e) (M - M₁)
  have hX1 := hK.trans hPK
  have hC : 15 * B ^ 3 * K ^ (3 * N) = 15 * (B * K ^ N) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm N, mul_assoc]
  have hX0 := mul_nonneg (by linarith : 0 ≤ ρ) (pathMean_nonneg (e := e) (M - M₁))
  have hfin (k : Fin 4) := slow_bounds (d := pathMean e (planeDeriv e v m M k))
    (d₂ := pathMean e (planeDeriv e v m (M - M₁) k)) hK hPK hρ hR (pathMean_nonneg _) hM₁R
    (pathMeanOne_nonneg _) i12 ho₂ (by linarith)
    ((le_add_of_nonneg_left (mul_nonneg (by linarith) (pathMean_nonneg _))).trans i5)
    (Finset.sum_nonneg fun _ _ => pathMean_nonneg _) (pathMean_nonneg _) i6 i7
    (hr.pathMean_planeDeriv_le M₁ k hM₁t hM₁s) ?_ ?_ i8 (i9.trans ?_) i10
  · rw [hC]
    refine ⟨?_, ?_, fun k => (hfin k).1, (hfin 0).2.1, (hfin 0).2.2⟩
    · refine ((le_add_of_nonneg_left ho₂).trans i11).trans (mul_le_mul_of_nonneg_right ?_ hR)
      linarith [le_self_pow₀ hX1 (by norm_num : 3 ≠ 0), hX1]
    · refine i5.trans (mul_le_mul_of_nonneg_right ?_ hR)
      linarith [pow_le_pow_right₀ hX1 (by norm_num : 2 ≤ 3), one_le_pow₀ hX1 (n := 3)]
  · exact (pathMean_pathDeriv_le (he := he) hM₂t fun t y hp =>
      (norm_betaPart_le (hv1 t y) (hsl.dotProduct_plane t y hp) _).trans_eq (norm_unit k)).trans
        (le_add_of_nonneg_left (pathMean_nonneg _))
  · have h := (hM₁t.planeDeriv he hv hm k).pathMean_le_add he (hM₂t.planeDeriv he hv hm k)
      zero_le_one zero_le_one (F := planeDeriv e v m M k) fun t y => by
        have k2 := pathDeriv_add (e := e) (hM₁t.1.mdifferentiableAt (x := (t, y)) (by simp))
          (hM₂t.1.mdifferentiableAt (by simp)) (betaPart (v t y) (m t y) (unit k))
        simp only [Pi.sub_apply, add_sub_cancel] at k2
        rw [one_mul, one_mul]
        exact (congrArg norm k2).trans_le (norm_add_le _ _)
    rwa [one_mul, one_mul] at h
  · exact mul_le_mul_of_nonneg_right (hB4.trans (le_mul_of_one_le_right (by linarith)
      (one_le_pow₀ hK))) ho₂

end SeibergWitten.VortexSurface
