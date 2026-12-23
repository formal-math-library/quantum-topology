/-
The part of the spinor of a solution that is opposite to a field with zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Bounds
import Canon.Lemmas.SeibergWitten.LargeField.GradientLaplacian
import Canon.Lemmas.SeibergWitten.LargeField.ZerosLength
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The two parts of the spinor near the zeros of the field

Let `φ` be the spinor of a solution with the perturbation `r v - b` for large `r`, where the field
`v` may have zeros.  At points whose distance from the zeros is at least of order `r ^ (-1/3)` the
bounds for a unit field hold for `v / |v|`, with powers of `|v|` in the constants.  For a smooth
family of structures the constants are the same for all parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_norm_sq_betaPart_le_of_le`,
  `SeibergWitten.LargeField.exists_norm_sq_betaPart_le_of_le_family`: these bounds.
-/

open scoped ContDiff Manifold
open Quaternion FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bound of the part `β` near zeros. -/
theorem inv_le_of_beta_bounds {K C M k k₁ k' r w W n β D A X S x y p : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hk₁ : 0 ≤ k₁) (hr : 1 ≤ r) (hW : 0 < W) (hWM : W ≤ M) (hw : w ≤ W)
    (hk : 8 * C ^ 2 + 1 ≤ k) (hk' : 2 * k * k₁ +
      4 * (16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C) + 4 ≤ k')
    (hrW : 16 * C + 8 * (C + 32 * C ^ 2) + k₁ ≤ r * W ^ 3)
    (hX : 2 * D ^ 2 + r * (n ^ 2 + W) * β ^ 2 - 2 * β * (C * (n / W + A)) ≤ X)
    (hS : |S| ≤ 8 * C * β * D) (hx : A ^ 2 + (r * (n ^ 2 - w) - K) * n ^ 2 ≤ x) (hy : |y| * W ≤ C)
    (hp : p * W ^ 4 ≤ C) (h1 : n ^ 2 ≤ W + k₁ / r * (W ^ 2)⁻¹)
    (h0 : k * (W - n ^ 2) + k' / r * (W ^ 2)⁻¹ < r * (W * β ^ 2)) :
    M⁻¹ ≤ r * (W * X + y * β ^ 2 + 2 * S) + k * (x - y) - k' / r * p := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hk0 : 0 < k := by linarith [sq_nonneg C]
  have hM : 0 < M := hW.trans_le hWM
  have hk'0 : 0 < k' := by
    have : 0 ≤ 2 * k * k₁ := by positivity
    have : 0 ≤ 16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C := by positivity
    linarith
  set i := W⁻¹ with hi
  have hi0 : 0 < i := inv_pos.2 hW
  have hWi : W * i = 1 := mul_inv_cancel₀ hW.ne'
  have hi2 : (W ^ 2)⁻¹ = i ^ 2 := (inv_pow W 2).symm
  have hM2 : W ^ 2 ≤ M ^ 2 := by gcongr
  rw [hi2] at h1 h0
  -- the scale
  set q := r ^ 2 * W ^ 2 * β ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hrW3 : 0 ≤ r * W ^ 3 := by positivity
  have hrW' (c : ℝ) (hc : 0 ≤ c) (h : c ≤ r * W ^ 3) : c * i ^ 3 ≤ r := by
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ i ^ 3)
    have h3 : r * W ^ 3 * i ^ 3 = r := by
      rw [mul_assoc, ← mul_pow, hWi, one_pow, mul_one]
    exact h2.trans h3.le
  have hN : n ^ 2 ≤ 2 * W := by
    have h2 := hrW' k₁ hk₁ (by linarith [sq_nonneg C])
    have h3 : k₁ / r * i ^ 2 ≤ W := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      have h4 := mul_le_mul_of_nonneg_left h2 hW.le
      have h5 : W * (k₁ * i ^ 3) = k₁ * i ^ 2 := by linear_combination k₁ * i ^ 2 * hWi
      linarith
    linarith
  -- the terms of lower order
  have e1 : 16 * r * C * β * D ≤ 2 * r * W * D ^ 2 + 32 * C ^ 2 * r * β ^ 2 * i := by
    have h2 := mul_nonneg (mul_nonneg hr0.le hi0.le) (sq_nonneg (W * D - 4 * C * β))
    have h3 : r * i * (W * D - 4 * C * β) ^ 2 =
        r * W * D ^ 2 - 8 * r * C * β * D + 16 * C ^ 2 * r * β ^ 2 * i := by
      linear_combination (r * W * D ^ 2 - 8 * r * C * β * D) * hWi
    linarith
  have e2 : 2 * r * W * β * C * A ≤ q / 8 + k * A ^ 2 := by
    have h2 : 8 * C ^ 2 * A ^ 2 ≤ k * A ^ 2 := by gcongr; exact
        (le_add_of_nonneg_right zero_le_one).trans hk
    have h3 : (r * W * β - 8 * C * A) ^ 2 =
        q - 16 * r * W * β * C * A + 8 * (8 * C ^ 2 * A ^ 2) := by ring
    linarith [sq_nonneg (r * W * β - 8 * C * A)]
  have e3 : 2 * r * C * β * n ≤ q / 8 + 16 * C ^ 2 * i := by
    have h2 : 2 * r * C * β * n ≤ q / 8 + 8 * C ^ 2 * n ^ 2 * i ^ 2 := by
      have h3 := sq_nonneg (r * W * β - 8 * C * n * i)
      have h4 : (r * W * β - 8 * C * n * i) ^ 2 =
          q - 16 * r * C * β * n + 64 * C ^ 2 * n ^ 2 * i ^ 2 := by
        linear_combination -16 * r * C * β * n * hWi
      linarith
    have h3 : 8 * C ^ 2 * n ^ 2 * i ^ 2 ≤ 8 * C ^ 2 * (2 * W) * i ^ 2 := by gcongr
    have h4 : 8 * C ^ 2 * (2 * W) * i ^ 2 = 16 * C ^ 2 * i := by
      linear_combination 16 * C ^ 2 * i * hWi
    linarith
  have e4 : (C + 32 * C ^ 2) * r * β ^ 2 * i ≤ q / 8 := by
    have h2 := hrW' (8 * (C + 32 * C ^ 2)) (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r * W ^ 2 * β ^ 2)
    have h4 : r * W ^ 2 * β ^ 2 * (8 * (C + 32 * C ^ 2) * i ^ 3) =
        8 * ((C + 32 * C ^ 2) * r * β ^ 2 * i) := by
      linear_combination 8 * (C + 32 * C ^ 2) * r * β ^ 2 * i * (W * i + 1) * hWi
    have h5 : r * W ^ 2 * β ^ 2 * r = q := by ring
    linarith
  have e5 : k * K * n ^ 2 ≤ 2 * k * K * M ^ 2 * i := by
    have h2 : k * K * n ^ 2 ≤ k * K * (2 * W) := by gcongr
    have h3 : k * K * (2 * W) = 2 * k * K * W ^ 2 * i := by
      linear_combination -2 * k * K * W * hWi
    have h4 : 2 * k * K * W ^ 2 * i ≤ 2 * k * K * M ^ 2 * i := by gcongr
    linarith
  have e6 : k' / r * p ≤ k' / 16 * i := by
    have h2 : p ≤ C * i ^ 4 := by
      have h3 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ i ^ 4)
      rwa [mul_assoc, ← mul_pow, hWi, one_pow, mul_one] at h3
    have h3 := hrW' (16 * C) (by positivity) (by linarith [sq_nonneg C])
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ k' / 16 * i)
    have h5 : k' / 16 * i * (16 * C * i ^ 3) = k' * (C * i ^ 4) := by ring
    linarith
  have hy' : |y| ≤ C * i := by
    have h2 := mul_le_mul_of_nonneg_right hy hi0.le
    rwa [mul_assoc, hWi, mul_one] at h2
  have e7 : k * y ≤ k * C * i := by
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self y).trans hy') hk0.le
    linarith
  have e8 : -(C * r * β ^ 2 * i) ≤ r * (y * β ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hy') (by positivity : 0 ≤ r * β ^ 2)
    linarith
  have e9 : -(16 * r * C * β * D) ≤ r * (2 * S) := by
    have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hS) hr0.le
    linarith
  -- the main terms
  have m1 : -(r ^ 2 * W * n ^ 2 * β ^ 2) ≤ k * (r * (n ^ 2 - w)) * n ^ 2 := by
    have h2 : -(r * (W * β ^ 2)) ≤ k * (n ^ 2 - W) := by
      have : 0 ≤ k' / r * i ^ 2 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r * n ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ k * r * n ^ 2)
    linarith
  have m2 : k' / 2 * i ≤ q := by
    have h2 : (k' - k * k₁) / r * i ^ 2 ≤ r * (W * β ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
      have h4 : (k' - k * k₁) / r * i ^ 2 = k' / r * i ^ 2 - k * (k₁ / r * i ^ 2) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r * W)
    have h4 : r * W * ((k' - k * k₁) / r * i ^ 2) = (k' - k * k₁) * i := by
      have : r * W * ((k' - k * k₁) / r * i ^ 2) = (k' - k * k₁) * (r / r) * (W * i) * i := by ring
      rw [this, div_self hr0.ne', hWi]
      ring
    have h5 : k' / 2 * i ≤ (k' - k * k₁) * i := by
      gcongr
      have : 0 ≤ 16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C := by positivity
      linarith
    have h6 : r * W * (r * (W * β ^ 2)) = q := by ring
    linarith
  have m3 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ r * W)
  have m4 : r * W * (2 * D ^ 2 + r * (n ^ 2 + W) * β ^ 2 - 2 * β * (C * (n / W + A))) =
      2 * r * W * D ^ 2 + r ^ 2 * W * n ^ 2 * β ^ 2 + q - 2 * r * C * β * n -
        2 * r * W * β * C * A := by
    rw [div_eq_mul_inv, ← hi]
    linear_combination -2 * r * C * β * n * hWi
  have m5 := mul_le_mul_of_nonneg_left hx hk0.le
  have m6 : M⁻¹ ≤ i := inv_anti₀ hW hWM
  have m7 : 1 * i ≤ (k' / 4 - (16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C)) * i := by
    gcongr
    have : 0 ≤ 2 * k * k₁ := by positivity
    linarith
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The Laplacian of a product of a function and a path of spinors. -/
theorem covariantLaplacian_smul {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (ha : IsSmoothFunctionFamily a)
    {h : ℝ → Y → ℝ} (hh : IsSmoothFunctionFamily h) (hf : IsSmoothFunctionFamily f) (t : ℝ)
    (y : Y) : covariantLaplacian he u a (fun t y => h t y • f t y) t y =
      h t y • covariantLaplacian he u a f t y + pathLaplacian e h t y • f t y +
        ∑ i, (2 * pathDeriv e i h t y) • covariantPath he u a i f t y := by
  have hs {h : ℝ → Y → ℝ} {f : ℝ → Y → ℍ[ℝ]} (hh : IsSmoothFunctionFamily h)
      (hf : IsSmoothFunctionFamily f) : IsSmoothFunctionFamily fun t y => h t y • f t y :=
    ContMDiff.smul hh hf
  have hd (i : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath hdir ha i hf
  simp only [covariantLaplacian, pathLaplacian, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantPath_smul i hh hf, covariantPath_add i (hs (hh.pathDeriv he i) hf) (hs hh (hd i)),
    covariantPath_smul i (hh.pathDeriv he i) hf, covariantPath_smul i hh (hd i)]
  module

variable [CompactSpace Y]

section Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hΩ hv hb in
/-- The Laplacian of `(W φ + v φ n) / 2`, where `W` is a smooth function near the length of `v`. -/
theorem exists_norm_covariantLaplacian_sub_le : ∃ C, 0 ≤ C ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ z,
    IsPath (he p) (u p) (v p) (b p) r z → ∀ W : Y → ℝ,
      (W = fun y => √(v p y ⬝ᵥ v p y + (√r)⁻¹ ^ 2)) → ∀ t y,
        ‖covariantLaplacian (he p) (u p) (fun t => (z t).1) (fun t y =>
            (1 / 2 : ℝ) • (W y • (z t).2 y) +
              (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y))) t y -
          (r / 2 * (‖(z t).2 y‖ ^ 2 + W y)) • ((1 / 2 : ℝ) • (W y • (z t).2 y) +
            (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y)))‖ ≤
        C * (‖(z t).2 y‖ / W y +
          gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y) := by
  obtain ⟨C₀, hC₀, hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  obtain ⟨K, hK, hR⟩ := (isLowerOrderOn_laplacianRemainder hE hdir hn hΩ hb).bound 0
  have hV' : IsSmoothFunctionFamily fun p y => imQ (v p y) := imQCLM.contMDiff.comp hv
  obtain ⟨K₁, hK₁, hU⟩ := exists_norm_le_of_isCompact hΩ (hE.unitDeriv he hV')
  obtain ⟨K₂, hK₂, hU'⟩ := exists_norm_le_of_isCompact hΩ fun i =>
    hE.unitDeriv he (hE.unitDeriv he hV' i) i
  obtain ⟨M, hM, hVM⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hV'
  refine ⟨(M + 1) + 2 * (M + 1) * K * (M + 5) + 5 * C₀ + 2 * K₂ * (M + 1) + 4 * K₁, by positivity,
    fun p hp r hr z hz W hWr t y => ?_⟩
  have hV := hV'.contMDiff p
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hr0)
  have hs2 : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt hr0.le]
  have hWs : IsSmoothFunctionFamily fun _ : ℝ => W := by
    rw [hWr]
    exact isSmoothFunctionFamily_const (contMDiff_sqrt (hv.contMDiff p) hs)
  obtain ⟨hW1, hW2, -⟩ := hW p hp _ hs W hWr t y
  have h0 : 0 < v p y ⬝ᵥ v p y + r⁻¹ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (inv_pos.2 hr0)
  have hW3 : W y ^ 2 = v p y ⬝ᵥ v p y + r⁻¹ := by
    rw [hWr]
    simp only [hs2]
    exact Real.sq_sqrt h0.le
  have hW0 : 0 < W y := by
    rw [hWr]
    simp only [hs2]
    exact Real.sqrt_pos.2 h0
  have hφv : IsSmoothFunctionFamily fun t y =>
      imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_const hV) hφ)
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir p)))
  have hφW : IsSmoothFunctionFamily fun t y => W y • (z t).2 y := ContMDiff.smul hWs hφ
  set φ := (z t).2 y
  set n := imQ (direction (he p) (u p) y)
  set R := laplacianRemainder (he p) (u p) (b p) (fun t => (z t).1) (fun t => (z t).2) t y
  set A := gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y
  have h1 : covariantLaplacian (he p) (u p) (fun t => (z t).1) (fun t y =>
      (1 / 2 : ℝ) • (W y • (z t).2 y) +
        (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y))) t y -
      (r / 2 * (‖φ‖ ^ 2 + W y)) • ((1 / 2 : ℝ) • (W y • φ) + (1 / 2 : ℝ) • (imQ (v p y) * φ * n)) =
      -((1 / 4 : ℝ) • φ) + (1 / 2 : ℝ) • (W y • R + imQ (v p y) * R * n) +
        (1 / 2 : ℝ) • (pathLaplacian (e p) (fun _ => W) t y • φ) +
        (1 / 2 : ℝ) • ∑ i, (2 * pathDeriv (e p) i (fun _ => W) t y) •
          covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y +
        (1 / 2 : ℝ) • ∑ i, (unitDeriv (he p) i (unitDeriv (he p) i fun y => imQ (v p y)) y * φ +
          (2 : ℝ) • (unitDeriv (he p) i (fun y => imQ (v p y)) y *
            covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y)) * n := by
    rw [covariantLaplacian_smul_add_smul (hdir p) ha hφW hφv,
      covariantLaplacian_smul (hdir p) ha hWs hφ,
      covariantLaplacian_mul_mul (hdir p) (hn p) (hv.contMDiff p) ha hφ,
      covariantLaplacian_eq (hdir p) (hn p) (hz.isPathAt t y)]
    have h2 : imQ (v p y) * (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y)) *
        imQ (direction (he p) (u p) y) = (v p y ⬝ᵥ v p y) • (z t).2 y := by
      have h3 : imQ (v p y) * imQ (v p y) = -((v p y ⬝ᵥ v p y : ℝ) : ℍ[ℝ]) := by
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three] <;> ring
      calc _ = imQ (v p y) * imQ (v p y) * (z t).2 y *
            (imQ (direction (he p) (u p) y) * imQ (direction (he p) (u p) y)) := by noncomm_ring
        _ = _ := by
          rw [h3, imQ_mul_self_of_dotProduct_self (hn p y), mul_neg_one, neg_mul, neg_neg,
            Quaternion.coe_mul_eq_smul]
    have h3 : r / 4 * (v p y ⬝ᵥ v p y - W y ^ 2) = -(1 / 4) := by
      rw [hW3]
      field_simp
      exact sub_add_cancel_left _ _
    have h4 := congrArg (· • φ) h3
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h2]
    linear_combination (norm := module) h4
  have hM1 : ‖imQ (v p y)‖ ≤ M := hVM () p hp y
  have hWM : W y ≤ M + 1 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hW3, ← norm_imQ_sq]
    have h2 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    nlinarith [norm_nonneg (imQ (v p y))]
  have hA : 0 ≤ A := gradientNorm_nonneg _ _
  have hn1 : ‖n‖ = 1 := norm_imQ (hn p y)
  have hφ0 : 0 ≤ ‖φ‖ := norm_nonneg _
  set N := ‖φ‖ / W y
  have hN0 : 0 ≤ N := div_nonneg hφ0 hW0.le
  have hφN : ‖φ‖ ≤ (M + 1) * N := by
    have : ‖φ‖ = W y * N := (mul_div_cancel₀ _ hW0.ne').symm
    rw [this]
    gcongr
  have hR' : ‖R‖ ≤ K * (‖φ‖ + 4 * A) :=
    (hR p hp _ _ ha hφ t y).trans (mul_le_mul_of_nonneg_left (jetSize_one_le t y) hK)
  have e1 : ‖-((1 / 4 : ℝ) • φ)‖ ≤ (M + 1) * N := by
    rw [norm_neg, norm_smul]
    norm_num
    linarith
  have e2 : ‖(1 / 2 : ℝ) • (W y • R + imQ (v p y) * R * n)‖ ≤
      (M + 1) * (K * ((M + 1) * N + 4 * A)) := by
    have h2 : ‖W y • R + imQ (v p y) * R * n‖ ≤ 2 * (M + 1) * ‖R‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_mul, norm_mul, hn1, Real.norm_of_nonneg hW0.le, mul_one]
      nlinarith [norm_nonneg R]
    rw [norm_smul]
    have h3 := hR'.trans (by gcongr : K * (‖φ‖ + 4 * A) ≤ K * ((M + 1) * N + 4 * A))
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M + 1)
    norm_num
    linarith
  have e3 : ‖(1 / 2 : ℝ) • (pathLaplacian (e p) (fun _ => W) t y • φ)‖ ≤ C₀ * N := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs (pathLaplacian (e p) (fun _ => W) t y)]
    have h2 : |pathLaplacian (e p) (fun _ => W) t y| * ‖φ‖ ≤ C₀ * N := by
      have : ‖φ‖ = W y * N := (mul_div_cancel₀ _ hW0.ne').symm
      rw [this, ← mul_assoc]
      gcongr
    norm_num
    linarith [mul_nonneg hC₀ hN0]
  have e4 : ‖(1 / 2 : ℝ) • ∑ i, (2 * pathDeriv (e p) i (fun _ => W) t y) •
      covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y‖ ≤ 4 * (C₀ * A) := by
    rw [norm_smul]
    have h2 : ‖∑ i, (2 * pathDeriv (e p) i (fun _ => W) t y) •
        covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y‖ ≤
          ∑ _ : Option (Fin 3), 2 * (C₀ * A) := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, norm_mul, Real.norm_eq_abs (pathDeriv (e p) i (fun _ => W) t y), mul_assoc]
      norm_num
      exact mul_le_mul (hW1 i) (norm_covariantPath_le i t y) (norm_nonneg _) hC₀
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul] at h2
    norm_num at h2 ⊢
    linarith
  have e5 : ‖(1 / 2 : ℝ) • ∑ i, (unitDeriv (he p) i (unitDeriv (he p) i fun y => imQ (v p y)) y *
      φ + (2 : ℝ) • (unitDeriv (he p) i (fun y => imQ (v p y)) y *
        covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y)) * n‖ ≤
          2 * (K₂ * ((M + 1) * N) + 2 * (K₁ * A)) := by
    rw [norm_smul]
    have h2 : ‖∑ i, (unitDeriv (he p) i (unitDeriv (he p) i fun y => imQ (v p y)) y * φ +
        (2 : ℝ) • (unitDeriv (he p) i (fun y => imQ (v p y)) y *
          covariantPath (he p) (u p) (fun t => (z t).1) i (fun t => (z t).2) t y)) * n‖ ≤
            ∑ _ : Option (Fin 3), (K₂ * ((M + 1) * N) + 2 * (K₁ * A)) := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, hn1, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul (hU' i p hp y) hφN hφ0 hK₂
      · rw [norm_smul, norm_mul]
        norm_num
        exact mul_le_mul (hU i p hp y) (norm_covariantPath_le i t y) (norm_nonneg _) hK₁
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul] at h2
    norm_num at h2 ⊢
    linarith
  rw [h1]
  refine (norm_add_le_of_le (norm_add₄_le.trans (add_le_add (add_le_add (add_le_add e1 e2) e3) e4))
    e5).trans ?_
  have h2 : 0 ≤ M * K * N := by positivity
  have h3 : 0 ≤ M * K * A := by positivity
  have h4 : 0 ≤ M * M * K * A := by positivity
  nlinarith [mul_nonneg hC₀ hA, mul_nonneg hC₀ hN0, mul_nonneg hK₂ hA, mul_nonneg hK₁ hN0,
    mul_nonneg hK hN0, mul_nonneg hK hA, mul_nonneg hM hA, mul_nonneg hM hN0,
    mul_nonneg (mul_nonneg hM hK₂) hA, mul_nonneg (mul_nonneg hM hM) (mul_nonneg hK hN0)]

/-- The length of the field and its smooth replacement. -/
theorem sqrt_bounds {r w : ℝ} (hr : 1 ≤ r) (hw : 0 ≤ w) : 0 < √(w ^ 2 + (√r)⁻¹ ^ 2) ∧
    w ≤ √(w ^ 2 + (√r)⁻¹ ^ 2) ∧ √(w ^ 2 + (√r)⁻¹ ^ 2) ≤ w + 1 ∧
      2 * r * w * (√(w ^ 2 + (√r)⁻¹ ^ 2) - w) ≤ 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs2 : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt hr0.le]
  have hr1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hri : 0 < r⁻¹ := inv_pos.2 hr0
  rw [hs2]
  have h1 : 0 < w ^ 2 + r⁻¹ := by positivity
  have h2 : w ≤ √(w ^ 2 + r⁻¹) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨Real.sqrt_pos.2 h1, h2, Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩, ?_⟩
  have h3 : (√(w ^ 2 + r⁻¹) - w) * (√(w ^ 2 + r⁻¹) + w) = r⁻¹ := by
    linear_combination Real.sq_sqrt h1.le
  have h4 : 2 * w * (√(w ^ 2 + r⁻¹) - w) ≤ r⁻¹ := by nlinarith
  calc _ = r * (2 * w * (√(w ^ 2 + r⁻¹) - w)) := by ring
    _ ≤ r * r⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hr0.ne'

include hE hdir hn hΩ hv hb in
/-- The bound for the smooth replacement of the length. -/
theorem exists_norm_sq_smul_add_smul_le : ∃ k k', 0 < k ∧ 0 < k' ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ z B,
    IsPath (he p) (u p) (v p) (b p) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ W : Y → ℝ,
      (W = fun y => √(v p y ⬝ᵥ v p y + (√r)⁻¹ ^ 2)) → ∀ t y,
        r * (W y * ‖(1 / 2 : ℝ) • (W y • (z t).2 y) +
          (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y))‖ ^ 2) +
            k * (‖(z t).2 y‖ ^ 2 - W y) ≤ k' / r * (W y ^ 2)⁻¹ := by
  obtain ⟨K, hK, hN⟩ := exists_gradientNorm_sq_add_le (v := v) hE hdir hn hΩ hb
  obtain ⟨C₀, hC₀, hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  obtain ⟨C₁, hC₁, hb'⟩ := exists_norm_covariantLaplacian_sub_le hE hdir hn hΩ hv hb
  obtain ⟨κ, hκ, hφ'⟩ := exists_norm_sq_spinor_le_add hE hdir hn hΩ hv hb
  have hV' : IsSmoothFunctionFamily fun p y => imQ (v p y) := imQCLM.contMDiff.comp hv
  obtain ⟨M₀, hM₀, hVM⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hV'
  set M := M₀ + 1
  set C := C₀ + C₁
  set k₁ := κ * (M ^ 2 + 1)
  set k := 8 * C ^ 2 + 1
  set m := 16 * C + 8 * (C + 32 * C ^ 2) + k₁
  set k' := 2 * k * k₁ + 4 * (16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C) + 4 +
    (m ^ 2 + m * k₁ + k * k₁)
  have hC : 0 ≤ C := add_nonneg hC₀ hC₁
  have hk₁ : 0 < k₁ := by positivity
  have hk : 0 < k := by positivity
  have hm : 0 < m := by positivity
  refine ⟨k, k', hk, by positivity, fun p hp r hr z B hz hB W hWr => ?_⟩
  have hV := hV'.contMDiff p
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hr0 : 0 < r := by linarith
  have hs : 0 < (√r)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hr0)
  have hWs : IsSmoothFunctionFamily fun _ : ℝ => W := by
    rw [hWr]
    exact isSmoothFunctionFamily_const (contMDiff_sqrt (hv.contMDiff p) hs)
  have hw0 (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hw2 (y : Y) : √(v p y ⬝ᵥ v p y) ^ 2 = v p y ⬝ᵥ v p y := Real.sq_sqrt (hw0 y)
  have hWw (y : Y) : 0 < W y ∧ √(v p y ⬝ᵥ v p y) ≤ W y ∧ W y ≤ M := by
    have h1 := sqrt_bounds hr (Real.sqrt_nonneg (v p y ⬝ᵥ v p y))
    rw [hw2] at h1
    have h2 := hVM () p hp y
    rw [norm_imQ_eq] at h2
    rw [hWr]
    exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith)⟩
  set f : ℝ → Y → ℍ[ℝ] := fun t y => (1 / 2 : ℝ) • (W y • (z t).2 y) +
    (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y)) with hf'
  have hφv : IsSmoothFunctionFamily fun t y =>
      imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_const hV) hφ)
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir p)))
  have hφW : IsSmoothFunctionFamily fun t y => W y • (z t).2 y := ContMDiff.smul hWs hφ
  have hf : IsSmoothFunctionFamily f := (hφW.const_smul _).add (hφv.const_smul _)
  have hfφ (t : ℝ) (y : Y) : ‖f t y‖ ≤ W y * ‖(z t).2 y‖ := by
    refine (norm_add_le _ _).trans ?_
    have h1 := (hWw y).1
    have h2 := mul_le_mul_of_nonneg_right (hWw y).2.1 (norm_nonneg ((z t).2 y))
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul, norm_imQ (hn p y), norm_imQ_eq,
      Real.norm_of_nonneg h1.le]
    norm_num
    linarith
  have hN1 (t : ℝ) (y : Y) : ‖(z t).2 y‖ ^ 2 ≤ W y + k₁ / r * (W y ^ 2)⁻¹ := by
    have h1 := hφ' p hp r hr0 z B hz hB (W y) (hWw y).1 t y
    have h2 := (hWw y).1
    have h3 : (v p y ⬝ᵥ v p y) / W y ≤ W y := by
      rw [div_le_iff₀ h2, ← hw2]
      nlinarith [(hWw y).2.1, Real.sqrt_nonneg (v p y ⬝ᵥ v p y)]
    have h4 : κ * (1 + 1 / W y ^ 2) / r = κ * (W y ^ 2 + 1) / r * (W y ^ 2)⁻¹ := by field_simp
    have h5 : κ * (W y ^ 2 + 1) / r * (W y ^ 2)⁻¹ ≤ k₁ / r * (W y ^ 2)⁻¹ := by
      have := (hWw y).2.2
      gcongr
      exact mul_le_mul_of_nonneg_left (by gcongr) hκ.le
    linarith
  have hF := isSmoothFunctionFamily_norm_sq hf
  have hN2 := isSmoothFunctionFamily_norm_sq hφ
  have hP : IsSmoothFunctionFamily fun (_ : ℝ) y => (W y ^ 2)⁻¹ :=
    ContMDiff.inv₀ (f := fun p : ℝ × Y => W p.2 ^ 2) (ContMDiff.pow hWs 2)
      fun p => (pow_pos (hWw p.2).1 2).ne'
  have hWF : IsSmoothFunctionFamily fun t y => W y * ‖f t y‖ ^ 2 := ContMDiff.mul hWs hF
  have hg := (hWF.const_smul r).add ((hN2.sub hWs).const_smul k) |>.sub (hP.const_smul (k' / r))
  intro t y
  refine sub_nonpos.1 (nonpos_of_le_pathLaplacian (he p) hg (B := r * (M * (M * B) ^ 2) + k * B ^ 2)
    (fun t y => ?_) (c := M⁻¹) (by positivity) (fun t y h0 => ?_) t y)
  · have h1 := hWw y
    have h2 : ‖f t y‖ ≤ M * B := (hfφ t y).trans (mul_le_mul h1.2.2 (hB t y) (norm_nonneg _)
      (by positivity))
    have h3 : W y * ‖f t y‖ ^ 2 ≤ M * (M * B) ^ 2 := mul_le_mul h1.2.2
      (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) (by positivity)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hB t y) 2
    have h5 := mul_le_mul_of_nonneg_left h3 hr0.le
    have h6 : k * (‖(z t).2 y‖ ^ 2 - W y) ≤ k * B ^ 2 := by gcongr; linarith
    have h7 : 0 ≤ k' / r * (W y ^ 2)⁻¹ := by positivity
    simp only [smul_eq_mul]
    linarith
  · simp only [smul_eq_mul] at h0 ⊢
    have h1 := hWw y
    have h2 := hN1 t y
    by_cases hc : m ≤ r * W y ^ 3
    · have e1 : pathLaplacian (e p) (fun t y => r * (W y * ‖f t y‖ ^ 2) +
          k * (‖(z t).2 y‖ ^ 2 - W y) - k' / r * (W y ^ 2)⁻¹) t y =
            r * (W y * pathLaplacian (e p) (fun t y => ‖f t y‖ ^ 2) t y +
              pathLaplacian (e p) (fun _ => W) t y * ‖f t y‖ ^ 2 +
              2 * ∑ i, pathDeriv (e p) i (fun _ => W) t y *
                pathDeriv (e p) i (fun t y => ‖f t y‖ ^ 2) t y) +
            k * (pathLaplacian (e p) (fun t y => ‖(z t).2 y‖ ^ 2) t y -
              pathLaplacian (e p) (fun _ => W) t y) -
              k' / r * pathLaplacian (e p) (fun _ y => (W y ^ 2)⁻¹) t y := by
        have e2 := pathLaplacian_sub (he p) ((hWF.const_smul r).add ((hN2.sub hWs).const_smul k))
          (hP.const_smul (k' / r)) t y
        have e3 := pathLaplacian_add (he p) (hWF.const_smul r) ((hN2.sub hWs).const_smul k) t y
        have e4 := pathLaplacian_const_mul (he p) hWF r t y
        have e5 := pathLaplacian_const_mul (he p) (hN2.sub hWs) k t y
        have e6 := pathLaplacian_const_mul (he p) hP (k' / r) t y
        have e7 := pathLaplacian_mul (he p) hWs hF t y
        have e8 := pathLaplacian_sub (he p) hN2 hWs t y
        simp only [smul_eq_mul] at e2 e3
        rw [e2, e3, e4, e5, e6, e7, e8]
      have hA := gradientNorm_nonneg (he := he p) (u := u p) (a := fun t => (z t).1)
        (f := fun t => (z t).2) t y
      rw [e1]
      refine inv_le_of_beta_bounds (C := C) (k₁ := k₁) (n := ‖(z t).2 y‖) (M := M)
        (D := gradientNorm (he p) (u p) (fun t => (z t).1) f t y)
        (A := gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y)
        (w := √(v p y ⬝ᵥ v p y)) hK hC hk₁.le hr h1.1 h1.2.2 h1.2.1 le_rfl ?_ hc ?_ ?_
        (hN p hp r z hr0.le hz t y) ?_ ?_ h2 (by linarith)
      · have : 0 ≤ m ^ 2 + m * k₁ + k * k₁ := by positivity
        linarith
      · rw [pathLaplacian_norm_sq (a := fun t => (z t).1) (hdir p) (hn p) ha hf, ← gradientNorm_sq]
        have h3 := (abs_real_inner_le_norm (f t y) _).trans
          (mul_le_mul_of_nonneg_left (hb' p hp r hr z hz W hWr t y) (norm_nonneg _))
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
        have h4 : C₁ * (‖(z t).2 y‖ / W y +
            gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y) ≤
              C * (‖(z t).2 y‖ / W y +
                gradientNorm (he p) (u p) (fun t => (z t).1) (fun t => (z t).2) t y) := by
          have := h1.1
          gcongr
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (f t y))
        linarith [neg_le_of_abs_le h3]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
          (b := ∑ _ : Option (Fin 3),
            C * (2 * (‖f t y‖ * gradientNorm (he p) (u p) (fun t => (z t).1) f t y))) ?_)
        · rw [abs_mul]
          exact mul_le_mul (((hW p hp _ hs W hWr t y).1 i).trans (by linarith))
            (abs_pathDeriv_norm_sq_le (hdir p) (hn p) hf i t y) (abs_nonneg _) hC
        · simp
          ring
      · exact (hW p hp _ hs W hWr t y).2.1.trans (by linarith)
      · exact (hW p hp _ hs W hWr t y).2.2.trans (by linarith)
    · exfalso
      have h3 := (hWw y).1
      have h4 : r * W y ^ 3 * ‖(z t).2 y‖ ^ 2 ≤ m * (W y + k₁ / r * (W y ^ 2)⁻¹) :=
        mul_le_mul (not_le.1 hc).le h2 (sq_nonneg _) hm.le
      have h5 : r * (W y * ‖f t y‖ ^ 2) ≤ r * W y ^ 3 * ‖(z t).2 y‖ ^ 2 := by
        have h6 := pow_le_pow_left₀ (norm_nonneg _) (hfφ t y) 2
        have h7 := mul_le_mul_of_nonneg_left h6 (mul_pos hr0 h3).le
        linarith
      have h6 : W y ≤ m / r * (W y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
        linarith
      have h7 : k * (‖(z t).2 y‖ ^ 2 - W y) ≤ k * (k₁ / r * (W y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) hk.le
      have h8 : (m ^ 2 + m * k₁ + k * k₁) / r * (W y ^ 2)⁻¹ ≤ k' / r * (W y ^ 2)⁻¹ := by
        gcongr
        have : 0 ≤ 2 * k * k₁ := by positivity
        have : 0 ≤ 16 * C ^ 2 + 2 * k * K * M ^ 2 + k * C := by positivity
        linarith
      have h9 : (m ^ 2 + m * k₁ + k * k₁) / r * (W y ^ 2)⁻¹ = m * (m / r * (W y ^ 2)⁻¹) +
          m * (k₁ / r * (W y ^ 2)⁻¹) + k * (k₁ / r * (W y ^ 2)⁻¹) := by ring
      have h10 := mul_le_mul_of_nonneg_left h6 hm.le
      linarith

/-- The part `β` of a spinor, compared with the same combination for a number `W` near the length
`w` of the field. -/
theorem norm_sq_smul_betaPart_le {v n : Fin 3 → ℝ} {φ : ℍ[ℝ]} {w W : ℝ} (hw : 0 < w) :
    w ^ 2 * ‖betaPart (w⁻¹ • v) n φ‖ ^ 2 ≤
      2 * ‖(1 / 2 : ℝ) • (W • φ) + (1 / 2 : ℝ) • (imQ v * φ * imQ n)‖ ^ 2 +
        (W - w) ^ 2 / 2 * ‖φ‖ ^ 2 := by
  have h1 : w • betaPart (w⁻¹ • v) n φ = (1 / 2 : ℝ) • (W • φ) +
      (1 / 2 : ℝ) • (imQ v * φ * imQ n) - ((W - w) / 2) • φ := by
    have h2 : imQ (w⁻¹ • v) = w⁻¹ • imQ v := imQCLM.map_smul _ _
    rw [betaPart, h2, smul_mul_assoc, smul_mul_assoc, smul_comm w, smul_add, smul_smul w w⁻¹,
      mul_inv_cancel₀ hw.ne']
    module
  have h2 : w ^ 2 * ‖betaPart (w⁻¹ • v) n φ‖ ^ 2 = ‖w • betaPart (w⁻¹ • v) n φ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h2, h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  have h3 : ‖((W - w) / 2) • φ‖ ^ 2 = (W - w) ^ 2 / 4 * ‖φ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [sq_nonneg (‖(1 / 2 : ℝ) • (W • φ) + (1 / 2 : ℝ) • (imQ v * φ * imQ n)‖ -
    ‖((W - w) / 2) • φ‖)]

include hE hdir hn hΩ hv hb in
/-- **The bounds of the two parts of the spinor away from the zeros of the field**, with one
constant for a smooth family. -/
theorem exists_norm_sq_betaPart_le_of_le_family : ∃ κ, 0 < κ ∧ ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ z B,
    IsPath (he p) (u p) (v p) (b p) r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y w,
      w = √(v p y ⬝ᵥ v p y) → κ * r ^ (-(1 / 3) : ℝ) ≤ w → ‖(z t).2 y‖ ^ 2 ≤ w + κ / (r * w ^ 2) ∧
      r * w ^ 3 * ‖betaPart (w⁻¹ • v p y) (direction (he p) (u p) y) ((z t).2 y)‖ ^ 2 ≤
        κ * (w - ‖alphaPart (w⁻¹ • v p y) (direction (he p) (u p) y) ((z t).2 y)‖ ^ 2 +
          κ / (r * w ^ 2)) := by
  obtain ⟨k, k', hk, hk', h⟩ := exists_norm_sq_smul_add_smul_le hE hdir hn hΩ hv hb
  obtain ⟨κ, hκ, h'⟩ := exists_norm_sq_spinor_le_of_ne_zero_family hE hdir hn hΩ hv hb
  have hV' : IsSmoothFunctionFamily fun p y => imQ (v p y) := imQCLM.contMDiff.comp hv
  obtain ⟨M₀, hM₀, hVM⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ => hV'
  set M := M₀ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left hM₀
  set C := k * M + 2 * k' + M * (M + κ)
  have hC : 0 < C := by positivity
  refine ⟨2 * k + C + κ + M, by positivity, fun p hp r hr z B hz hB t y w hw hκw => ?_⟩
  have hr0 : 0 < r := by linarith
  set s := r ^ (-(1 / 3) : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hrs : r * s ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hr0.ne'
  have hMw : M * s ≤ w := le_trans (by gcongr; linarith) hκw
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hMw
  have hw2 : w ^ 2 = v p y ⬝ᵥ v p y :=
    hw ▸ Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h1 := h' p hp r hr0 z B hz hB t y w hw hw0
  have h2 := h p hp r hr z B hz hB _ rfl t y
  rw [← hw2] at h2
  obtain ⟨b1, b2, b3, b4⟩ := sqrt_bounds hr hw0.le
  set W := √(w ^ 2 + (√r)⁻¹ ^ 2)
  set β := ‖betaPart (w⁻¹ • v p y) (direction (he p) (u p) y) ((z t).2 y)‖ with hβ
  set α := ‖alphaPart (w⁻¹ • v p y) (direction (he p) (u p) y) ((z t).2 y)‖
  have hN : ‖(z t).2 y‖ ^ 2 = α ^ 2 + β ^ 2 := by
    refine norm_sq_eq ?_ (hn p y)
    rw [smul_dotProduct, dotProduct_smul, ← hw2, smul_eq_mul, smul_eq_mul]
    field_simp
  have hwM : w ≤ M := by
    have h3 := hVM () p hp y
    rw [norm_imQ_eq, ← hw] at h3
    exact le_add_of_le_of_nonneg h3 zero_le_one
  have hrw : 1 ≤ r * w ^ 2 := by
    have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
    have h3 : s ^ 2 ≤ w ^ 2 := by
      gcongr
      exact (le_mul_of_one_le_left hs.le hM).trans hMw
    have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
    have h5 : r * s ^ 3 ≤ r * s ^ 2 := by
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    linarith
  refine ⟨h1.trans ?_, ?_⟩
  · gcongr
    linarith
  have h3 := norm_sq_smul_betaPart_le (v := v p y) (n := direction (he p) (u p) y) (φ := (z t).2 y)
    (W := W) hw0
  refine le_mul_add_div_of_le (k := 2 * k) (k' := C) (l := κ) (by positivity) (by positivity) hC.le
    hκ.le ?_ (by linarith) ?_
  · linarith [sq_nonneg β]
  set b' := ‖(1 / 2 : ℝ) • (W • (z t).2 y) +
    (1 / 2 : ℝ) • (imQ (v p y) * (z t).2 y * imQ (direction (he p) (u p) y))‖
  set N := ‖(z t).2 y‖ ^ 2
  have hN0 : 0 ≤ N := sq_nonneg _
  set x := (r * w ^ 2)⁻¹
  have hx : 0 < x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ hrw
  have hxr : r * w ^ 2 * x = 1 := mul_inv_cancel₀ (by positivity)
  have e1 : W - w ≤ M / 2 * x := by
    have h4 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ w / 2 * x)
    have h5 : w / 2 * x * (2 * r * w * (W - w)) = W - w := by linear_combination (W - w) * hxr
    have h6 : w / 2 * x ≤ M / 2 * x := by gcongr
    linarith
  have e2 : k' / r * (W ^ 2)⁻¹ ≤ k' * x := by
    have h4 : k' * x = k' / r * (w ^ 2)⁻¹ := by
      simp only [x, mul_inv]
      ring
    rw [h4]
    gcongr
  have e3 : N ≤ M + κ := by
    have h4 : κ / (r * w ^ 2) ≤ κ := div_le_self hκ.le hrw
    linarith
  have e4 : r * W * (W - w) ≤ 1 := by
    have h4 : W ≤ 2 * w := by
      have h5 := mul_le_mul_of_nonneg_right hrw (sub_nonneg.2 b2)
      have h6 := mul_le_mul_of_nonneg_left b4 hw0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hr0.le (sub_nonneg.2 b2))
    linarith
  have e5 : r * W * ((W - w) ^ 2 / 2 * N) ≤ M * (M + κ) * x := by
    have h4 : r * W * (W - w) * (W - w) ≤ 1 * (M / 2 * x) :=
      mul_le_mul e4 e1 (sub_nonneg.2 b2) zero_le_one
    have h5 := mul_le_mul h4 e3 hN0 (by positivity)
    have h6 : 0 ≤ M * (M + κ) * x := by positivity
    linarith
  rw [← hβ] at h3
  have e6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r * W)
  have e7 : r * w ^ 3 * β ^ 2 ≤ r * W * (w ^ 2 * β ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ r * (w ^ 2 * β ^ 2))
    linarith
  have e8 := mul_le_mul_of_nonneg_left e1 hk.le
  have e9 : 0 ≤ k * β ^ 2 := by positivity
  have e10 : C * x = k * M * x + 2 * k' * x + M * (M + κ) * x := by ring
  have e11 : k * N = k * α ^ 2 + k * β ^ 2 := by rw [hN, mul_add]
  rw [div_eq_mul_inv]
  change _ ≤ 2 * k * (w - α ^ 2) + C * x
  linarith

end Family

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- **The bounds of the two parts of the spinor away from the zeros of the field.** -/
theorem exists_norm_sq_betaPart_le_of_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ κ, 0 < κ ∧ ∀ r, 1 ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y w,
      w = √(v y ⬝ᵥ v y) → κ * r ^ (-(1 / 3) : ℝ) ≤ w → ‖(z t).2 y‖ ^ 2 ≤ w + κ / (r * w ^ 2) ∧
      r * w ^ 3 * ‖betaPart (w⁻¹ • v y) (direction he u y) ((z t).2 y)‖ ^ 2 ≤
        κ * (w - ‖alphaPart (w⁻¹ • v y) (direction he u y) ((z t).2 y)‖ ^ 2 +
          κ / (r * w ^ 2)) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_sq_betaPart_le_of_le_family (Λ := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (isSmoothFunctionFamily_const hb)
  exact ⟨κ, hκ, h 0 rfl⟩

end SeibergWitten.LargeField
