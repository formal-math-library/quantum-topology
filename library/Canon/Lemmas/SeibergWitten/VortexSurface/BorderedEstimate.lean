/-
The adjoint estimate with borders along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedAdjoint

/-!
# The adjoint estimate with borders along a curve

If the linearised equation of a holomorphic curve, made complex linear for some times, can be solved
weakly with borders, then the formal adjoint of the Seiberg-Witten equations, linearised at thin
vortices along the curve and deformed in the same way, is injective with borders. The bound does not
depend on the curve, up to errors that tend to zero for a large field.

## Main result

* `SeibergWitten.VortexSurface.exists_pathMean_le_of_curve`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The real inequalities. -/
private theorem le_of_bordered_estimates {a b c₁ c₃ m k p C ρ n M F G N X : ℝ} (hc₁ : 0 < c₁)
    (hc₃ : 0 < c₃) (hm : 0 ≤ m) (hk : 0 ≤ k) (hp : 0 ≤ p) (hC : 0 ≤ C) (hn : 0 ≤ n) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (hN : 0 ≤ N) (hX : 0 ≤ X) (hρ : 0 < ρ)
    (hρC : 4 * k * (1 / c₁ + p / c₃) * C ≤ ρ) (h1 : n ^ 2 ≤ 2 * (a + b))
    (h2 : c₁ * a ≤ M * (m * F + C / ρ * (N + X))) (h3 : c₃ * b ≤ k * n * p * (G + C / ρ * (N + n)))
    (h4 : M ≤ k * n) :
    n ≤ 4 * k * (m / c₁ + p / c₃) * (F + G) + 4 * k * (1 / c₁ + p / c₃) * C / ρ * (N + X) := by
  have hCρ : 0 ≤ C / ρ := by positivity
  have h5 : a ≤ k * n * (m * F + C / ρ * (N + X)) / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have h6 : b ≤ k * n * p * (G + C / ρ * (N + n)) / c₃ := by
    rw [le_div_iff₀ hc₃, mul_comm]
    exact h3
  have h7 : n ≤ 2 * k * ((m / c₁ + p / c₃) * (F + G) +
      (1 / c₁ + p / c₃) * (C / ρ) * (N + X + n)) := by
    rcases hn.eq_or_lt with h | h
    · rw [← h]
      positivity
    · refine le_of_mul_le_mul_left ?_ h
      have e1 : k * n * (m * F + C / ρ * (N + X)) / c₁ + k * n * p * (G + C / ρ * (N + n)) / c₃ +
          k * n * (m / c₁ * G + p / c₃ * F + C / ρ * n / c₁ + p / c₃ * (C / ρ) * X) =
          n * (k * ((m / c₁ + p / c₃) * (F + G) +
            (1 / c₁ + p / c₃) * (C / ρ) * (N + X + n))) := by
        ring
      have e2 : 0 ≤ k * n * (m / c₁ * G + p / c₃ * F + C / ρ * n / c₁ + p / c₃ * (C / ρ) * X) := by
        positivity
      nlinarith
  have h8 : 2 * k * ((1 / c₁ + p / c₃) * (C / ρ) * n) ≤ n / 2 := by
    have h9 : 4 * k * (1 / c₁ + p / c₃) * C / ρ ≤ 1 := (div_le_one hρ).2 hρC
    have h10 := mul_le_mul_of_nonneg_right h9 hn
    have e1 : 4 * k * (1 / c₁ + p / c₃) * C / ρ * n =
        2 * (2 * k * ((1 / c₁ + p / c₃) * (C / ρ) * n)) := by ring
    linarith
  have e1 : 4 * k * (m / c₁ + p / c₃) * (F + G) + 4 * k * (1 / c₁ + p / c₃) * C / ρ * (N + X) =
      2 * (2 * k * ((m / c₁ + p / c₃) * (F + G) + (1 / c₁ + p / c₃) * (C / ρ) * (N + X + n)) -
        2 * k * ((1 / c₁ + p / c₃) * (C / ρ) * n)) := by ring
  linarith

/-- The real inequalities, with the errors. -/
private theorem add_le_of_bordered_estimates
    {a b c₁ c₃ m k p q C₁ C₂ ρ n M F G N X J S S' L x y U c d μ : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 ≤ n) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hN : 0 ≤ N) (hX : 0 ≤ X) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hρ : 0 < ρ)
    (hρC : 4 * k * (1 / c₁ + p / c₃) * (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|) ≤ ρ)
    (h1 : n ^ 2 ≤ 2 * (a + b)) (h2 : c₁ * a = c₁ * J + S) (e1 : L + S' ≤ F * μ) (e2 : μ ≤ m * y)
    (e3 : c ≤ m * x) (e4 : S ≤ S' + q * X * (C₂ / ρ * y)) (e5 : U ≤ c + d)
    (e6 : c₃ * b ≤ k * n * p * (G + C₂ / ρ * x + d * |C₂|)) (h3 : ρ * |L - c₁ * J| ≤ C₁ * N * M)
    (h4 : ρ * d ≤ C₁ * N) (hM : M ≤ k * n) (hx : x ≤ n) (hy : y ≤ M) (hXn : X ≤ c₁ / c₃ * n) :
    U + X ≤ (m + c₁ / c₃) * (4 * k * (m / c₁ + p / c₃)) * (F + G) +
      ((m + c₁ / c₃) * (4 * k * (1 / c₁ + p / c₃) * (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|)) +
        |C₁|) / ρ * (N + X) := by
  have hM0 : 0 ≤ M := hy0.trans hy
  have hA := abs_nonneg C₁
  have hB := abs_nonneg C₂
  have hAB := mul_nonneg hA hB
  have hqB := mul_nonneg hq hB
  set C := |C₁| + q * |C₂| + |C₂| + |C₁| * |C₂| with hC
  have hC0 : 0 ≤ C := by positivity
  have h5 : d ≤ |C₁| / ρ * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
  have h6 : c₁ * J ≤ L + |C₁| / ρ * N * M := by
    have h7 : |L - c₁ * J| ≤ |C₁| / ρ * N * M := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
      exact h3.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hN) hM0)
    linarith [(abs_le.1 h7).1]
  have h7 : C₂ / ρ * y ≤ |C₂| / ρ * M := by
    refine mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) hρ.le) hy hy0 (by positivity)
  have h8 : c₁ * a ≤ M * (m * F + C / ρ * (N + X)) := by
    have k1 : F * μ ≤ F * (m * M) :=
      mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left hy hm)) hF
    have k2 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hq hX)
    have k3 : 0 ≤ M * ((q * |C₂| + |C₂| + |C₁| * |C₂|) / ρ * N +
      (|C₁| + |C₂| + |C₁| * |C₂|) / ρ * X) := by positivity
    have k4 : M * (m * F + C / ρ * (N + X)) = F * (m * M) + |C₁| / ρ * N * M +
        q * X * (|C₂| / ρ * M) + M * ((q * |C₂| + |C₂| + |C₁| * |C₂|) / ρ * N +
          (|C₁| + |C₂| + |C₁| * |C₂|) / ρ * X) := by
      rw [hC]
      ring
    linarith
  have h9 : c₃ * b ≤ k * n * p * (G + C / ρ * (N + n)) := by
    refine e6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have k1 : C₂ / ρ * x ≤ |C₂| / ρ * n :=
      mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) hρ.le) hx hx0 (by positivity)
    have k2 := mul_le_mul_of_nonneg_right h5 hB
    have k3 : 0 ≤ (|C₁| + q * |C₂| + |C₂|) / ρ * N + (|C₁| + q * |C₂| + |C₁| * |C₂|) / ρ * n := by
      positivity
    have k4 : G + C / ρ * (N + n) = G + |C₂| / ρ * n + |C₁| / ρ * N * |C₂| +
        ((|C₁| + q * |C₂| + |C₂|) / ρ * N + (|C₁| + q * |C₂| + |C₁| * |C₂|) / ρ * n) := by
      rw [hC]
      ring
    linarith
  have h10 := le_of_bordered_estimates hc₁ hc₃ hm hk hp hC0 hn hF hG hN hX hρ hρC h1 h8 h9 hM
  have h11 : U + X ≤ (m + c₁ / c₃) * n + |C₁| / ρ * N := by
    linarith [mul_le_mul_of_nonneg_left hx hm]
  have h12 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ m + c₁ / c₃)
  have h13 : 0 ≤ |C₁| / ρ * X := by positivity
  have h14 : ((m + c₁ / c₃) * (4 * k * (1 / c₁ + p / c₃) * C) + |C₁|) / ρ * (N + X) =
      (m + c₁ / c₃) * (4 * k * (1 / c₁ + p / c₃) * C / ρ * (N + X)) + |C₁| / ρ * N +
        |C₁| / ρ * X := by
    ring
  linarith

/-- Sums with nearly the same terms. -/
private theorem sum_mul_le_add {q : ℕ} (x : Fin q → ℝ) {a b : Fin q → ℝ} {D : ℝ}
    (h : ∀ j, |b j - a j| ≤ D) : ∑ j, x j * a j ≤ ∑ j, x j * b j + q * ‖x‖ * D := by
  have h1 (j : Fin q) : x j * a j ≤ x j * b j + ‖x‖ * D := by
    have h2 := mul_le_mul (norm_le_pi_norm x j) (h j) (abs_nonneg _) (norm_nonneg x)
    rw [Real.norm_eq_abs, ← abs_mul, mul_sub] at h2
    linarith [(abs_le.1 h2).1]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {Ω : Set (ℝ × Y)} {φ : ℝ → Y → ℍ[ℝ]}

/-- Borders are continuous with compact support. -/
private theorem isCompactPath_borderField {h : ℝ → Y → ℍ[ℝ]}
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hh : IsTestField Ω h) (r : ℝ) :
    IsCompactPath (borderField r φ h) := by
  refine hh.isCompactPath.of_eq_zero ?_ fun t y h0 => by simp [borderField, h0]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
    (((((hφ.norm.pow 2).sub continuous_const).div_const _).smul hh.1.continuous).prodMk
      continuous_const)

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- A product with a field, borders added. -/
private theorem integral_inner_add_sum_le {q : ℕ} {L m : ℝ → Y → SpinorPair}
    {b : Fin q → ℝ → Y → SpinorPair} (hL : IsCompactPath L) (hm : IsCompactPath m)
    (hb : ∀ j, IsCompactPath (b j)) (x : Fin q → ℝ) :
    ∫ p : ℝ × Y, ⟪L p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
        ∑ j, x j * ∫ p : ℝ × Y, ⟪m p.1 p.2, b j p.1 p.2⟫ ∂(volume.prod (frameVolume e)) ≤
      pathMean e (fun t y => L t y + ∑ j, x j • b j t y) * pathMean e m := by
  have h1 (j : Fin q) : IsCompactPath fun t y => x j • b j t y :=
    (hb j).of_eq_zero ((hb j).1.const_smul (x j)) fun t y h => by rw [h, smul_zero]
  have h2 := hL.add (IsCompactPath.sum Finset.univ fun j _ => h1 j)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h2.abs_integral_inner_le he hm))
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hm.integrable_inner he (hb j)).const_mul (x j),
    ← integral_add (hL.integrable_inner he hm)
      (integrable_finsetSum _ fun j _ => (hm.integrable_inner he (hb j)).const_mul (x j))]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [real_inner_comm (m p.1 p.2), inner_add_right, inner_sum, real_inner_smul_right]

include he in
/-- Products of a field `U` near `c` with borders, and numbers. -/
private theorem sum_mul_le {p : ℕ} {U c : ℝ → Y → SpinorPair} {b : Fin p → ℝ → Y → SpinorPair}
    (hU : IsCompactPath U) (hc : IsCompactPath c) (hb : ∀ i, IsCompactPath (b i))
    {s a z : Fin p → ℝ} {c₃ C D G k : ℝ} (hs : ∀ i, |s i| ≤ k) (hC : ∀ i, pathMean e (b i) ≤ C)
    (ha : ∀ i,
      |∫ p : ℝ × Y, ⟪c p.1 p.2, b i p.1 p.2⟫ ∂(volume.prod (frameVolume e)) - c₃ * a i| ≤ D)
    (hG : ‖fun i => ∫ p : ℝ × Y, ⟪U p.1 p.2, b i p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
      c₃ * z i‖ ≤ G) :
    c₃ * ∑ i, s i * (a i + z i) ≤
      k * p * (G + D + pathMean e (fun t y => U t y - c t y) * C) := by
  have h1 (i : Fin p) : |c₃ * (a i + z i)| ≤
      G + D + pathMean e (fun t y => U t y - c t y) * C := by
    have h2 := (norm_le_pi_norm _ i).trans hG
    rw [Real.norm_eq_abs] at h2
    have h3 := ((hU.sub hc).abs_integral_inner_le he (hb i)).trans
      (mul_le_mul_of_nonneg_left (hC i) (pathMean_nonneg _))
    simp only [inner_sub_left] at h3
    rw [integral_sub (hU.integrable_inner he (hb i)) (hc.integrable_inner he (hb i))] at h3
    have h4 := abs_le.1 (ha i)
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => ?_).trans_eq
    (b := Finset.univ.card • (k * (G + D + pathMean e (fun t y => U t y - c t y) * C))) ?_
  · have h2 := mul_le_mul (hs i) (h1 i) (abs_nonneg _) ((abs_nonneg _).trans (hs i))
    rw [← abs_mul] at h2
    exact (by ring : c₃ * (s i * (a i + z i)) = s i * (c₃ * (a i + z i))).trans_le
      ((le_abs_self _).trans h2)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

include he in
/-- A field `U` near `c` and numbers `x`, in terms of products with a field `m` and with borders. -/
private theorem pathMean_add_norm_le {p q : ℕ} {L m U c : ℝ → Y → SpinorPair}
    {g : Fin p → ℝ → Y → SpinorPair} {h : Fin q → ℝ → Y → SpinorPair} (hL : IsCompactPath L)
    (hm : IsCompactPath m) (hU : IsCompactPath U) (hc : IsCompactPath c)
    (hg : ∀ i, IsCompactPath (g i)) (hh : ∀ j, IsCompactPath (h j)) {x a : Fin q → ℝ}
    {s b : Fin p → ℝ} {X : Matrix (Fin q) (Fin p) ℝ} {c₁ c₃ C₁ C₂ I I₁ I₂ J K N ρ : ℝ}
    (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) (hρ : 0 < ρ) (hN0 : 0 ≤ N) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (hI : I₂ ≤ I) (hρC : 4 * |K| * (1 / c₁ + p / c₃) *
      (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|) ≤ ρ)
    (h1 : ρ * pathMean e (fun t y => U t y - c t y) ≤ C₁ * N)
    (h2 : ρ * |∫ p : ℝ × Y, ⟪L p.1 p.2, m p.1 p.2⟫ ∂(volume.prod (frameVolume e)) - c₁ * J| ≤
      C₁ * N * √I)
    (h3 : pathMean e c ≤ √(2 * c₁) * √I₁) (h4 : pathMean e m ≤ √(2 * c₁) * √I₂)
    (h5 : ∀ i, pathMean e (g i) ≤ C₂ ∧
      |∫ p : ℝ × Y, ⟪c p.1 p.2, g i p.1 p.2⟫ ∂(volume.prod (frameVolume e)) - c₃ * b i| ≤
        C₂ / ρ * √I₁)
    (h6 : ∀ j, |∫ p : ℝ × Y, ⟪m p.1 p.2, h j p.1 p.2⟫ ∂(volume.prod (frameVolume e)) - c₃ * a j| ≤
      C₂ / ρ * √I₂)
    (h7 : I + ∑ i, s i ^ 2 ≤ K ^ 2 * (I₁ + ∑ j, (c₃ / c₁ * x j) ^ 2))
    (h8 : I₁ + ∑ j, (c₃ / c₁ * x j) ^ 2 ≤
      2 * (J + ∑ i, s i * b i + ∑ j, c₃ / c₁ * x j * (a j + X.mulVec s j))) :
    pathMean e U + ‖x‖ ≤ (√(2 * c₁) + c₁ / c₃) * (4 * |K| * (√(2 * c₁) / c₁ + p / c₃)) *
        (pathMean e (fun t y => L t y + ∑ j, x j • h j t y) +
          ‖fun i => ∫ p : ℝ × Y, ⟪U p.1 p.2, g i p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
            c₃ ^ 2 / c₁ * X.vecMul x i‖) +
      ((√(2 * c₁) + c₁ / c₃) * (4 * |K| * (1 / c₁ + p / c₃) *
        (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|)) + |C₁|) / ρ * (N + ‖x‖) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin q → ℝ, ∀ j, c₃ / c₁ * x j = y j := ⟨_, fun j => rfl⟩
  simp only [hy] at h7 h8
  have hy0 : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hs0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨n, hn0, hn2⟩ : ∃ n : ℝ, 0 ≤ n ∧ n ^ 2 = I₁ + ∑ j, y j ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (add_nonneg hI₁ hy0)⟩
  rw [← hn2, ← sq_abs K, ← mul_pow] at h7
  have hsn (i : Fin p) : |s i| ≤ |K| * n := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    linarith [Finset.single_le_sum (f := fun i => s i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)]
  have hxn : ‖x‖ ≤ c₁ / c₃ * n := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have h9 : |y j| ≤ n := by
      refine abs_le_of_sq_le_sq ?_ hn0
      linarith [Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)]
    have h10 : x j = c₁ / c₃ * y j := by
      rw [← hy]
      field_simp
    rw [h10, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c₁ / c₃)]
    exact mul_le_mul_of_nonneg_left h9 (by positivity)
  have e1 := hc.pathMean_add_le he (hU.sub hc)
  simp only [add_sub_cancel] at e1
  have e2 := sum_mul_le (he := he) (z := X.vecMul y) hU hc hg hsn
    (fun i => (h5 i).1.trans (le_abs_self _)) (fun i => (h5 i).2) (G := ‖fun i =>
      ∫ p : ℝ × Y, ⟪U p.1 p.2, g i p.1 p.2⟫ ∂(volume.prod (frameVolume e)) +
        c₃ ^ 2 / c₁ * X.vecMul x i‖) (le_of_eq (congrArg norm (funext fun i => by
          rw [← (funext hy : (c₃ / c₁) • x = y), Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
          ring)))
  refine add_le_of_bordered_estimates (a := J + ∑ j, y j * a j) hc₁ hc₃ (Real.sqrt_nonneg _)
    (abs_nonneg K) (Nat.cast_nonneg p) (Nat.cast_nonneg q) hn0 (pathMean_nonneg _) (norm_nonneg _)
    hN0 (norm_nonneg x) (Real.sqrt_nonneg I₁) (Real.sqrt_nonneg I₂) hρ hρC ?_ ?_
    (integral_inner_add_sum_le (he := he) hL hm hh x) h4 h3 (sum_mul_le_add x h6) e1 e2 h2 h1
    (Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩)
    (Real.sqrt_le_iff.2 ⟨hn0, by linarith⟩) (Real.sqrt_le_sqrt hI) hxn
  · have h9 : ∑ j, y j * X.mulVec s j = ∑ i, s i * X.vecMul y i :=
      (Matrix.dotProduct_mulVec y X s).trans (dotProduct_comm _ _)
    rw [hn2]
    refine h8.trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, h9]
    ring
  · rw [mul_add, Finset.mul_sum]
    refine congrArg (c₁ * J + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← hy]
    field_simp

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hu hu0 hv hv1

section Curve

variable {d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖))

include hσ hd hc

/-- The mean square of a normal field on the curve is part of that with its derivatives. -/
private theorem curveIntegral_norm_sq_le {η w w' : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η)
    (hηΩ : IsTestField Ω (spread σ d foot η)) (hw : IsTestField univ w) (hw' : IsTestField univ w')
    (h : ∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) t y ∧
      w' t y = curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot fun s' z =>
        η s' z * imQ (direction he u z)) t y) :
    curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
      curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2 + ‖w t y‖ ^ 2 + ‖w' t y‖ ^ 2) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  -- the support on the curve
  have h1 {η' : ℝ → Y → ℍ[ℝ]} (hη' : ∀ t y, η t y = 0 → η' t y = 0) {p : ℝ × Y}
      (hp : p ∉ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2) :
      curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η') p.1 p.2 = 0 := by
    rw [curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with p hp
    have h3 : spread σ d foot η' p.1 p.2 = 0 := by
      rcases smul_eq_zero.1 hp with h | h
      · rw [spread, h, zero_smul]
      · rw [spread, hη' _ _ h, smul_zero]
    rw [normalField, h3]
    simp [alphaPart]
  have hs {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x) :
      HasCompactSupport fun p : ℝ × Y => ‖x p.1 p.2‖ ^ 2 :=
    hx.2.1.comp_left (g := fun q : ℍ[ℝ] => ‖q‖ ^ 2) (by simp)
  refine curveIntegral_le hn hn1 hv' hvl (fun _ => hv1) hσ hd hc (isCurveFunction_norm_sq hd hη hηΩ)
    ⟨((hη.1.continuous.norm.pow 2).add (hw.1.continuous.norm.pow 2)).add
      (hw'.1.continuous.norm.pow 2), ((hs hη).add (hs hw)).add (hs hw'),
        (closure_minimal (fun p hp => ?_) isClosed_closure).trans hηΩ.2.2⟩ fun t y _ => ?_
  · by_contra h2
    have h0 : σ p.1 p.2 = 0 := hp.1
    refine hp.2 ?_
    have h3 : η p.1 p.2 = 0 := (spread_of_eq_zero hd h0).symm.trans
      (image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot η p.1 p.2) h2)
    have h4 : w p.1 p.2 = 0 := (h _ _ h0).1.trans (h1 (fun _ _ h => h) h2)
    have h5 : w' p.1 p.2 = 0 := (h _ _ h0).2.trans (h1 (fun _ _ h => by rw [h, zero_mul]) h2)
    simp [h3, h4, h5]
  · linarith [sq_nonneg ‖w t y‖, sq_nonneg ‖w' t y‖]

end Curve

variable {κ : ℝ} {f : ℂ → ℝ} (hf : IsProfile κ f) (hκ : 0 < κ)

include hf hκ

/-- **The adjoint estimate with borders along a curve.** The bound does not depend on the curve, up
to errors that tend to zero for a large field. -/
theorem exists_pathMean_le_of_curve : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ (p q : ℕ) (K : ℝ), ∃ K' : ℝ,
    ∀ {d : ℝ} {Ω Ω' : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, IsNormalSection he u (fun _ => v) Ω σ P B →
      IsRetraction e σ d foot R → (∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
        ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) →
      (∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω) →
      Ω' ⊆ Ω →
      (∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω' → q ∈ Ω') →
      ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (φ : ℝ → Y → ℍ[ℝ]) (θ : ℝ → ℝ) (δ : ℝ) (g : Fin p → ℝ → Y → ℍ[ℝ])
        (h : Fin q → ℝ → Y → ℍ[ℝ]) (X : Matrix (Fin q) (Fin p) ℝ), ρ₀ ≤ ρ →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω, ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) → ContDiff ℝ ∞ θ →
        (∀ t, θ t ∈ Set.Icc 0 1) → (∀ t, |deriv θ t| ≤ K) → |δ| ≤ K → (∀ j i, |X j i| ≤ K) →
        (∀ w ∈ Set.range g ∪ Set.range h, IsTestField Ω w ∧
          (∀ t y i, ‖w t y‖ ≤ K ∧ ‖pathDeriv e w t y (unit i)‖ ≤ K) ∧
          ∃ a, ∀ t y, w t y ≠ 0 → t ∈ Set.Icc a (a + K)) →
        IsBorderedSolvable he u (fun _ => v) σ P B d foot Ω' Ω θ δ g h X K →
        ∀ (U : ℝ → Y → SpinorPair) (x : Fin q → ℝ), IsTestField Ω' U →
          let A₀ := vortexForm he u (fun _ => v) f ρ P σ
          let φ₀ := vortexSpinor κ f ρ σ B
          pathMean e U + ‖x‖ ≤ K' * (pathMean e (fun t y =>
              deformedHessian he u (fun _ => v) (-1) A₀ φ₀ θ (c * δ) U t y +
                ∑ j, x j • borderField (2 * κ * ρ ^ 2) φ (h j) t y) +
            ‖fun i => ∫ p : ℝ × Y, ⟪U p.1 p.2, borderField (2 * κ * ρ ^ 2) φ (g i) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) + c' * X.vecMul x i‖) +
            C / ρ * (pathMean e U + pathMean e (pathHessian he u (-1) A₀ φ₀ U) + ‖x‖) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  have hc₁ : 0 < ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2 :=
    integral_norm_modeValue_sq_pos hf hκ (.inl one_ne_zero)
  have hc₂ : 0 < ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 0 1‖ ^ 2 :=
    integral_norm_modeValue_sq_pos hf hκ (.inr one_ne_zero)
  have hc₃ : 0 < κ * ∫ z : ℂ, (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2 := by
    have h1 := integral_norm_modeValue_sq_pos hf hκ (a := 1) (b := 0) (.inl one_ne_zero)
    have h2 (z : ℂ) : ‖modeValue κ f 1 ‖z‖ 1 0‖ ^ 2 =
        κ / 2 * (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2 := by
      rw [norm_modeValue_sq, norm_one, norm_zero, mul_pow √(κ / 2), Real.sq_sqrt (by positivity)]
      simp
    simp only [h2, integral_const_mul] at h1
    linarith
  have h1 := @exists_abs_integral_deformedHessian_sub_le Y _ _ _ _ _ _ _ e he u hu hu0 v hv hv1 κ f
  have h2 := fun {d} => @exists_abs_integral_borderField_sub_le Y _ _ _ _ _ _ _ e he u hu hu0 v hv
    hv1 κ d f
  have h3 := fun {d Ω σ P B foot R} => @exists_pathMean_mode_le κ f Y _ _ _ _ e he u (fun _ => v) d
    Ω σ P B foot R hn hn1 hv' hvl
  generalize (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2) = c₁ at hc₁ h1 h3
  generalize (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 0 1‖ ^ 2) = c₂ at hc₂ h1
  generalize κ * (∫ z : ℂ, (1 - (‖z‖ * Real.exp (f ‖z‖)) ^ 2) ^ 2) = c₃ at hc₃ h2
  refine ⟨c₁ / c₂, c₃ ^ 2 / c₁, by positivity, by positivity, fun p q K =>
    ⟨(√(2 * c₁) + c₁ / c₃) * (4 * |K| * (√(2 * c₁) / c₁ + p / c₃)), ?_⟩⟩
  intro d Ω Ω' σ P B foot R hσ hd hc hΩ hΩ' hΩ''
  obtain ⟨C₁, ρ₁, h1⟩ := h1 hf hκ hσ hd hc hΩ hΩ' hΩ'' K
  obtain ⟨C₂, ρ₂, h2⟩ := h2 hσ hd hc hΩ hf hκ K
  obtain ⟨ρ₃, h3⟩ := h3 (fun _ => hv1) hσ hd hc hf hκ
  obtain ⟨K₀, -, h4⟩ := exists_abs_integral_spread_sub_le hn hn1 hv' hvl (fun _ => hv1) hσ hd hc
  refine ⟨(√(2 * c₁) + c₁ / c₃) * (4 * |K| * (1 / c₁ + p / c₃) *
      (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|)) + |C₁|, max (max ρ₁ ρ₂) (max ρ₃ (max 1
    (4 * |K| * (1 / c₁ + p / c₃) * (|C₁| + q * |C₂| + |C₂| + |C₁| * |C₂|)))), ?_⟩
  intro ρ φ θ δ g h X hρ hφ hφσ hθ hθ1 hθK hδ hX hgh hB U x hU
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃, hρ1, hρC⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨ξ, hξ, hξΩ', hξc, hR, h5⟩ := h1 ρ θ δ U hρ₁ hθ hθ1 hθK hδ hU
  have hξΩ : IsTestField Ω (spread σ d foot ξ) := ⟨hξΩ'.1, hξΩ'.2.1, hξΩ'.2.2.trans hΩ'⟩
  obtain ⟨η, w, w', s, hη, hηΩ, hηv, hw, hw', hww', hsK, hN⟩ := hB ξ
    (fun j => c₃ / c₁ * x j) hξ hξΩ' hξc
  -- the fields
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) (v := fun _ => v) hf hρ0 hn hn1
    hv' (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hm := isTestField_mode (κ := κ) (v := fun _ => v) hf hρ0 hn hn1 hv' (fun _ => hv1)
    hσ.contMDiff hσ.imQ_mul
      (isTestField_normalField (he := he) (u := u) (v := fun _ => v) hn hv' hηΩ)
  have hc' := isTestField_comode (κ := κ) (v := fun _ => v) hf hρ0 hn hn1 hv' (fun _ => hv1)
    hσ.contMDiff hσ.imQ_mul hξΩ
  have hg (i : Fin p) := hgh (g i) (.inl ⟨i, rfl⟩)
  have hh (j : Fin q) := hgh (h j) (.inr ⟨j, rfl⟩)
  have hg' (i : Fin p) := h2 ρ φ (g i) ξ hρ₂ hφ.continuous hφσ (hg i).1 (hg i).2.1 (hg i).2.2 hξ hξΩ
  have hh' (j : Fin q) := h2 ρ φ (h j) η hρ₂ hφ.continuous hφσ (hh j).1 (hh j).2.1 (hh j).2.2 hη hηΩ
  exact pathMean_add_norm_le (he := he)
    (isCompactPath_deformedHessian (he := he) hu hu0 hv hv1 hA₀ hφ₀ hθ.continuous hU)
    hm.isCompactPath hU.isCompactPath hc'.isCompactPath
    (fun i => isCompactPath_borderField hφ.continuous (hg i).1 _)
    (fun j => isCompactPath_borderField hφ.continuous (hh j).1 _) hc₁ hc₃ hρ0
    (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) (h4 ξ hξ hξΩ).1 (h4 η hη hηΩ).1
    (curveIntegral_norm_sq_le hu hu0 hv hv1 hσ hd hc hη hηΩ hw hw' hww') hρC hR
    (h5 η w w' hη hηΩ hηv hw hw' hww') ((h3 ρ ξ hρ₃ hξ hξΩ).2 hξc) ((h3 ρ η hρ₃ hη hηΩ).1 hηv)
    (fun i => ⟨(hg' i).1, (hg' i).2.2 hξc⟩) (fun j => (hh' j).2.1 hηv) hsK hN

end SeibergWitten.VortexSurface
