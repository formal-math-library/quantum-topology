/-
Finitely many coupled pairs of equations on Hilbert spaces.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finitely many coupled pairs of equations

Each of finitely many pairs of equations on Hilbert spaces is coupled by linear maps and a cut-off
function, as in `SeibergWitten.VortexSurface.exists_coupled_bound`. There may be further terms
between the pairs. If the factor of the coupling is large in comparison with these terms, then all
the equations together are bounded below.

## Main result

* `SeibergWitten.VortexSurface.exists_coupled_sum_bound`
-/

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

/-- Two equations on Hilbert spaces: the first one has the values `ℓ` at `V` for the pairs `(V, ℓ)`
in `𝒱`, the second one the values `δ` at `a` for the pairs `(a, δ)` in `𝒜`. The maps `F` and `F'`
carry the second equation to the first one, up to terms `b` and small errors. The map `χ` is a
cut-off function, and `P` is one where `χ` is zero. The numbers `N`, `B`, `C₀`, `C` are bounds, and
`ε₁`, `s`, `ε` are small. The number `v` is the size of `V` where functions are cut off: it is
bounded by the first equation at a small scale `r` and by the size of `V` where `χ` is one. -/
structure IsCoupling {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (N B ε₁ C₀ s r ε C : ℝ) (𝒱 : Set (H × H)) (𝒜 : Set (H' × H')) (F F' : H' →L[ℝ] H)
    (χ P : H' →L[ℝ] H') : Prop where
  inner_cut (x y : H') : ⟪χ x, y⟫ = ⟪x, χ y⟫
  norm_cut_sq_le (x : H') : ‖χ x‖ ^ 2 ≤ ⟪χ x, x⟫
  rest_cut (x : H') : P (χ x) = 0
  norm_rest_le (x : H') : ‖P x‖ ≤ ‖x‖
  norm_apply_le (x : H') : ‖F x‖ ≤ C * ‖x‖ ∧ ‖F' x‖ ≤ C * ‖x‖
  norm_sq_le {a δ : H'} (h : (a, δ) ∈ 𝒜) :
    ‖F (χ a)‖ ^ 2 ≤ ⟪F (χ a), F a⟫ + ε * (‖a‖ + ‖δ‖) ^ 2
  norm_le {a δ : H'} (h : (a, δ) ∈ 𝒜) : ‖χ a‖ ≤ N * ‖F (χ a)‖ + ε * (‖a‖ + ‖δ‖) ∧
    ‖a - χ a‖ ≤ ε₁ * (‖a‖ + ‖δ‖)
  exists_abs_sub_le {a δ : H'} (h : (a, δ) ∈ 𝒜) : ∃ b, χ b = b ∧ ‖b‖ ≤ ‖δ‖ / 4 + B * ‖a‖ ∧
    ∀ {V ℓ : H}, (V, ℓ) ∈ 𝒱 → ∃ v : ℝ, 0 ≤ v ∧ v ≤ ‖V‖ ∧
      v ≤ C₀ * (r * ‖ℓ‖ + ‖χ (adjoint F' V)‖) + ε * (‖V‖ + ‖ℓ‖) ∧
      |⟪ℓ, F a⟫ - ⟪V, F' (δ + b)⟫| ≤
        (s * v + ε * (‖V‖ + ‖ℓ‖)) * (‖a‖ + ‖δ‖) + C * ((‖V‖ + ‖ℓ‖) * ‖P δ‖)

/-- The terms between the pairs are small in comparison with the coupling. -/
private theorem terms_le {N B c κ θ M σ K s p q P R T A D G X v : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) (hσ : σ ≤ 1 / 2) (hBσ : B * σ ≤ 2 * θ)
    (hs : 0 ≤ s) (hsK : s * K ≤ θ) (hκ0 : 0 ≤ κ) (hκ : (1 + N) * (1 + B) * (1 + c) ≤ θ * κ)
    (hκM : κ ≤ M) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ P) (hq : q ≤ P) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hz : 0 ≤ A + D) (hX : X ≤ c * P + T) (hG : G ≤ c * (N * P + T))
    (hA : A ≤ N * p + σ * (A + D)) (hD : D ≤ R + κ * q + G) (hv : v ≤ K * (P + R + T)) :
    A + D ≤ 2 * (R + 2 * (κ * P) + c * T) ∧ X * p + q * (G + (D / 4 + B * A)) + s * v * (A + D) ≤
      κ * q ^ 2 / 4 + 17 * (θ * κ * P ^ 2) +
        ((3 + 3 * c + M) ^ 2 + (3 + 3 * c + M)) * (R + T) ^ 2 := by
  have hP : 0 ≤ P := hp0.trans hp
  have hM : 0 ≤ M := hκ0.trans hκM
  obtain ⟨z, hz'⟩ : ∃ z, z = A + D := ⟨_, rfl⟩
  rw [← hz'] at hz hA ⊢
  have a1 : 0 ≤ N * B := by positivity
  have a2 : 0 ≤ N * c := by positivity
  have a3 : 0 ≤ B * c := by positivity
  have a4 : 0 ≤ N * B * c := by positivity
  have a5 : θ * κ ≤ κ / 4 := by
    have := mul_le_mul_of_nonneg_right hθ1 hκ0
    linarith
  -- the size of the second pair
  have b1 : z ≤ 2 * (R + 2 * (κ * P) + c * T) := by
    have k1 : N * p ≤ N * P := by gcongr
    have k2 : κ * q ≤ κ * P := by gcongr
    have k3 : σ * z ≤ 1 / 2 * z := by gcongr
    have k4 : (N + N * c) * P ≤ κ * P := by
      gcongr
      linarith
    linarith
  refine ⟨b1, ?_⟩
  -- the products
  have c1 : X * p ≤ (c * P + T) * P := by
    refine (mul_le_mul_of_nonneg_right hX hp0).trans ?_
    gcongr
  have c2 : q * G ≤ P * (c * (N * P + T)) := by
    refine (mul_le_mul_of_nonneg_left hG hq0).trans ?_
    gcongr
  have c3 : q * D ≤ P * R + κ * q ^ 2 + P * (c * (N * P + T)) := by
    have k1 := mul_le_mul_of_nonneg_left hD hq0
    have k2 : q * R ≤ P * R := by gcongr
    linarith
  have c4 : q * (B * A) ≤ B * N * P ^ 2 + 2 * θ * (P * z) := by
    have k1 : B * A ≤ B * N * P + 2 * θ * z := by
      have l1 := mul_le_mul_of_nonneg_left hA hB
      have l2 := mul_le_mul_of_nonneg_right hBσ hz
      have l3 : B * N * p ≤ B * N * P := by gcongr
      linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hq0
    have k3 : q * (B * N * P + 2 * θ * z) ≤ P * (B * N * P + 2 * θ * z) := by gcongr
    linarith
  have c5 : s * v * z ≤ θ * ((P + R + T) * z) := by
    have k1 := mul_le_mul_of_nonneg_left hv hs
    have k2 : s * K * (P + R + T) ≤ θ * (P + R + T) := by gcongr
    have k3 := mul_le_mul_of_nonneg_right (k1.trans ((mul_assoc _ _ _).symm.trans_le k2)) hz
    linarith
  obtain ⟨U, hU⟩ : ∃ U, U = R + T := ⟨_, rfl⟩
  rw [add_assoc, ← hU] at c5
  rw [← hU]
  have hU0 : 0 ≤ U := hU ▸ add_nonneg hR hT
  have hRU : R ≤ U := by linarith
  have hTU : T ≤ U := by linarith
  have c6 : (3 * (θ * P) + θ * U) * z ≤
      (3 * (θ * P) + θ * U) * (2 * (R + 2 * (κ * P) + c * T)) := by gcongr
  have d1 : P * T ≤ P * U := by gcongr
  have d2 : P * R ≤ P * U := by gcongr
  have d3 : c * (P * T) ≤ c * (P * U) := by gcongr
  have d4 : θ * (P * R) ≤ 1 / 4 * (P * U) := by gcongr
  have d5 : θ * (c * (P * T)) ≤ 1 / 4 * (c * (P * U)) := by gcongr
  have d6 : θ * (U * R) ≤ 1 / 4 * (U * U) := by gcongr
  have d7 : θ * (c * (U * T)) ≤ 1 / 4 * (c * (U * U)) := by gcongr
  have d8 : θ * κ * (P * U) ≤ M / 4 * (P * U) := by
    gcongr
    linarith
  have d9 : 1 * P ^ 2 ≤ θ * κ * P ^ 2 := by
    gcongr
    linarith
  have d10 : (c + 5 / 4 * (N * c) + B * N) * P ^ 2 ≤ 5 / 4 * (θ * κ) * P ^ 2 := by
    gcongr
    linarith
  have d11 := two_mul_le_add_sq P ((3 + 3 * c + M) * U)
  have d12 : 0 ≤ P * U := by positivity
  have d13 : 0 ≤ c * (P * U) := by positivity
  have d14 : 0 ≤ c * (U * U) := by positivity
  have d15 : 0 ≤ M * (U * U) := by positivity
  have d16 : 0 ≤ U * U := by positivity
  have d17 : 0 ≤ P ^ 2 := by positivity
  have d18 : 0 ≤ M * (P * U) := by positivity
  have d19 : 0 ≤ ((3 + 3 * c + M) * U) ^ 2 := by positivity
  linarith

/-- A number is bounded by a quadratic inequality. -/
private theorem exists_le_mul {k k' t : ℝ} (hk : 0 ≤ k) (hk' : 0 ≤ k') (ht : 0 < t) :
    ∃ ε > 0, ε ≤ t ∧ ∀ C C', 0 ≤ C → 0 ≤ C' → ∃ B, 0 ≤ B ∧ ∀ {R P W : ℝ}, 0 ≤ R → 0 ≤ W →
      W ≤ C * R + k * (P + ε * W) → P ^ 2 ≤ C' * (R * W + R ^ 2) + k' * (ε * W ^ 2) →
      W ≤ B * R := by
  obtain ⟨ε, hε, h⟩ := exists_pos_mul_lt (lt_min ht one_pos) (4 * k + 8 * (k ^ 2 * k') + 1)
  have h1 : 0 ≤ k * ε := by positivity
  have h2 : 0 ≤ k ^ 2 * k' * ε := by positivity
  have h3 := h.trans_le (min_le_left t 1)
  have h4 := h.trans_le (min_le_right t 1)
  refine ⟨ε, hε, by linarith, fun C C' hC hC' => ?_⟩
  refine ⟨8 * C ^ 2 + 16 * (k ^ 2 * C') + 1, by positivity, fun {R P W} hR hW hP hP2 => ?_⟩
  by_contra! hn
  have a1 : 0 ≤ C ^ 2 * R := by positivity
  have a2 : 0 ≤ k ^ 2 * C' * R := by positivity
  have a3 : R ≤ W := by linarith
  have a4 : 0 < W := by linarith
  -- the square of `W`
  have b1 : 3 / 4 * W ≤ C * R + k * P := by
    have := mul_le_mul_of_nonneg_right (by linarith : k * ε ≤ 1 / 4) hW
    linarith
  have b2 : (3 / 4 * W) ^ 2 ≤ (C * R + k * P) ^ 2 := by gcongr
  have b3 := two_mul_le_add_sq (C * R) (k * P)
  have b4 := mul_le_mul_of_nonneg_left hP2 (sq_nonneg k)
  have b5 := mul_le_mul_of_nonneg_right (by linarith : k ^ 2 * k' * ε ≤ 1 / 8) (sq_nonneg W)
  have b6 := mul_le_mul_of_nonneg_left a3 a1
  have b7 := mul_le_mul_of_nonneg_left a3 a2
  have b8 := mul_lt_mul_of_pos_right hn a4
  have b9 : 0 ≤ R * W := by positivity
  linarith [mul_nonneg a1 hW, mul_nonneg a2 hW]

/-- The coupling bounds the terms of a pair of equations. -/
private theorem IsCoupling.exists_mul_le {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {N B ε₁ C₀ s r ε C κ : ℝ} {𝒱 : Set (H × H)} {𝒜 : Set (H' × H')}
    {F F' : H' →L[ℝ] H} {χ P : H' →L[ℝ] H'} (h : IsCoupling N B ε₁ C₀ s r ε C 𝒱 𝒜 F F' χ P)
    (hκ : 0 ≤ κ) {V ℓ X : H} {a δ g : H'} (hV : (V, ℓ) ∈ 𝒱) (ha : (a, δ) ∈ 𝒜) (hg : χ g = g) :
    ∃ v, 0 ≤ v ∧ v ≤ C₀ * (r * ‖ℓ‖ + ‖χ (adjoint F' V)‖) + ε * (‖V‖ + ‖ℓ‖) ∧
      κ * (‖F (χ a)‖ ^ 2 + ‖χ (adjoint F' V)‖ ^ 2) ≤
        |C| * (‖ℓ + κ • F (χ a) + X‖ * ‖a‖ +
          ‖δ - κ • χ (adjoint F' V) + g‖ * (‖V‖ + (‖V‖ + ‖ℓ‖))) + |⟪X, F a⟫| +
        ‖χ (adjoint F' V)‖ * (‖g‖ + (‖δ‖ / 4 + B * ‖a‖)) +
        (s * v + ε * (‖V‖ + ‖ℓ‖)) * (‖a‖ + ‖δ‖) + κ * (ε * (‖a‖ + ‖δ‖) ^ 2) := by
  obtain ⟨b, hb, hb1, hb2⟩ := h.exists_abs_sub_le ha
  obtain ⟨v, hv0, -, hv1, hv2⟩ := hb2 hV
  refine ⟨v, hv0, hv1, ?_⟩
  have hC (x : ℝ) (hx : 0 ≤ x) : C * x ≤ |C| * x := by
    gcongr
    exact le_abs_self C
  have hy : ‖adjoint F' V‖ ≤ |C| * ‖V‖ := by
    refine (le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact F'.opNorm_le_bound (abs_nonneg C) fun x =>
      ((h.norm_apply_le x).2).trans (hC _ (norm_nonneg x))
  rw [← adjoint_inner_left F'] at hv2
  obtain ⟨y, hy'⟩ : ∃ y, y = adjoint F' V := ⟨_, rfl⟩
  rw [← hy'] at hy hv2 ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ℓ + κ • F (χ a) + X := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = δ - κ • χ y + g := ⟨_, rfl⟩
  rw [← hρ, ← hσ]
  have k1 : ⟪ρ, F a⟫ = ⟪ℓ, F a⟫ + κ * ⟪F (χ a), F a⟫ + ⟪X, F a⟫ := by
    rw [hρ, inner_add_left, inner_add_left, real_inner_smul_left]
  have k2 : ⟪y, σ⟫ = ⟪y, δ⟫ - κ * ⟪χ y, y⟫ + ⟪χ y, g⟫ := by
    rw [hσ, inner_add_right, inner_sub_right, real_inner_smul_right, ← h.inner_cut, h.inner_cut y g,
      hg]
  have k3 : ⟪y, δ + b⟫ = ⟪y, δ⟫ + ⟪χ y, b⟫ := by rw [inner_add_right, h.inner_cut y b, hb]
  have k4 : ‖P δ‖ ≤ ‖σ‖ := by
    have k : P δ = P σ := by
      rw [hσ, ← hg, map_add, map_sub, map_smul, h.rest_cut, h.rest_cut, smul_zero, sub_zero,
        add_zero]
    rw [k]
    exact h.norm_rest_le σ
  have k5 : |⟪ρ, F a⟫| ≤ |C| * (‖ρ‖ * ‖a‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have k := mul_le_mul_of_nonneg_left
      (((h.norm_apply_le a).1).trans (hC _ (norm_nonneg a))) (norm_nonneg ρ)
    linarith
  have k6 : |⟪y, σ⟫| ≤ |C| * (‖σ‖ * ‖V‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have k := mul_le_mul_of_nonneg_right hy (norm_nonneg σ)
    linarith
  have k7 : C * ((‖V‖ + ‖ℓ‖) * ‖P δ‖) ≤ |C| * (‖σ‖ * (‖V‖ + ‖ℓ‖)) := by
    refine (hC _ (by positivity)).trans ?_
    rw [mul_comm (‖V‖ + ‖ℓ‖)]
    gcongr
  have k8 : -(‖χ y‖ * (‖δ‖ / 4 + B * ‖a‖)) ≤ ⟪χ y, b⟫ := by
    refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
    gcongr
  have k9 := real_inner_le_norm (χ y) g
  have k10 := mul_le_mul_of_nonneg_left (add_le_add (h.norm_sq_le ha) (h.norm_cut_sq_le y)) hκ
  have k11 := le_of_abs_le k5
  have k12 := neg_le_of_abs_le k6
  have k13 := neg_le_of_abs_le hv2
  have k14 := neg_le_of_abs_le (le_refl |⟪X, F a⟫|)
  linarith

/-- A pair of equations is bounded by the right-hand sides and by the sizes `S` and `W` of all
pairs. -/
private theorem IsCoupling.le_and_le {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] {N B ε₁ C₀ s r ε C κ θ c K M M₁ : ℝ} {𝒱 : Set (H × H)} {𝒜 : Set (H' × H')}
    {F F' : H' →L[ℝ] H} {χ P : H' →L[ℝ] H'} (h : IsCoupling N B ε₁ C₀ s r ε C 𝒱 𝒜 F F' χ P)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) (hε : 0 ≤ ε) (hε1 : ε ≤ ε₁)
    (hε2 : ε ≤ 1) (hε₁ : (1 + B) * ε₁ ≤ θ) (hs : 0 ≤ s)
    (hs1 : s * (2 * (|C₀| * M₁) + |C₀| + 1) ≤ θ) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hκ : (1 + N) * (1 + B) * (1 + c) ≤ θ * κ) (hκ0 : 0 ≤ κ) (hκM : κ ≤ M) (hr : 0 ≤ r)
    (hrκ : r * κ ≤ M₁) {V ℓ X : H} {a δ g : H'} (hV : (V, ℓ) ∈ 𝒱) (ha : (a, δ) ∈ 𝒜) {S R W : ℝ}
    (hS : ‖F (χ a)‖ + ‖χ (adjoint F' V)‖ ≤ S)
    (hR : ‖ℓ + κ • F (χ a) + X‖ + ‖δ - κ • χ (adjoint F' V) + g‖ ≤ R)
    (hW : ‖V‖ + ‖ℓ‖ + ‖a‖ + ‖δ‖ ≤ W) (hX : ‖X‖ ≤ c * S + ε * W)
    (hXF : |⟪X, F a⟫| ≤ ‖X‖ * ‖F (χ a)‖ + ε * W ^ 2) (hg : χ g = g)
    (hg1 : ‖g‖ ≤ c * (N * S + ε * W))
    (hV1 : ‖V‖ ≤ C * ‖ℓ + κ • F (χ a) + X‖ + K * (κ * ‖F (χ a)‖ + ‖X‖) + ε * W) :
    κ * (‖F (χ a)‖ ^ 2 + ‖χ (adjoint F' V)‖ ^ 2) ≤ κ * ‖χ (adjoint F' V)‖ ^ 2 / 4 +
      17 * (θ * κ * S ^ 2) +
      (2 * |C| + 2 * ((3 + 3 * c + M) ^ 2 + (3 + 3 * c + M))) * (R * W + R ^ 2) +
      (2 + M + 2 * ((3 + 3 * c + M) ^ 2 + (3 + 3 * c + M))) * (ε * W ^ 2) ∧
    ‖V‖ + ‖ℓ‖ + ‖a‖ + ‖δ‖ ≤
      (|C| + 3) * R + ((K + 1) * (M + c + 1) + 1 + 4 * M + 2 * c) * (S + ε * W) := by
  obtain ⟨v, hv0, hv1, hv2⟩ := h.exists_mul_le (X := X) hκ0 hV ha hg
  have a1 : ‖χ a‖ ≤ N * ‖F (χ a)‖ + ε * (‖a‖ + ‖δ‖) := (h.norm_le ha).1
  have a2 : ‖a - χ a‖ ≤ ε₁ * (‖a‖ + ‖δ‖) := (h.norm_le ha).2
  have a3 : ‖a‖ ≤ ‖χ a‖ + ‖a - χ a‖ := norm_le_norm_add_norm_sub' a (χ a)
  have a4 : ‖ℓ‖ ≤ ‖ℓ + κ • F (χ a) + X‖ + κ * ‖F (χ a)‖ + ‖X‖ := by
    have k : ℓ = ℓ + κ • F (χ a) + X - κ • F (χ a) - X := by abel
    calc ‖ℓ‖ = ‖ℓ + κ • F (χ a) + X - κ • F (χ a) - X‖ := by rw [← k]
      _ ≤ ‖ℓ + κ • F (χ a) + X‖ + ‖κ • F (χ a)‖ + ‖X‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hκ0]
  have a5 : ‖δ‖ ≤ ‖δ - κ • χ (adjoint F' V) + g‖ + κ * ‖χ (adjoint F' V)‖ + ‖g‖ := by
    have k : δ = δ - κ • χ (adjoint F' V) + g + κ • χ (adjoint F' V) - g := by abel
    calc ‖δ‖ = ‖δ - κ • χ (adjoint F' V) + g + κ • χ (adjoint F' V) - g‖ := by rw [← k]
      _ ≤ ‖δ - κ • χ (adjoint F' V) + g‖ + ‖κ • χ (adjoint F' V)‖ + ‖g‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hκ0]
  have p0 := norm_nonneg (F (χ a))
  have q0 := norm_nonneg (χ (adjoint F' V))
  have ρ0 := norm_nonneg (ℓ + κ • F (χ a) + X)
  have σ0 := norm_nonneg (δ - κ • χ (adjoint F' V) + g)
  have A0 := norm_nonneg a
  have D0 := norm_nonneg δ
  have V0 := norm_nonneg V
  have L0 := norm_nonneg ℓ
  generalize ‖ℓ + κ • F (χ a) + X‖ = ρ at *
  generalize ‖δ - κ • χ (adjoint F' V) + g‖ = σ at *
  generalize ‖F (χ a)‖ = p at *
  generalize ‖χ (adjoint F' V)‖ = q at *
  generalize |⟪X, F a⟫| = y at *
  generalize ‖X‖ = x at *
  generalize ‖V‖ = V' at *
  generalize ‖ℓ‖ = L at *
  generalize ‖a‖ = A at *
  generalize ‖δ‖ = D at *
  have S0 : 0 ≤ S := by linarith
  have R0 : 0 ≤ R := by linarith
  have W0 : 0 ≤ W := by linarith
  have T0 : 0 ≤ ε * W := by positivity
  -- the coupling is large
  have b1 : 0 ≤ N * (1 + B) * (1 + c) := by positivity
  have b2 : 0 ≤ B * (1 + c) := by positivity
  have b3 : θ * κ ≤ 1 / 4 * κ := by gcongr
  have b4 : r * (1 + c) ≤ r * κ := by
    gcongr
    linarith
  have b5 : 0 ≤ r * c := by positivity
  have M0 : 0 ≤ M := hκ0.trans hκM
  have M1 : 0 ≤ M₁ := by linarith
  have b6 : 0 ≤ B * ε₁ := mul_nonneg hB (hε.trans hε1)
  have b7 : B * ε ≤ B * ε₁ := by gcongr
  -- the size of `v`
  have c1 : r * L ≤ M₁ * (2 * S + R + ε * W) := by
    have k1 : r * L ≤ r * (ρ + κ * p + x) := by gcongr
    have k2 : r * ρ ≤ M₁ * R := by
      gcongr <;> linarith
    have k3 : r * κ * p ≤ M₁ * S := by
      gcongr
      linarith
    have k4 : r * x ≤ r * (c * S + ε * W) := by gcongr
    have k5 : r * c * S ≤ M₁ * S := by
      gcongr
      linarith
    have k6 : r * (ε * W) ≤ M₁ * (ε * W) := by
      gcongr
      linarith
    linarith
  have c2 : v ≤ (2 * (|C₀| * M₁) + |C₀| + 1) * (S + R + ε * W) := by
    have k1 : C₀ * (r * L + q) ≤ |C₀| * (M₁ * (2 * S + R + ε * W) + S) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans ?_
      gcongr
      linarith
    have k2 : ε * (V' + L) ≤ ε * W := by
      gcongr
      linarith
    have k3 : 0 ≤ |C₀| * M₁ * R := by positivity
    have k4 : 0 ≤ |C₀| * M₁ * (ε * W) := by positivity
    have k5 : 0 ≤ |C₀| * R := by positivity
    have k6 : 0 ≤ |C₀| * (ε * W) := by positivity
    linarith
  obtain ⟨d1, d2⟩ := terms_le (p := p) (q := q) (σ := ε + ε₁) (A := A) (D := D) hN hB hc hθ hθ1
    (by linarith) (by linarith) hs hs1 hκ0 hκ hκM p0 q0 (by linarith) (by linarith) R0 T0
    (by positivity) hX hg1 (by linarith) (by linarith) c2
  constructor
  · have e1 : ρ * A + σ * (V' + (V' + L)) ≤ 2 * (R * W) := by
      have k1 : ρ * A ≤ ρ * (2 * W) := by
        gcongr
        linarith
      have k2 : σ * (V' + (V' + L)) ≤ σ * (2 * W) := by
        gcongr
        linarith
      have k3 : (ρ + σ) * (2 * W) ≤ R * (2 * W) := by gcongr
      linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (abs_nonneg C)
    have e3 : ε * (V' + L) * (A + D) ≤ ε * W * W := by
      gcongr <;> linarith
    have e4 : κ * (ε * (A + D) ^ 2) ≤ M * (ε * W ^ 2) := by
      gcongr
      linarith
    have e5 : (R + ε * W) ^ 2 ≤ 2 * (R * W + R ^ 2 + ε * W ^ 2) := by
      have k1 := two_mul_le_add_sq R (ε * W)
      have k2 : ε * (ε * W ^ 2) ≤ 1 * (ε * W ^ 2) := by gcongr
      have k3 : 0 ≤ R * W := by positivity
      linarith
    have e6 := mul_le_mul_of_nonneg_left e5
      (by positivity : 0 ≤ (3 + 3 * c + M) ^ 2 + (3 + 3 * c + M))
    have e7 : 0 ≤ |C| * R ^ 2 := by positivity
    linarith
  · have e1 : C * ρ ≤ |C| * R := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) ρ0).trans ?_
      gcongr
      linarith
    have e2 : κ * p ≤ M * S := by
      gcongr
      linarith
    have e3 : K * (κ * p + x) ≤ K * (M * S + (c * S + ε * W)) := by gcongr
    have e4 : κ * S ≤ M * S := by gcongr
    have e5 : 0 ≤ K * S := by positivity
    have e6 : 0 ≤ (K + 1) * M * (ε * W) := by positivity
    have e7 : 0 ≤ (K + 1) * c * (ε * W) := by positivity
    have e8 : 0 ≤ M * (ε * W) := by positivity
    have e9 : 0 ≤ c * S := by positivity
    linarith

/-- **Finitely many coupled pairs of equations are bounded below**, also with terms `X` and `g`
between them, if the factor `κ` of the coupling is large in comparison with these terms. -/
theorem exists_coupled_sum_bound (ι : Type*) [Fintype ι] {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ M₀ ε₁ : ℝ, 0 < M₀ ∧ 0 < ε₁ ∧ ∀ C₀ M₁ : ℝ, ∃ s > 0, ∀ c K M : ℝ, 0 ≤ c → 0 ≤ K → ∃ ε > 0,
      ∀ C : ℝ, ∃ ε₂ > 0, ∃ C', 0 ≤ C' ∧ ∀ {H H' : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
        [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
        [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace ℝ (H' i)]
        [∀ i, CompleteSpace (H' i)] {𝒱 : ∀ i, Set (H i × H i)} {𝒜 : ∀ i, Set (H' i × H' i)}
        {F F' : ∀ i, H' i →L[ℝ] H i} {χ P : ∀ i, H' i →L[ℝ] H' i} {κ r : ℝ},
        M₀ * (1 + c) ≤ κ → κ ≤ M → 0 ≤ r → r * κ ≤ M₁ →
        (∀ i, IsCoupling N B ε₁ C₀ s r ε C (𝒱 i) (𝒜 i) (F i) (F' i) (χ i) (P i)) →
        ∀ {V ℓ X e e₂ : ∀ i, H i} {a δ g e₁ : ∀ i, H' i}, (∀ i, (V i, ℓ i) ∈ 𝒱 i) →
        (∀ i, (a i, δ i) ∈ 𝒜 i) →
        let W := ∑ i, (‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖)
        -- the terms between the pairs
        (∀ i, ‖X i‖ ≤ c * ∑ j, ‖χ j (adjoint (F' j) (V j))‖ + ε * W) →
        (∀ i, |⟪X i, F i (a i)⟫| ≤ ‖X i‖ * ‖F i (χ i (a i))‖ + ε * W ^ 2) →
        (∀ i, χ i (g i) = g i ∧ ‖g i‖ ≤ c * ∑ j, ‖χ j (a j)‖) →
        -- the first equation with the terms as right-hand sides
        (∀ i, ‖V i‖ ≤ C * ‖ℓ i + κ • F i (χ i (a i)) + X i‖ +
          K * (κ * ‖F i (χ i (a i))‖ + ‖X i‖) + ε * W) →
        (∀ i, ‖e i‖ ≤ ε₂ * W ∧ ‖e₁ i‖ ≤ ε₂ * W ∧ ‖e₂ i‖ ≤ ε₂ * W) →
        W ≤ C' * ∑ i, (‖ℓ i + e i + κ • (F i (χ i (a i)) + e₂ i) + X i‖ +
          ‖δ i - κ • (χ i (adjoint (F' i) (V i)) + e₁ i) + g i‖) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  obtain ⟨θ, hθ, hθ1⟩ := exists_pos_mul_lt one_pos (136 * n ^ 2 + 4)
  have hθ2 : 0 ≤ n ^ 2 * θ := by positivity
  obtain ⟨ε₁, hε₁, hε₁1⟩ := exists_pos_mul_lt hθ (1 + B)
  refine ⟨(1 + N) * (1 + B) / θ, ε₁, by positivity, hε₁, fun C₀ M₁ => ?_⟩
  obtain ⟨s, hs, hs1⟩ := exists_pos_mul_lt hθ (2 * (|C₀| * |M₁|) + |C₀| + 1)
  refine ⟨s, hs, fun c K M hc hK => ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (3 + 3 * c + |M|) ^ 2 + (3 + 3 * c + |M|) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJ ▸ by positivity
  obtain ⟨ε, hε, hε1, H1⟩ := exists_le_mul
    (k := n * ((K + 1) * (|M| + c + 1) + 1 + 4 * |M| + 2 * c))
    (k' := 4 * n ^ 2 * (2 + |M| + 2 * J)) (by positivity) (by positivity) (lt_min hε₁ one_pos)
  refine ⟨ε, hε, fun C => ?_⟩
  obtain ⟨C', hC', H2⟩ := H1 (n * (|C| + 3)) (4 * n ^ 2 * (2 * |C| + 2 * J)) (by positivity)
    (by positivity)
  obtain ⟨ε₂, hε₂, hε₂1⟩ := exists_pos_mul_lt (half_pos one_pos) (C' * (n * (1 + 2 * |M|)))
  refine ⟨ε₂, hε₂, 2 * C', by positivity, ?_⟩
  intro H H' _ _ _ _ _ _ 𝒱 𝒜 F F' χ P κ r hκ hκM hr hrκ h V ℓ X e e₂ a δ g e₁ hV ha W hX hXF hg
    hV1 he
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => by positivity
  have hκ1 : (1 + N) * (1 + B) * (1 + c) ≤ θ * κ := by
    have k := mul_le_mul_of_nonneg_left hκ hθ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hθ.ne'] at k
  have hκ2 : 1 ≤ κ := by
    by_contra! hn
    have k1 := mul_le_mul_of_nonneg_left hn.le hθ.le
    have k2 : 0 ≤ N * (1 + B) * (1 + c) := by positivity
    have k3 : 0 ≤ B * (1 + c) := by positivity
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, (‖F i (χ i (a i))‖ + ‖χ i (adjoint (F' i) (V i))‖) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, (‖ℓ i + κ • F i (χ i (a i)) + X i‖ +
    ‖δ i - κ • χ i (adjoint (F' i) (V i)) + g i‖) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ Finset.sum_nonneg fun i _ => by positivity
  have a1 : ∑ j, ‖χ j (adjoint (F' j) (V j))‖ ≤ S :=
    hS ▸ Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)
  have a2 : ∑ j, ‖χ j (a j)‖ ≤ N * S + ε * W := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ((h i).norm_le (ha i)).1.trans ?_
    gcongr
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · linarith [norm_nonneg (V i), norm_nonneg (ℓ i)]
  have key (i : ι) := (h i).le_and_le hN hB hθ.le (by linarith) hε.le (hε1.trans (min_le_left _ _))
    (hε1.trans (min_le_right _ _)) hε₁1.le hs.le (by linarith) hc hK hκ1 (by linarith)
    (hκM.trans (le_abs_self M)) hr (hrκ.trans (le_abs_self M₁)) (hV i) (ha i) (X := X i) (g := g i)
    (S := S) (R := R) (W := W)
    (hS ▸ Finset.single_le_sum (f := fun i => ‖F i (χ i (a i))‖ + ‖χ i (adjoint (F' i) (V i))‖)
      (fun i _ => by positivity) (Finset.mem_univ i))
    (hR ▸ Finset.single_le_sum (f := fun i => ‖ℓ i + κ • F i (χ i (a i)) + X i‖ +
      ‖δ i - κ • χ i (adjoint (F' i) (V i)) + g i‖)
      (fun i _ => by positivity) (Finset.mem_univ i))
    (Finset.single_le_sum (f := fun i => ‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖)
      (fun i _ => by positivity) (Finset.mem_univ i))
    ((hX i).trans (by gcongr)) (hXF i) (hg i).1 ((hg i).2.trans (by gcongr)) (hV1 i)
  rw [← hJ] at key
  have b1 : W ≤ C' * R := by
    refine H2 hR0 hW0 (P := S) ?_ ?_
    · have k := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖V i‖ + ‖ℓ i‖ + ‖a i‖ + ‖δ i‖) _
        fun i _ => (key i).2
      rw [nsmul_eq_mul, Finset.card_univ, ← hn] at k
      linarith
    · obtain ⟨E, hE⟩ : ∃ E, E = (2 * |C| + 2 * J) * (R * W + R ^ 2) +
        (2 + |M| + 2 * J) * (ε * W ^ 2) := ⟨_, rfl⟩
      have hE0 : 0 ≤ E := hE ▸ by positivity
      have k1 (i : ι) : (‖F i (χ i (a i))‖ + ‖χ i (adjoint (F' i) (V i))‖) ^ 2 ≤
          8 / 3 * (17 * (θ * S ^ 2) + E) := by
        have l1 : 3 / 4 * (‖F i (χ i (a i))‖ ^ 2 + ‖χ i (adjoint (F' i) (V i))‖ ^ 2) ≤
            17 * (θ * S ^ 2) + E := by
          refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hκ2)
          have m1 : 1 * E ≤ κ * E := by gcongr
          have m2 : 0 ≤ κ * ‖F i (χ i (a i))‖ ^ 2 := by positivity
          linarith [(key i).1]
        linarith [add_sq_le (a := ‖F i (χ i (a i))‖) (b := ‖χ i (adjoint (F' i) (V i))‖)]
      have k2 := Finset.sum_le_card_nsmul Finset.univ
        (fun i => (‖F i (χ i (a i))‖ + ‖χ i (adjoint (F' i) (V i))‖) ^ 2) _ fun i _ => k1 i
      have k3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => ‖F i (χ i (a i))‖ + ‖χ i (adjoint (F' i) (V i))‖)
      rw [Finset.card_univ, ← hn, ← hS] at k3
      rw [nsmul_eq_mul, Finset.card_univ, ← hn] at k2
      have k4 := mul_le_mul_of_nonneg_left k2 hn0
      have k5 := mul_le_mul_of_nonneg_right (by linarith : 136 * (n ^ 2 * θ) ≤ 1) (sq_nonneg S)
      rw [hE] at k4
      linarith
  -- the small terms
  have b2 : R ≤ ∑ i, (‖ℓ i + e i + κ • (F i (χ i (a i)) + e₂ i) + X i‖ +
      ‖δ i - κ • (χ i (adjoint (F' i) (V i)) + e₁ i) + g i‖) + n * ((1 + 2 * |M|) * (ε₂ * W)) := by
    rw [hR, hn, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨m1, m2, m3⟩ := he i
    have hκM' : κ ≤ |M| := hκM.trans (le_abs_self M)
    have hκ0 : 0 ≤ κ := by linarith
    have l1 : ‖ℓ i + κ • F i (χ i (a i)) + X i‖ ≤
        ‖ℓ i + e i + κ • (F i (χ i (a i)) + e₂ i) + X i‖ + ‖e i + κ • e₂ i‖ := by
      refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)
      rw [smul_add]
      abel
    have l2 : ‖δ i - κ • χ i (adjoint (F' i) (V i)) + g i‖ ≤
        ‖δ i - κ • (χ i (adjoint (F' i) (V i)) + e₁ i) + g i‖ + ‖κ • e₁ i‖ := by
      refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
      rw [smul_add]
      abel
    have l3 : ‖e i + κ • e₂ i‖ ≤ ε₂ * W + |M| * (ε₂ * W) := by
      refine (norm_add_le _ _).trans (add_le_add m1 ?_)
      rw [norm_smul, Real.norm_of_nonneg hκ0]
      gcongr
    have l4 : ‖κ • e₁ i‖ ≤ |M| * (ε₂ * W) := by
      rw [norm_smul, Real.norm_of_nonneg hκ0]
      gcongr
    linarith
  have b3 := mul_le_mul_of_nonneg_left b2 hC'
  have b4 := mul_le_mul_of_nonneg_right hε₂1.le hW0
  linarith

end SeibergWitten.VortexSurface
