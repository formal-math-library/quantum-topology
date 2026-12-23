/-
Two coupled equations on Hilbert spaces.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledBound
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Coupled equations on Hilbert spaces

Two equations are coupled by linear maps `F` and `F'` and a cut-off function `χ`: the first one gets
the further term `F (χ a)`, and the second one the further term `χ (F'† V)`. Where `χ` is one, the
first equation nearly determines `F'† V`. We show that the coupled equations are bounded below.

## Main definition

* `SeibergWitten.VortexSurface.IsCoupledPair`: the conditions for the equations.

## Main result

* `SeibergWitten.VortexSurface.exists_coupled_bound`
-/

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

universe u v w

/-- Two equations on Hilbert spaces, which are coupled. The first one has the value `ℓ` at `V` and
the further unknowns `c`, for the triples `(V, c, ℓ)` in `𝒱`. The second one has the value `δ` at
`a`, for the triples `(a, δ, b)` in `𝒜`. The maps `F` and `F'` carry the second equation to the
first one, up to the terms `b` and small errors. The map `χ` is a cut-off function, `P` is one where
`χ` is zero, and `Q` is zero where `χ` is not one. The numbers `N`, `B`, `K`, `C` are bounds, and
`ε₁`, `ε₀`, `ε` are small. -/
structure IsCoupledPair {H H' E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [NormedAddCommGroup E]
    (N B ε₁ K ε₀ ε C : ℝ) (𝒱 : Set (H × E × H)) (𝒜 : Set (H' × H' × H')) (F F' : H' →L[ℝ] H)
    (χ P Q : H' →L[ℝ] H') : Prop where
  inner_cut (x y : H') : ⟪χ x, y⟫ = ⟪x, χ y⟫
  norm_cut_sq_le (x : H') : ‖χ x‖ ^ 2 ≤ ⟪χ x, x⟫
  rest_cut (x : H') : P (χ x) = 0
  norm_rest_le (x : H') : ‖P x‖ ≤ ‖x‖
  inner_layer (x y : H') : ⟪Q x, y⟫ = ⟪x, Q y⟫
  layer_layer (x : H') : Q (Q x) = Q x
  cut_layer (x : H') : χ (Q x) = Q x
  norm_apply_le (x : H') : ‖F x‖ ≤ C * ‖x‖ ∧ ‖F' x‖ ≤ C * ‖x‖
  norm_sq_le {a δ b : H'} (h : (a, δ, b) ∈ 𝒜) :
    ‖F (χ a)‖ ^ 2 ≤ ⟪F (χ a), F a⟫ + ε * (‖a‖ + ‖δ‖) ^ 2
  norm_le {a δ b : H'} (h : (a, δ, b) ∈ 𝒜) : ‖a‖ ≤ N * ‖F (χ a)‖ + ε₁ * (‖a‖ + ‖δ‖)
  norm_term_le {a δ b : H'} (h : (a, δ, b) ∈ 𝒜) : ‖b‖ ≤ ‖δ‖ / 4 + B * ‖a‖ ∧ Q b = b
  /-- Where `Q` is not zero, the first equation nearly determines `F'† V`. -/
  exists_layer {h : H'} (hh : Q h = h) {t : ℝ} (ht : 0 < t) : ∃ (n : H) (b : H'), Q b = b ∧
    ‖n‖ ≤ ε₁ * ‖h‖ + t ∧ ‖b‖ ≤ ‖h‖ / 2 + t ∧ ∀ {V : H} {c : E} {ℓ : H}, (V, c, ℓ) ∈ 𝒱 →
      |⟪ℓ, n⟫ - ⟪V, F' (h + b)⟫| ≤ (‖V‖ + ‖c‖ + ‖ℓ‖) * (ε₀ * ‖h‖ + t)
  abs_sub_le {V : H} {c : E} {ℓ : H} {a δ b : H'} (hV : (V, c, ℓ) ∈ 𝒱) (ha : (a, δ, b) ∈ 𝒜) :
    |⟪ℓ, F a⟫ - ⟪V, F' (δ + b)⟫| ≤ (‖V‖ + ‖c‖ + ‖ℓ‖) * (ε * (‖a‖ + ‖δ‖) + C * ‖P δ‖)
  norm_add_le {V : H} {c : E} {ℓ : H} {a δ b : H'} (hV : (V, c, ℓ) ∈ 𝒱) (ha : (a, δ, b) ∈ 𝒜)
    {κ : ℝ} (hκ : 0 < κ) : ‖V‖ + ‖c‖ ≤ C * ‖ℓ + κ • F (χ a)‖ + K * (κ * ‖F (χ a)‖)

/-- A vector `v` is small in a layer where `h` and `h + b` are tested by small vectors `n`. -/
private theorem norm_le_of_layers {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {Q : H' →L[ℝ] H'} {ε ε₁ w : ℝ} {ℓ : H}
    {v : H'} (hε : 0 ≤ ε) (hε₁ : 0 ≤ ε₁) (hw : 0 ≤ w) (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (hQ2 : ∀ x, Q (Q x) = Q x)
    (hv : ∀ h, Q h = h → ∀ t > 0, ∃ (n : H) (b : H'), Q b = b ∧ ‖n‖ ≤ ε₁ * ‖h‖ + t ∧
      ‖b‖ ≤ ‖h‖ / 2 + t ∧ |⟪ℓ, n⟫ - ⟪v, h + b⟫| ≤ w * (ε * ‖h‖ + t)) :
    ‖Q v‖ ≤ 2 * (ε₁ * ‖ℓ‖ + ε * w) := by
  obtain ⟨η, hη⟩ : ∃ η, η = ‖Q v‖ := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := hη ▸ norm_nonneg _
  have key (t : ℝ) (ht : 0 < t) :
      η ^ 2 / 2 ≤ η * (ε₁ * ‖ℓ‖ + ε * w) + (‖ℓ‖ + w + η) * t := by
    obtain ⟨n, b, hb, h1, h2, h3⟩ := hv (Q v) (hQ2 v) t ht
    rw [← hη] at h1 h2 h3
    have h4 : ⟪v, Q v + b⟫ = η ^ 2 + ⟪Q v, b⟫ := by
      have k : ⟪v, Q v⟫ = η ^ 2 := by rw [← hQ2, ← hQ, real_inner_self_eq_norm_sq, hη]
      rw [inner_add_right, k, hQ, hb]
    have h5 : -(η * (η / 2 + t)) ≤ ⟪Q v, b⟫ := by
      refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
      rw [← hη]
      gcongr
    have h6 : ⟪ℓ, n⟫ ≤ ‖ℓ‖ * (ε₁ * η + t) := by
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
    linarith [neg_le_of_abs_le h3]
  have h1 : η ^ 2 / 2 ≤ η * (ε₁ * ‖ℓ‖ + ε * w) := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    obtain ⟨t, ht, h⟩ := exists_pos_mul_lt hτ (‖ℓ‖ + w + η)
    exact (key t ht).trans (by linarith)
  rw [← hη]
  rcases hη0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · refine le_of_mul_le_mul_left ?_ h
    linarith

/-- Coupled equations are bounded below, and the bound does not depend on the factor `κ` of the
coupling: the vectors are scaled, so that the factor becomes a fixed number `m`. -/
private theorem exists_coupled_le_scaled {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > (0 : ℝ), ∀ M : ℝ, 0 < M → ∃ ε > (0 : ℝ), ∀ K' : ℝ, 0 ≤ K' → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] {V ℓ n n₂ : H} {a δ b y y₂ : H'} {κ : ℝ}, 0 < κ → κ ≤ M →
      ‖n‖ ^ 2 ≤ ⟪n, n₂⟫ + ε * (‖a‖ + ‖δ‖) ^ 2 → ‖y‖ ^ 2 ≤ ⟪y, y₂⟫ →
      ‖n₂‖ ≤ K' * (‖a‖ + ‖δ‖) → ‖y₂‖ ≤ K' * (‖V‖ + ‖ℓ‖) →
      |⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫| ≤ ε * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) +
        K' * (‖δ - κ • y‖ * (‖V‖ + ‖ℓ‖)) →
      ‖V‖ ≤ K' * ‖ℓ + κ • n‖ + κ * ‖n‖ → ‖a‖ ≤ N * ‖n‖ + ε₁ * (‖a‖ + ‖δ‖) →
      |⟪y₂, b⟫| ≤ ε₁ * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) →
      |⟪y₂, b⟫| ≤ ‖y‖ * (‖δ‖ / 4 + B * ‖a‖) →
      ‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤ C * (‖ℓ + κ • n‖ + ‖δ - κ • y‖) := by
  obtain ⟨ε', hε', H1⟩ := exists_coupled_add_le hN hB
  obtain ⟨m, hm, hBm⟩ : ∃ m : ℝ, 0 < m ∧ 16 * (B * N) < m :=
    ⟨16 * (B * N) + 1, by positivity, lt_add_one _⟩
  obtain ⟨τ, hτ, H2⟩ := H1 m 1 hm zero_le_one
  obtain ⟨ε₁, hε₁, a1, a2⟩ : ∃ ε₁ > (0 : ℝ), ε₁ ≤ ε' ∧ ε₁ ≤ τ / 2 :=
    ⟨min ε' (τ / 2), lt_min hε' (half_pos hτ), min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε₁, hε₁, fun M hM => ?_⟩
  obtain ⟨q, hq1, hq⟩ : ∃ q : ℝ, 1 ≤ q ∧ M ≤ m * q :=
    ⟨1 + M / m, le_add_of_nonneg_right (by positivity), by
      rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']
      linarith⟩
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  obtain ⟨ε, hε, hq3⟩ := exists_pos_mul_lt hτ (2 * q ^ 2)
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  have hετ : ε ≤ τ / 2 := by linarith [mul_le_mul_of_nonneg_right hq2 hε.le]
  obtain ⟨L, hL⟩ : ∃ L, L = q * K' := ⟨_, rfl⟩
  have hKL : K' ≤ L := by linarith [mul_le_mul_of_nonneg_right hq1 hK']
  have hL0 : 0 ≤ L := hK'.trans hKL
  obtain ⟨C, hC, H3⟩ := H2 L m hm le_rfl
  refine ⟨C * (1 + m + M), by positivity, ?_⟩
  intro H H' _ _ _ _ V ℓ n n₂ a δ b y y₂ κ hκ hκM h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hz : 0 ≤ ‖a‖ + ‖δ‖ := by positivity
  have hw : 0 ≤ ‖V‖ + ‖ℓ‖ := by positivity
  obtain ⟨t, ht, hmt⟩ : ∃ t : ℝ, 0 < t ∧ m * t = κ :=
    ⟨κ / m, div_pos hκ hm, by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hm.ne']⟩
  have nt (x : H) : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have nt' (x : H') : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have k1 : ℓ + m • t • n + 0 = ℓ + κ • n := by rw [smul_smul, hmt, add_zero]
  have k2 : m * (t * ‖n‖) = κ * ‖n‖ := by rw [← mul_assoc, hmt]
  have hE : 0 ≤ C * (‖ℓ + κ • n‖ + ‖δ - κ • y‖) := by positivity
  rcases le_total κ m with h | h
  · -- a small factor: the second equation is scaled, and `b` is an error
    have ht1 : t ≤ 1 := le_of_mul_le_mul_left (by linarith) hm
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have k0 : m * t ^ 2 = t * κ := by
      rw [← hmt]
      ring
    have k3 : t • δ - m • t ^ 2 • y + 0 = t • (δ - κ • y) := by
      rw [add_zero, smul_sub, smul_smul, smul_smul, k0]
    have k4 : ‖t • a‖ + ‖t • δ‖ = t * (‖a‖ + ‖δ‖) := by rw [nt', nt', mul_add]
    have key : ‖V‖ + ‖ℓ‖ + (‖t • a‖ + ‖t • δ‖) ≤
        C * (‖ℓ + m • t • n + 0‖ + ‖t • δ - m • t ^ 2 • y + 0‖) := by
      refine H3 (V := V) (ℓ := ℓ) (n := t • n) (n₂ := t • n₂) (x := 0) (a := t • a) (δ := t • δ)
        (b := 0) (y := t ^ 2 • y) (y₂ := y₂) (x' := 0) (c := 0) (by linarith)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h' => absurd h' (not_le.2 hBm)) ?_
      · rw [k4, nt, real_inner_smul_left, real_inner_smul_right]
        have j1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        have j2 := mul_le_mul_of_nonneg_right (by linarith : ε ≤ τ)
          (sq_nonneg (t * (‖a‖ + ‖δ‖)))
        linarith
      · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t), real_inner_smul_left]
        have j1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
        have j2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (t * ‖y‖))
        linarith
      · rw [inner_zero_left, abs_zero, norm_zero, zero_mul, zero_add]
        positivity
      · rw [inner_zero_left, abs_zero, norm_zero, zero_mul, zero_add]
        positivity
      · rw [k4, nt]
        have j1 := mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_right hKL hz)) ht.le
        linarith
      · exact h4.trans (mul_le_mul_of_nonneg_right hKL hw)
      · have e : ⟪ℓ, t • n₂⟫ - ⟪y₂, t • δ⟫ =
            t * ((⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫) + ⟪y₂, b⟫) := by
          rw [real_inner_smul_right, real_inner_smul_right, inner_add_right]
          ring
        rw [k4, k1, k3, nt', add_zero, e, abs_mul, abs_of_pos ht]
        have j0 : |(⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫) + ⟪y₂, b⟫| ≤
            ε * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) + K' * (‖δ - κ • y‖ * (‖V‖ + ‖ℓ‖)) +
              ε₁ * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) :=
          abs_le.2 ⟨by linarith [neg_le_of_abs_le h5, neg_le_of_abs_le h8],
            by linarith [le_of_abs_le h5, le_of_abs_le h8]⟩
        have j1 := mul_le_mul_of_nonneg_left j0 ht.le
        have j2 := mul_le_mul_of_nonneg_right (by linarith : ε + ε₁ ≤ τ)
          (by positivity : 0 ≤ t * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)))
        have j3 := mul_le_mul_of_nonneg_right hKL
          (by positivity : 0 ≤ t * (‖δ - κ • y‖ * (‖V‖ + ‖ℓ‖)))
        have j4 : 0 ≤ L * (‖ℓ + κ • n‖ * (‖V‖ + ‖ℓ‖)) := by positivity
        linarith
      · rw [k1, k3, nt', nt, norm_zero]
        have j1 := mul_le_mul_of_nonneg_right hKL (norm_nonneg (ℓ + κ • n))
        have j2 : 0 ≤ L * (t * ‖δ - κ • y‖) := by positivity
        linarith [mul_nonneg hτ.le hw]
      · rw [norm_zero, zero_mul, zero_add]
        positivity
      · rw [k4, nt, nt']
        have j1 := mul_le_mul_of_nonneg_left h7 ht.le
        have j2 := mul_le_mul_of_nonneg_right a1 (mul_nonneg ht.le hz)
        linarith
      · rw [norm_zero, zero_mul, zero_add]
        positivity
      · rw [inner_zero_right, abs_zero]
        positivity
    rw [k4, k1, k3, nt'] at key
    have k5 : ‖V‖ + ‖ℓ‖ + t * (‖a‖ + ‖δ‖) ≤ C * (‖ℓ + κ • n‖ + ‖δ - κ • y‖) := by
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht1 (norm_nonneg (δ - κ • y))) hC]
    have k6 := mul_le_mul_of_nonneg_left k5 hm.le
    have k7 : κ * (‖a‖ + ‖δ‖) = m * (t * (‖a‖ + ‖δ‖)) := by rw [← mul_assoc, hmt]
    linarith [mul_nonneg hm.le hw, mul_nonneg ht.le hz, mul_nonneg hM.le hE]
  · -- a large factor: the terms of the coupling are scaled
    have ht1 : 1 ≤ t := le_of_mul_le_mul_left (by linarith) hm
    have htq : t ≤ q := le_of_mul_le_mul_left (by linarith) hm
    have ht2 : t ^ 2 * ε ≤ τ := by
      have j1 := mul_le_mul_of_nonneg_right (by gcongr : t ^ 2 ≤ q ^ 2) hε.le
      have j2 : 0 ≤ q ^ 2 * ε := by positivity
      linarith
    have ht3 : t * ε ≤ τ := by
      linarith [mul_le_mul_of_nonneg_right ht1 (mul_pos ht hε).le]
    have htL : t * K' ≤ L := by
      rw [hL]
      exact mul_le_mul_of_nonneg_right htq hK'
    have k3 : δ - m • t • y + 0 = δ - κ • y := by rw [smul_smul, hmt, add_zero]
    have key : ‖V‖ + ‖ℓ‖ + (‖a‖ + ‖δ‖) ≤
        C * (‖ℓ + m • t • n + 0‖ + ‖δ - m • t • y + 0‖) := by
      refine H3 (V := V) (ℓ := ℓ) (n := t • n) (n₂ := t • n₂) (x := 0) (a := a) (δ := δ)
        (b := b) (y := t • y) (y₂ := t • y₂) (x' := 0) (c := 0) (by linarith)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h' => absurd h' (not_le.2 hBm)) ?_
      · rw [nt, real_inner_smul_left, real_inner_smul_right]
        have j1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        have j2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (‖a‖ + ‖δ‖))
        linarith
      · rw [nt', real_inner_smul_left, real_inner_smul_right]
        have j1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
        linarith
      · rw [inner_zero_left, abs_zero, norm_zero, zero_mul, zero_add]
        positivity
      · rw [inner_zero_left, abs_zero, norm_zero, zero_mul, zero_add]
        positivity
      · rw [nt]
        have j1 := mul_le_mul_of_nonneg_left h3 ht.le
        have j2 := mul_le_mul_of_nonneg_right htL hz
        linarith
      · rw [nt']
        have j1 := mul_le_mul_of_nonneg_left h4 ht.le
        have j2 := mul_le_mul_of_nonneg_right htL hw
        linarith
      · rw [k1, k3, real_inner_smul_right, real_inner_smul_left, ← mul_sub, abs_mul,
          abs_of_pos ht]
        have j1 := mul_le_mul_of_nonneg_left h5 ht.le
        have j2 := mul_le_mul_of_nonneg_right ht3 (mul_nonneg hw hz)
        have j3 := mul_le_mul_of_nonneg_right htL
          (by positivity : 0 ≤ ‖δ - κ • y‖ * (‖V‖ + ‖ℓ‖))
        have j4 : 0 ≤ L * (‖ℓ + κ • n‖ * (‖V‖ + ‖ℓ‖)) := by positivity
        linarith
      · rw [k1, k3, nt, norm_zero]
        have j1 := mul_le_mul_of_nonneg_right hKL (norm_nonneg (ℓ + κ • n))
        have j2 : 0 ≤ L * ‖δ - κ • y‖ := by positivity
        linarith [mul_nonneg hτ.le hw]
      · rw [norm_zero, zero_mul, zero_add]
        positivity
      · rw [nt]
        have j1 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hN (norm_nonneg n))
        have j2 := mul_le_mul_of_nonneg_right a1 hz
        linarith
      · rw [norm_zero, zero_mul, zero_add]
        positivity
      · rw [nt', real_inner_smul_left, abs_mul, abs_of_pos ht]
        linarith [mul_le_mul_of_nonneg_left h9 ht.le]
    rw [k1, k3] at key
    have k6 := mul_le_mul_of_nonneg_left key hM.le
    have k7 := mul_le_mul_of_nonneg_right hκM hz
    linarith [mul_nonneg hM.le hw, mul_nonneg hm.le hE]

/-- Coupled equations are bounded below, with a further bound `K` and with small further terms. The
bound does not depend on the factor `κ` of the coupling. -/
private theorem exists_coupled_le_uniform {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > (0 : ℝ), ∀ K : ℝ, 0 ≤ K → ∃ ε₀ > (0 : ℝ), ∀ M : ℝ, 0 < M → ∃ ε > (0 : ℝ),
      ∀ K' : ℝ, 0 ≤ K' → ∃ ε₂ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] {V ℓ n n₂ e e₂ : H} {a δ b y y₂ e₁ : H'} {κ : ℝ}, 0 < κ → κ ≤ M →
      ‖n‖ ^ 2 ≤ ⟪n, n₂⟫ + ε * (‖a‖ + ‖δ‖) ^ 2 → ‖y‖ ^ 2 ≤ ⟪y, y₂⟫ →
      ‖n₂‖ ≤ K' * (‖a‖ + ‖δ‖) → ‖y₂‖ ≤ K' * (‖V‖ + ‖ℓ‖) →
      |⟪ℓ, n₂⟫ - ⟪y₂, δ + b⟫| ≤ ε * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) +
        K' * (‖δ - κ • y‖ * (‖V‖ + ‖ℓ‖)) →
      ‖V‖ ≤ K' * ‖ℓ + κ • n‖ + K * (κ * ‖n‖) → ‖a‖ ≤ N * ‖n‖ + ε₁ * (‖a‖ + ‖δ‖) →
      |⟪y₂, b⟫| ≤ ε₁ * (‖ℓ‖ * (‖a‖ + ‖δ‖)) + ε₀ * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) →
      |⟪y₂, b⟫| ≤ ‖y‖ * (‖δ‖ / 4 + B * ‖a‖) →
      ‖e‖ ≤ ε₂ * (‖V‖ + ‖ℓ‖) → ‖e₁‖ ≤ ε₂ * (‖V‖ + ‖ℓ‖) → ‖e₂‖ ≤ ε₂ * (‖a‖ + ‖δ‖) →
      ‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤
        C * (‖ℓ + e + κ • (n + e₂)‖ + ‖δ - κ • (y + e₁)‖) := by
  obtain ⟨ε', hε', H1⟩ := exists_coupled_le_scaled hN hB
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ > (0 : ℝ), ε' = 2 * ε₁ := ⟨ε' / 2, half_pos hε', by ring⟩
  refine ⟨ε₁, hε₁, fun K hK => ?_⟩
  have hK1 : 0 < K + 1 := by positivity
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ (K + 1) * μ = 1 :=
    ⟨(K + 1)⁻¹, by positivity, mul_inv_cancel₀ hK1.ne'⟩
  obtain ⟨ε₀, hε₀, hε₀'⟩ : ∃ ε₀ > (0 : ℝ), (K + 1) * ε₀ = ε₁ :=
    ⟨μ * ε₁, mul_pos hμ0 hε₁, by rw [← mul_assoc, hμ, one_mul]⟩
  refine ⟨ε₀, hε₀, fun M hM => ?_⟩
  obtain ⟨ε'', hε'', H2⟩ := H1 M hM
  obtain ⟨ε, hε, hεε⟩ : ∃ ε > (0 : ℝ), (K + 1) * ε = ε'' :=
    ⟨μ * ε'', mul_pos hμ0 hε'', by rw [← mul_assoc, hμ, one_mul]⟩
  refine ⟨ε, hε, fun K' hK' => ?_⟩
  obtain ⟨C₀, hC₀, H3⟩ := H2 ((K + 1) * K') (by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = (K + 1) * C₀ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ mul_nonneg hK1.le hC₀
  obtain ⟨ε₂, hε₂, hCε⟩ := exists_pos_mul_lt (half_pos (zero_lt_one' ℝ)) (C * (1 + M))
  refine ⟨ε₂, hε₂, 2 * C, by positivity, ?_⟩
  intro H H' _ _ _ _ V ℓ n n₂ e e₂ a δ b y y₂ e₁ κ hκ hκM h1 h2 h3 h4 h5 h6 h7 h8 h9 he he₁ he₂
  have hz : 0 ≤ ‖a‖ + ‖δ‖ := by positivity
  have hw0 : 0 ≤ ‖V‖ + ‖ℓ‖ := by positivity
  have hv : (K + 1) * ‖μ • V‖ = ‖V‖ := by
    rw [norm_smul, Real.norm_of_nonneg hμ0.le, ← mul_assoc, hμ, one_mul]
  have hw : ‖V‖ + ‖ℓ‖ ≤ (K + 1) * (‖μ • V‖ + ‖ℓ‖) := by
    linarith [mul_nonneg hK (norm_nonneg ℓ)]
  have key : ‖μ • V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤ C₀ * (‖ℓ + κ • n‖ + ‖δ - κ • y‖) := by
    refine H3 (V := μ • V) (ℓ := ℓ) (n := n) (n₂ := n₂) (a := a) (δ := δ) (b := b) (y := y)
      (y₂ := y₂) hκ hκM ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ h9
    · rw [← hεε]
      have j1 : 0 ≤ K * (ε * (‖a‖ + ‖δ‖) ^ 2) := by positivity
      linarith
    · have j1 : 0 ≤ K * (K' * (‖a‖ + ‖δ‖)) := by positivity
      linarith
    · have j1 := mul_le_mul_of_nonneg_left hw hK'
      linarith
    · rw [← hεε]
      have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hz) hε.le
      have j2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (norm_nonneg (δ - κ • y))) hK'
      linarith
    · refine le_of_mul_le_mul_left ?_ hK1
      rw [hv]
      have j1 : 0 ≤ K ^ 2 * (K' * ‖ℓ + κ • n‖) := by positivity
      have j2 : 0 ≤ K * (K' * ‖ℓ + κ • n‖) := by positivity
      have j3 : 0 ≤ κ * ‖n‖ := by positivity
      linarith
    · rw [hε₁']
      linarith [mul_nonneg hε₁.le hz]
    · rw [hε₁']
      have j1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hz) hε₀.le
      have j2 : ε₀ * ((K + 1) * (‖μ • V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) =
          ε₁ * ((‖μ • V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) := by
        rw [← hε₀']
        ring
      have j3 : 0 ≤ ε₁ * (‖μ • V‖ * (‖a‖ + ‖δ‖)) := by positivity
      linarith
  have t1 : ‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤ C * (‖ℓ + κ • n‖ + ‖δ - κ • y‖) := by
    rw [hC]
    have j1 := mul_le_mul_of_nonneg_left key hK1.le
    have j2 : 0 ≤ K * (κ * (‖a‖ + ‖δ‖)) := by positivity
    linarith
  have f1 : ‖ℓ + κ • n‖ ≤ ‖ℓ + e + κ • (n + e₂)‖ + ‖e‖ + κ * ‖e₂‖ := by
    have i : ℓ + κ • n = ℓ + e + κ • (n + e₂) - e - κ • e₂ := by
      rw [smul_add]
      abel
    rw [i]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ.le]
    linarith [norm_sub_le (ℓ + e + κ • (n + e₂)) e]
  have f2 : ‖δ - κ • y‖ ≤ ‖δ - κ • (y + e₁)‖ + κ * ‖e₁‖ := by
    have i : δ - κ • y = δ - κ • (y + e₁) + κ • e₁ := by
      rw [smul_add]
      abel
    rw [i]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ.le]
  have f3 : ‖ℓ + κ • n‖ + ‖δ - κ • y‖ ≤ ‖ℓ + e + κ • (n + e₂)‖ + ‖δ - κ • (y + e₁)‖ +
      (1 + M) * ε₂ * (‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖)) := by
    have g1 := mul_le_mul_of_nonneg_left he₂ hκ.le
    have g2 := mul_le_mul_of_nonneg_left he₁ hκ.le
    have g3 := mul_le_mul_of_nonneg_right hκM (mul_nonneg hε₂.le hw0)
    have g4 : 0 ≤ M * (ε₂ * (κ * (‖a‖ + ‖δ‖))) := by positivity
    linarith
  have t2 := mul_le_mul_of_nonneg_left f3 hC0
  have t3 := mul_le_mul_of_nonneg_right hCε.le
    (by positivity : 0 ≤ ‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖))
  linarith

/-- Two coupled equations without further unknowns are bounded below. -/
private theorem exists_coupled_bound_aux {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ K : ℝ, 0 ≤ K → ∃ ε₀ > 0, ∀ M : ℝ, 0 < M → ∃ ε > 0, ∀ K' : ℝ, ∃ ε₂ > 0,
      ∃ C, 0 ≤ C ∧
      ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝒱 : Set (H × H)}
      {𝒜 : Set (H' × H' × H')} {F F' : H' →L[ℝ] H} {χ P Q : H' →L[ℝ] H'} {κ : ℝ}, 0 < κ → κ ≤ M →
      -- `χ` is a cut-off function, `P` is one where `χ` is zero,
      -- and `Q` is zero where `χ` is not one
      (∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫) → (∀ x, ‖χ x‖ ^ 2 ≤ ⟪χ x, x⟫) → (∀ x, P (χ x) = 0) →
      (∀ x, ‖P x‖ ≤ ‖x‖) → (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) → (∀ x, Q (Q x) = Q x) →
      (∀ x, χ (Q x) = Q x) → (∀ x, ‖F x‖ ≤ K' * ‖x‖) → (∀ x, ‖F' x‖ ≤ K' * ‖x‖) →
      -- the second equation, `δ` at `a`; the first one sees `δ + b`
      (∀ a δ b, (a, δ, b) ∈ 𝒜 → ‖F (χ a)‖ ^ 2 ≤ ⟪F (χ a), F a⟫ + ε * (‖a‖ + ‖δ‖) ^ 2 ∧
        ‖a‖ ≤ N * ‖F (χ a)‖ + ε₁ * (‖a‖ + ‖δ‖) ∧ ‖b‖ ≤ ‖δ‖ / 4 + B * ‖a‖ ∧ Q b = b) →
      -- where `Q` is not zero, the first equation nearly determines `F'† V`
      (∀ h, Q h = h → ∀ t > 0, ∃ (n : H) (b : H'), Q b = b ∧ ‖n‖ ≤ ε₁ * ‖h‖ + t ∧
        ‖b‖ ≤ ‖h‖ / 2 + t ∧ ∀ V ℓ, (V, ℓ) ∈ 𝒱 →
          |⟪ℓ, n⟫ - ⟪V, F' (h + b)⟫| ≤ (‖V‖ + ‖ℓ‖) * (ε₀ * ‖h‖ + t)) →
      -- the first equation, `ℓ` at `V`
      (∀ V ℓ a δ b, (V, ℓ) ∈ 𝒱 → (a, δ, b) ∈ 𝒜 →
        |⟪ℓ, F a⟫ - ⟪V, F' (δ + b)⟫| ≤
          ε * ((‖V‖ + ‖ℓ‖) * (‖a‖ + ‖δ‖)) + K' * ((‖V‖ + ‖ℓ‖) * ‖P δ‖) ∧
        ‖V‖ ≤ K' * ‖ℓ + κ • F (χ a)‖ + K * (κ * ‖F (χ a)‖)) →
      ∀ V ℓ a δ b e e₁ e₂, (V, ℓ) ∈ 𝒱 → (a, δ, b) ∈ 𝒜 → ‖e‖ ≤ ε₂ * (‖V‖ + ‖ℓ‖) →
        ‖e₁‖ ≤ ε₂ * (‖V‖ + ‖ℓ‖) → ‖e₂‖ ≤ ε₂ * (‖a‖ + ‖δ‖) →
        ‖V‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤ C * (‖ℓ + e + κ • (F (χ a) + e₂)‖ +
          ‖δ - κ • (χ (adjoint F' V) + e₁)‖) := by
  obtain ⟨ε', hε', H1⟩ := exists_coupled_le_uniform hN hB
  have exists_small {a : ℝ} (ha : 0 < a) : ∃ t > 0, t ≤ a ∧ (1 / 4 + B) * (2 * t) ≤ a := by
    obtain ⟨t, ht, h⟩ := exists_pos_mul_lt ha (1 + (1 / 4 + B) * 2)
    have h1 : 0 ≤ (1 / 4 + B) * (2 * t) := by positivity
    exact ⟨t, ht, by linarith, by linarith⟩
  obtain ⟨ε₁, hε₁, a1, a2⟩ := exists_small hε'
  refine ⟨ε₁, hε₁, fun K hK => ?_⟩
  obtain ⟨ε'', hε'', H1⟩ := H1 K hK
  obtain ⟨ε₀, hε₀, b1, b2⟩ := exists_small hε''
  refine ⟨ε₀, hε₀, fun M hM => ?_⟩
  obtain ⟨ε, hε, H2⟩ := H1 M hM
  refine ⟨ε, hε, fun K' => ?_⟩
  obtain ⟨ε₂, hε₂, C, hC, H3⟩ := H2 |K'| (abs_nonneg K')
  refine ⟨ε₂, hε₂, C, hC, ?_⟩
  intro H H' _ _ _ _ _ _ 𝒱 𝒜 F F' χ P Q κ hκ hκM hχ hχ2 hPχ hP hQ hQ2 hχQ hF hF' h𝒜 hs h𝒱
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = |K'| := ⟨_, rfl⟩
  rw [← hK₀] at H3
  have c1 : K' ≤ K₀ := hK₀ ▸ le_abs_self K'
  have hK₀0 : 0 ≤ K₀ := hK₀ ▸ abs_nonneg K'
  have c3 : ‖adjoint F'‖ ≤ K₀ := by
    rw [LinearIsometryEquiv.norm_map]
    exact F'.opNorm_le_bound hK₀0 fun x =>
      (hF' x).trans (mul_le_mul_of_nonneg_right c1 (norm_nonneg x))
  intro V ℓ a δ b e e₁ e₂ hV ha he he₁ he₂
  obtain ⟨h1, h2, h3, h4⟩ := h𝒜 a δ b ha
  obtain ⟨h5, h6⟩ := h𝒱 V ℓ a δ b hV ha
  have hz : 0 ≤ ‖a‖ + ‖δ‖ := by positivity
  have hw : 0 ≤ ‖V‖ + ‖ℓ‖ := by positivity
  have h7 : ‖P δ‖ ≤ ‖δ - κ • χ (adjoint F' V)‖ := by
    have k : P δ = P (δ - κ • χ (adjoint F' V)) := by
      rw [map_sub, map_smul, hPχ, smul_zero, sub_zero]
    rw [k]
    exact hP _
  have h8 : ‖Q (adjoint F' V)‖ ≤ 2 * (ε₁ * ‖ℓ‖ + ε₀ * (‖V‖ + ‖ℓ‖)) := by
    refine norm_le_of_layers hε₀.le hε₁.le hw hQ hQ2 fun h hh t ht => ?_
    obtain ⟨n, b, hb, k1, k2, k3⟩ := hs h hh t ht
    refine ⟨n, b, hb, k1, k2, ?_⟩
    rw [adjoint_inner_left]
    exact k3 V ℓ hV
  have h9 : ‖b‖ ≤ (1 / 4 + B) * (‖a‖ + ‖δ‖) := by
    have k : 0 ≤ B * ‖δ‖ := by positivity
    linarith [norm_nonneg a]
  refine H3 (V := V) (ℓ := ℓ) (n := F (χ a)) (n₂ := F a) (a := a) (δ := δ) (b := b)
    (y := χ (adjoint F' V)) (y₂ := adjoint F' V) hκ hκM ?_ (hχ2 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ he he₁ he₂
  · exact h1
  · refine (hF a).trans ?_
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  · refine (le_opNorm _ _).trans ?_
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [adjoint_inner_left]
    refine h5.trans ?_
    have k1 := mul_le_mul c1 (mul_le_mul_of_nonneg_left h7 hw) (by positivity) hK₀0
    linarith
  · linarith [mul_le_mul_of_nonneg_right c1 (norm_nonneg (ℓ + κ • F (χ a)))]
  · refine h2.trans ?_
    gcongr
  · have k1 : ⟪adjoint F' V, b⟫ = ⟪Q (adjoint F' V), b⟫ := by rw [hQ, h4]
    rw [k1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul h8 h9 (norm_nonneg _) (by positivity)).trans ?_
    have k2 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ ‖ℓ‖ * (‖a‖ + ‖δ‖))
    have k3 := mul_le_mul_of_nonneg_right b2 (mul_nonneg hw hz)
    linarith
  · have k1 : ⟪adjoint F' V, b⟫ = ⟪χ (adjoint F' V), b⟫ := by rw [hχ, ← h4, hχQ]
    rw [k1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr

/-- The norms of a pair. -/
private theorem norm_toLp_le {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E] (V : H)
    (c : E) : ‖WithLp.toLp 2 (V, c)‖ ≤ ‖V‖ + ‖c‖ ∧ ‖V‖ + ‖c‖ ≤ 2 * ‖WithLp.toLp 2 (V, c)‖ := by
  have h1 : ‖WithLp.toLp 2 (V, c)‖ ^ 2 = ‖V‖ ^ 2 + ‖c‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  constructor
  · exact le_of_sq_le_sq (by nlinarith [norm_nonneg V, norm_nonneg c]) (by positivity)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg (‖V‖ - ‖c‖)]) (by positivity)

/-- **Two coupled equations on Hilbert spaces are bounded below.** The bounds do not depend on the
factor `κ` of the coupling, and further terms `e`, `e₁` and `e₂` may be added that are small. -/
theorem exists_coupled_bound {N B : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ K : ℝ, 0 ≤ K → ∃ ε₀ > 0, ∀ M : ℝ, 0 < M → ∃ ε > 0, ∀ K' : ℝ, ∃ ε₂ > 0,
      ∃ C, 0 ≤ C ∧ ∀ {H : Type u} {H' : Type v} {E : Type w} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      [CompleteSpace H'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {𝒱 : Set (H × E × H)} {𝒜 : Set (H' × H' × H')} {F F' : H' →L[ℝ] H} {χ P Q : H' →L[ℝ] H'},
      IsCoupledPair N B ε₁ K ε₀ ε K' 𝒱 𝒜 F F' χ P Q → ∀ κ, 0 < κ → κ ≤ M →
      ∀ V c ℓ a δ b e e₁ e₂, (V, c, ℓ) ∈ 𝒱 → (a, δ, b) ∈ 𝒜 → ‖e‖ ≤ ε₂ * (‖V‖ + ‖c‖ + ‖ℓ‖) →
        ‖e₁‖ ≤ ε₂ * (‖V‖ + ‖c‖ + ‖ℓ‖) → ‖e₂‖ ≤ ε₂ * (‖a‖ + ‖δ‖) →
        ‖V‖ + ‖c‖ + ‖ℓ‖ + κ * (‖a‖ + ‖δ‖) ≤ C * (‖ℓ + e + κ • (F (χ a) + e₂)‖ +
          ‖δ - κ • (χ (adjoint F' V) + e₁)‖) := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_coupled_bound_aux.{max u w, v} hN hB
  refine ⟨ε₁, hε₁, fun K hK => ?_⟩
  obtain ⟨ε₀, hε₀, H2⟩ := H1 K hK
  refine ⟨ε₀ / 2, half_pos hε₀, fun M hM => ?_⟩
  obtain ⟨ε, hε, H3⟩ := H2 M hM
  refine ⟨ε / 2, half_pos hε, fun K' => ?_⟩
  obtain ⟨ε₂, hε₂, C, hC, H4⟩ := H3 (2 * |K'|)
  refine ⟨ε₂ / 2, half_pos hε₂, 2 * C, by positivity, ?_⟩
  intro H H' E _ _ _ _ _ _ _ _ _ 𝒱 𝒜 F F' χ P Q h𝒱𝒜 κ hκ hκM V c ℓ a δ b e e₁ e₂ hV ha he he₁ he₂
  obtain ⟨J, hJ⟩ : ∃ J : H →L[ℝ] WithLp 2 (H × E), ∀ x, J x = WithLp.toLp 2 (x, 0) :=
    ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm.toContinuousLinearMap ∘L .inl ℝ H E,
      fun _ => rfl⟩
  have hJn (x : H) : ‖J x‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hJ, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hJi (x V : H) (c : E) : ⟪WithLp.toLp 2 (V, c), J x⟫ = ⟪V, x⟫ := by
    rw [hJ, WithLp.prod_inner_apply]
    simp
  have hJJ (x y : H) : ⟪J x, J y⟫ = ⟪x, y⟫ := by rw [hJ x, hJi]
  have hJa (V : H) (c : E) : adjoint (J ∘L F') (WithLp.toLp 2 (V, c)) = adjoint F' V :=
    ext_inner_right ℝ fun x => by
      rw [adjoint_inner_left, adjoint_inner_left, ContinuousLinearMap.comp_apply, hJi]
  have hV2 (V : H) (c : E) (ℓ : H) : ‖WithLp.toLp 2 (V, c)‖ + ‖J ℓ‖ ≤ ‖V‖ + ‖c‖ + ‖ℓ‖ ∧
      ‖V‖ + ‖c‖ + ‖ℓ‖ ≤ 2 * (‖WithLp.toLp 2 (V, c)‖ + ‖J ℓ‖) := by
    have h1 := norm_toLp_le V c
    rw [hJn]
    exact ⟨by linarith, by linarith [norm_nonneg ℓ]⟩
  have hK' (x : ℝ) (hx : 0 ≤ x) : K' * x ≤ 2 * |K'| * x :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K', abs_nonneg K']) hx
  have key := H4 (H := WithLp 2 (H × E)) (H' := H')
    (𝒱 := {p | ∃ V c ℓ, (V, c, ℓ) ∈ 𝒱 ∧ p = (WithLp.toLp 2 (V, c), J ℓ)}) (𝒜 := 𝒜)
    (F := J ∘L F) (F' := J ∘L F') hκ hκM h𝒱𝒜.inner_cut h𝒱𝒜.norm_cut_sq_le h𝒱𝒜.rest_cut
    h𝒱𝒜.norm_rest_le h𝒱𝒜.inner_layer h𝒱𝒜.layer_layer h𝒱𝒜.cut_layer
    (fun x => (hJn _).trans_le ((h𝒱𝒜.norm_apply_le x).1.trans (hK' _ (norm_nonneg x))))
    (fun x => (hJn _).trans_le ((h𝒱𝒜.norm_apply_le x).2.trans (hK' _ (norm_nonneg x))))
    (fun a δ b ha => ?_) (fun h hh t ht => ?_) ?_ _ (J ℓ) a δ b (J e) e₁ (J e₂)
    ⟨V, c, ℓ, hV, rfl⟩ ha ?_ ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, hJa, ← map_add, ← map_smul, hJn] at key
    have h1 := hV2 V c ℓ
    rw [hJn] at h1
    have h2 : 0 ≤ κ * (‖a‖ + ‖δ‖) := by positivity
    linarith
  · have h5 : 0 ≤ ε * (‖a‖ + ‖δ‖) ^ 2 := by positivity
    simp only [ContinuousLinearMap.comp_apply, hJn, hJJ]
    exact ⟨by linarith [h𝒱𝒜.norm_sq_le ha], h𝒱𝒜.norm_le ha, h𝒱𝒜.norm_term_le ha⟩
  · obtain ⟨n, b, hb, h1, h2, h3⟩ := h𝒱𝒜.exists_layer hh (half_pos ht)
    refine ⟨J n, b, hb, (hJn n).trans_le (by linarith), by linarith, ?_⟩
    rintro _ _ ⟨V, c, ℓ, hV, h4⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    have h5 := mul_le_mul_of_nonneg_right (hV2 V c ℓ).2
      (by positivity : 0 ≤ ε₀ / 2 * ‖h‖ + t / 2)
    rw [ContinuousLinearMap.comp_apply, hJJ, hJi]
    linarith [h3 hV]
  · rintro _ _ a δ b ⟨V, c, ℓ, hV, h4⟩ ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    constructor
    · have h5 : ε / 2 * (‖a‖ + ‖δ‖) + K' * ‖P δ‖ ≤ ε / 2 * (‖a‖ + ‖δ‖) + |K'| * ‖P δ‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) _
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ‖V‖ + ‖c‖ + ‖ℓ‖)
      have h7 := mul_le_mul_of_nonneg_right (hV2 V c ℓ).2
        (by positivity : 0 ≤ ε / 2 * (‖a‖ + ‖δ‖) + |K'| * ‖P δ‖)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJJ, hJi]
      linarith [h𝒱𝒜.abs_sub_le hV ha]
    · simp only [ContinuousLinearMap.comp_apply]
      rw [← map_smul J, ← map_add J, hJn, hJn]
      exact ((norm_toLp_le V c).1.trans (h𝒱𝒜.norm_add_le hV ha hκ)).trans
        (add_le_add_left (hK' _ (norm_nonneg _)) _)
  · refine (hJn e).trans_le (he.trans ?_)
    linarith [mul_le_mul_of_nonneg_left (hV2 V c ℓ).2 hε₂.le]
  · refine he₁.trans ?_
    linarith [mul_le_mul_of_nonneg_left (hV2 V c ℓ).2 hε₂.le]
  · refine (hJn e₂).trans_le (he₂.trans ?_)
    linarith [mul_nonneg hε₂.le (by positivity : 0 ≤ ‖a‖ + ‖δ‖)]

end SeibergWitten.VortexSurface
