/-
Vectors which are no values of the first one of two coupled equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledPair

/-!
# Vectors without solutions of coupled equations

Two equations are coupled as in `IsCoupledPair`. A solution of the second one is carried to a vector
which is nearly orthogonal to the values of the first equation. Hence the vectors which have a
product with it have a distance from the values.

## Main results

* `SeibergWitten.VortexSurface.IsCoupledPair.mono`: the conditions with larger numbers.
* `SeibergWitten.VortexSurface.exists_le_norm_add`: **the distance from the values** for the vectors
  between a given one and the coupling term.
-/

open ContinuousLinearMap Set
open scoped RealInnerProductSpace
open private norm_le_of_layers from Canon.Lemmas.SeibergWitten.VortexSurface.CoupledPair

namespace SeibergWitten.VortexSurface

/-- The sum of the errors. -/
private theorem errors_lt {A B C K ε₁ ε η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (h₁ : ε₁ = 1 / (32 * (A + 1) * (B + 1)))
    (hε : ε = 1 / (32 * (A + 1) * (B + 2) * (K + 2)))
    (hη : η = 1 / (16 * (A + 1) * (C + 1) * (K + 3))) :
    A * (2 * (ε₁ * 2 + ε * (K + 2)) * (1 + B) + 2 * ε * (K + 2) + 2 * C * η * (K + 2) +
      η * C) < 1 ∧ C * η + η ≤ 1 := by
  have e1 : A * (ε₁ * (1 + B)) ≤ 1 / 32 := by
    rw [h₁, ← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hA hB]
  have e2 : A / (A + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have e3 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have e4 : A * (ε * ((K + 2) * (B + 2))) = A / (A + 1) / 32 := by
    rw [hε]
    field_simp
  have e5 : A * (η * (C * (K + 3))) = A / (A + 1) * (C / (C + 1)) / 16 := by
    rw [hη]
    field_simp
  have hη0 : 0 ≤ η := hη ▸ by positivity
  have hε0 : 0 ≤ ε := hε ▸ by positivity
  constructor
  · have e6 : 0 ≤ A * (η * C) := by positivity
    have e7 : A * (2 * (ε₁ * 2 + ε * (K + 2)) * (1 + B) + 2 * ε * (K + 2) + 2 * C * η * (K + 2) +
        η * C) = 4 * (A * (ε₁ * (1 + B))) + 2 * (A * (ε * ((K + 2) * (B + 2)))) +
          2 * (A * (η * (C * (K + 3)))) - A * (η * C) := by ring
    rw [e7, e4, e5]
    linarith [mul_le_one₀ e2 (by positivity) e3]
  · have e6 : C * η + η = 1 / (16 * (A + 1) * (K + 3)) := by
      rw [hη]
      field_simp
    rw [e6, div_le_one (by positivity)]
    nlinarith

universe u v w

/-- The distance of a vector from the values of the first equation, if it has a product with the
image of a solution of the second one. -/
private theorem exists_mul_norm_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ ε₁ > 0, ∀ K : ℝ, 0 ≤ K → ∃ ε > 0, ∀ C : ℝ, 0 ≤ C → ∃ η > 0,
      ∀ {H : Type u} {H' : Type v} {E : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      [NormedAddCommGroup E] {N : ℝ} {𝒱 : Set (H × E × H)} {𝒜 : Set (H' × H' × H')}
      {F F' : H' →L[ℝ] H} {χ P Q : H' →L[ℝ] H'},
      IsCoupledPair N B ε₁ K ε ε C 𝒱 𝒜 F F' χ P Q → ∀ {V c ℓ a δ b f}, (V, c, ℓ) ∈ 𝒱 →
        (a, δ, b) ∈ 𝒜 → a ≠ 0 → ‖δ‖ ≤ η * ‖a‖ → ‖f‖ * ‖a‖ ≤ A * |⟪f, F a⟫| →
        ‖V‖ + ‖c‖ ≤ C * ‖ℓ + f‖ + K * ‖f‖ → η * ‖f‖ ≤ ‖ℓ + f‖ := by
  refine ⟨1 / (32 * (A + 1) * (B + 1)), by positivity, fun K hK =>
    ⟨1 / (32 * (A + 1) * (B + 2) * (K + 2)), by positivity, fun C hC =>
      ⟨1 / (16 * (A + 1) * (C + 1) * (K + 3)), by positivity, ?_⟩⟩⟩
  intro H H' E _ _ _ _ _ _ _ N 𝒱 𝒜 F F' χ P Q hP V c ℓ a δ b f hV ha ha0 hδ hFa hb
  obtain ⟨e1, e2⟩ := errors_lt hA hB hK hC rfl rfl rfl
  have hη : 0 < 1 / (16 * (A + 1) * (C + 1) * (K + 3)) := by positivity
  have hε : 0 < 1 / (32 * (A + 1) * (B + 2) * (K + 2)) := by positivity
  have hε₁ : 0 < 1 / (32 * (A + 1) * (B + 1)) := by positivity
  generalize 1 / (32 * (A + 1) * (B + 1)) = ε₁ at *
  generalize 1 / (32 * (A + 1) * (B + 2) * (K + 2)) = ε at *
  generalize 1 / (16 * (A + 1) * (C + 1) * (K + 3)) = η at *
  by_contra! h0
  obtain ⟨k1, k2⟩ := hP.norm_term_le ha
  have hf0 : 0 < ‖f‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h0) hη.le
  have hb2 : ‖V‖ + ‖c‖ ≤ C * (η * ‖f‖) + K * ‖f‖ := hb.trans (by gcongr)
  have hl : ‖ℓ‖ ≤ η * ‖f‖ + ‖f‖ := by
    refine (norm_le_norm_add_norm_sub' ℓ (-f)).trans ?_
    rw [norm_neg, sub_neg_eq_add, add_comm]
    gcongr
  obtain ⟨w, hw⟩ : ∃ w, ‖V‖ + ‖c‖ + ‖ℓ‖ = w := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ by positivity
  have hw1 : w ≤ (K + 2) * ‖f‖ := by
    linarith [mul_le_mul_of_nonneg_right e2 hf0.le]
  have hVw : ‖V‖ ≤ w := by linarith [norm_nonneg c, norm_nonneg ℓ]
  have hl2 : ‖ℓ‖ ≤ 2 * ‖f‖ := by
    have : 0 ≤ C * η * ‖f‖ := by positivity
    linarith [mul_le_mul_of_nonneg_right e2 hf0.le]
  have ha2 : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hη1 : η ≤ 1 := by linarith [mul_nonneg hC hη.le]
  have hδ1 : ‖δ‖ ≤ ‖a‖ := hδ.trans (mul_le_of_le_one_left ha2.le hη1)
  have hQV : ‖Q (adjoint F' V)‖ ≤ 2 * (ε₁ * ‖ℓ‖ + ε * w) := by
    refine norm_le_of_layers hε.le hε₁.le hw0 hP.inner_layer hP.layer_layer fun h hh t ht => ?_
    obtain ⟨n, b, hb, k1, k2, k3⟩ := hP.exists_layer hh ht
    refine ⟨n, b, hb, k1, k2, ?_⟩
    rw [adjoint_inner_left, ← hw]
    exact k3 hV
  have hVb : |⟪V, F' b⟫| ≤ 2 * (ε₁ * (2 * ‖f‖) + ε * ((K + 2) * ‖f‖)) * ((1 + B) * ‖a‖) := by
    rw [← adjoint_inner_left, ← k2, ← hP.inner_layer]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hQV.trans ?_) ?_ (norm_nonneg _)
      (by positivity))
    · gcongr
    · linarith
  have hVd : |⟪V, F' δ⟫| ≤ (K + 2) * ‖f‖ * (C * (η * ‖a‖)) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hVw.trans hw1)
      ((hP.norm_apply_le δ).2.trans ?_) (norm_nonneg _) (by positivity))
    gcongr
  have h1 : |⟪f, F a⟫| ≤ |⟪ℓ, F a⟫| + η * ‖f‖ * (C * ‖a‖) := by
    have k3 : ⟪f, F a⟫ = -⟪ℓ, F a⟫ + ⟪ℓ + f, F a⟫ := by rw [inner_add_left, neg_add_cancel_left]
    rw [k3]
    exact (abs_add_le _ _).trans (add_le_add (abs_neg _).le ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul h0.le (hP.norm_apply_le a).1 (norm_nonneg _) (by positivity))))
  have h2 : |⟪ℓ, F a⟫| ≤ |⟪V, F' b⟫| + |⟪V, F' δ⟫| +
      (K + 2) * ‖f‖ * (ε * (2 * ‖a‖) + C * (η * ‖a‖)) := by
    have k3 : ⟪ℓ, F a⟫ = ⟪V, F' b⟫ + ⟪V, F' δ⟫ + (⟪ℓ, F a⟫ - ⟪V, F' (δ + b)⟫) := by
      rw [map_add, inner_add_right]
      ring
    rw [k3]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ((hP.abs_sub_le hV ha).trans ?_))
    rw [hw]
    gcongr
    · linarith
    · exact (hP.norm_rest_le δ).trans hδ
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left (h2.trans (add_le_add_left
    (add_le_add hVb hVd) _)) _)) hA
  have h4 : 0 < ‖f‖ * ‖a‖ := mul_pos hf0 ha2
  have h5 := mul_lt_mul_of_pos_right e1 h4
  linarith


/-- The conditions for coupled equations with larger bounds and errors. -/
theorem IsCoupledPair.mono {H H' E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [NormedAddCommGroup E]
    {N B ε₁ ε₁' K ε₀ ε₀' ε ε' C C' : ℝ} {𝒱 : Set (H × E × H)} {𝒜 : Set (H' × H' × H')}
    {F F' : H' →L[ℝ] H} {χ P Q : H' →L[ℝ] H'} (h : IsCoupledPair N B ε₁ K ε₀ ε C 𝒱 𝒜 F F' χ P Q)
    (h₁ : ε₁ ≤ ε₁') (h₀ : ε₀ ≤ ε₀') (hε : ε ≤ ε') (hC : C ≤ C') :
    IsCoupledPair N B ε₁' K ε₀' ε' C' 𝒱 𝒜 F F' χ P Q where
  __ := h
  norm_apply_le x := ⟨(h.norm_apply_le x).1.trans (by gcongr),
    (h.norm_apply_le x).2.trans (by gcongr)⟩
  norm_sq_le ha := (h.norm_sq_le ha).trans (by gcongr)
  norm_le ha := (h.norm_le ha).trans (by gcongr)
  exists_layer hh t ht := by
    obtain ⟨n, b, h1, h2, h3, h4⟩ := h.exists_layer hh ht
    exact ⟨n, b, h1, h2.trans (by gcongr), h3, fun hV => (h4 hV).trans (by gcongr)⟩
  abs_sub_le hV ha := (h.abs_sub_le hV ha).trans (by gcongr)
  norm_add_le hV ha _ hκ := (h.norm_add_le hV ha hκ).trans (by gcongr)

/-- **The distance from the values** of the first one of two coupled equations. A solution `a` of
the second one is carried to `F a`. The coupling term `F (χ a)`, each vector `f` that has a positive
product with `F a`, and the vectors between them are far from the values. -/
theorem exists_le_norm_add {A B N : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ ε₁ > 0, ∀ K : ℝ, 0 ≤ K → ∃ ε > 0, ∀ C : ℝ, 0 ≤ C → ∃ η > 0,
      ∀ {H : Type u} {H' : Type v} {E : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      [NormedAddCommGroup E] {𝒱 : Set (H × E × H)} {𝒜 : Set (H' × H' × H')}
      {F F' : H' →L[ℝ] H} {χ P Q : H' →L[ℝ] H'},
      IsCoupledPair N B ε₁ K ε ε C 𝒱 𝒜 F F' χ P Q → ∀ {a δ b f}, (a, δ, b) ∈ 𝒜 → ‖a‖ ≤ A →
        1 ≤ A * ‖a‖ → ‖δ‖ ≤ η → ‖f‖ ≤ A → 1 ≤ A * ⟪f, F a⟫ → ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ {V c ℓ}, (V, c, ℓ) ∈ 𝒱 → ‖V‖ + ‖c‖ ≤ C * ‖ℓ + (s • F (χ a) + (1 - s) • f)‖ +
            K * ‖s • F (χ a) + (1 - s) • f‖ → η ≤ ‖ℓ + (s • F (χ a) + (1 - s) • f)‖ := by
  obtain ⟨ε₁, hε₁, h⟩ := exists_mul_norm_le.{u, v, w} (A := 4 * N + A ^ 3) (by positivity) hB
  refine ⟨min ε₁ (1 / 4), lt_min hε₁ (by norm_num), fun K hK => ?_⟩
  obtain ⟨ε, hε, h⟩ := h K hK
  refine ⟨min ε (1 / (32 * (N ^ 2 + 1))), lt_min hε (by positivity), fun C hC => ?_⟩
  obtain ⟨η, hη, h⟩ := h C hC
  obtain ⟨m, hm⟩ : ∃ m, m = A + 8 * N ^ 2 * A ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  refine ⟨min (min η 1 / A) (η / (m * (C * A + 1))), lt_min (div_pos (lt_min hη one_pos) hA)
    (by positivity), ?_⟩
  intro H H' E _ _ _ _ _ _ _ 𝒱 𝒜 F F' χ P Q hP a δ b f ha haA hAa hδ hf hfa s hs V c ℓ hV hb
  have ha0 : 0 < ‖a‖ := pos_of_mul_pos_right (one_pos.trans_le hAa) hA.le
  have hδ1 : ‖δ‖ ≤ min η 1 * ‖a‖ := by
    refine hδ.trans ((min_le_left _ _).trans ?_)
    rw [div_le_iff₀ hA, mul_assoc, mul_comm ‖a‖]
    exact le_mul_of_one_le_right (le_min hη.le zero_le_one) hAa
  have hδ2 : ‖δ‖ ≤ ‖a‖ := hδ1.trans (mul_le_of_le_one_left ha0.le (min_le_right _ _))
  have h1 : ‖a‖ ≤ 2 * N * ‖F (χ a)‖ := by
    have k1 := hP.norm_le ha
    have k2 : min ε₁ (1 / 4) * (‖a‖ + ‖δ‖) ≤ 1 / 4 * (‖a‖ + ‖a‖) := by
      gcongr
      exact min_le_right _ _
    linarith
  have h2 : ‖F (χ a)‖ ^ 2 ≤ 2 * ⟪F (χ a), F a⟫ := by
    have k1 := hP.norm_sq_le ha
    have k2 : min ε (1 / (32 * (N ^ 2 + 1))) * (‖a‖ + ‖δ‖) ^ 2 ≤
        1 / (32 * (N ^ 2 + 1)) * (2 * N * ‖F (χ a)‖ + 2 * N * ‖F (χ a)‖) ^ 2 := by
      gcongr
      · exact min_le_right _ _
      · exact hδ2.trans h1
    have k3 : 1 / (32 * (N ^ 2 + 1)) * (2 * N * ‖F (χ a)‖ + 2 * N * ‖F (χ a)‖) ^ 2 =
        N ^ 2 / (N ^ 2 + 1) * (‖F (χ a)‖ ^ 2 / 2) := by
      field_simp
      ring
    have k4 : N ^ 2 / (N ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have k5 := mul_le_mul_of_nonneg_right k4 (by positivity : 0 ≤ ‖F (χ a)‖ ^ 2 / 2)
    linarith
  obtain ⟨v, hv⟩ : ∃ v, s • F (χ a) + (1 - s) • f = v := ⟨_, rfl⟩
  have hva : ⟪v, F a⟫ = s * ⟪F (χ a), F a⟫ + (1 - s) * ⟪f, F a⟫ := by
    rw [← hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hs0 := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hn0 : 0 ≤ ⟪F (χ a), F a⟫ := by linarith [sq_nonneg ‖F (χ a)‖]
  have hf0 : 0 ≤ ⟪f, F a⟫ := (pos_of_mul_pos_right (one_pos.trans_le hfa) hA.le).le
  have h3 : ‖v‖ * ‖a‖ ≤ (4 * N + A ^ 3) * ⟪v, F a⟫ := by
    have k1 : ‖F (χ a)‖ * ‖a‖ ≤ (4 * N + A ^ 3) * ⟪F (χ a), F a⟫ := by
      have k2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (F (χ a)))
      have k3 := mul_le_mul_of_nonneg_left h2 hN
      have k4 : 0 ≤ A ^ 3 * ⟪F (χ a), F a⟫ := by positivity
      linarith
    have k2 : ‖f‖ * ‖a‖ ≤ (4 * N + A ^ 3) * ⟪f, F a⟫ := by
      have k3 := mul_le_mul hf haA ha0.le hA.le
      have k4 := mul_le_mul_of_nonneg_left hfa (by positivity : 0 ≤ A ^ 2)
      have k5 : 0 ≤ 4 * N * ⟪f, F a⟫ := by positivity
      linarith
    rw [hva, ← hv]
    have k3 : ‖s • F (χ a) + (1 - s) • f‖ ≤ s * ‖F (χ a)‖ + (1 - s) * ‖f‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
    have k4 := mul_le_mul_of_nonneg_right k3 ha0.le
    have k5 := mul_le_mul_of_nonneg_left k1 hs0
    have k6 := mul_le_mul_of_nonneg_left k2 hs1
    linarith
  have h4 : 1 ≤ m * ⟪v, F a⟫ := by
    have k1 : 1 ≤ m * ⟪F (χ a), F a⟫ := by
      have k2 : 1 ≤ A * (2 * N * ‖F (χ a)‖) := hAa.trans (by gcongr)
      have k3 := one_le_pow₀ k2 (n := 2)
      have k4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * N ^ 2 * A ^ 2)
      have k5 : 0 ≤ A * ⟪F (χ a), F a⟫ := by positivity
      rw [hm]
      linarith
    have k2 : 1 ≤ m * ⟪f, F a⟫ := by
      have k3 : 0 ≤ 8 * N ^ 2 * A ^ 2 * ⟪f, F a⟫ := by positivity
      rw [hm]
      linarith
    have k5 := mul_le_mul_of_nonneg_left k1 hs0
    have k6 := mul_le_mul_of_nonneg_left k2 hs1
    rw [hva]
    linarith
  rw [hv] at hb ⊢
  have h5 := h (hP.mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) le_rfl) hV ha
    (norm_pos_iff.1 ha0) (hδ1.trans (by gcongr; exact min_le_left _ _))
    (h3.trans (by gcongr; exact le_abs_self _)) hb
  refine (min_le_right _ _).trans (le_trans ?_ h5)
  rw [div_le_iff₀ (by positivity), mul_assoc]
  refine le_mul_of_one_le_right hη.le (h4.trans ?_)
  have k1 : ⟪v, F a⟫ ≤ ‖v‖ * (C * A) := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((hP.norm_apply_le a).1.trans (by gcongr)) (norm_nonneg _))
  have k2 := mul_le_mul_of_nonneg_left k1 hm0.le
  have k3 : 0 ≤ m * ‖v‖ := by positivity
  linarith

end SeibergWitten.VortexSurface
