import Canon.Lemmas.SUnitEquation.Chain
import Canon.Lemmas.SUnitEquation.Determinant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The parametric theorem from the gap theorem

Let `L` be a system of linear forms with integer coefficients, one square system of non-zero
determinant for each place in `S` or infinite, and let `c` be exponents of sum `0`.  The gap
theorem says that for `Q` large a minimal chain of the box `Q ^ c` whose minima of two
consecutive indices differ by a factor `Q ^ (-δ)` has the span of its points up to the gap in
one of finitely many proper subspaces.

This file deduces the parametric theorem: for `θ > 0` and `Q` large the non-zero `S`-integral
points of the box `Q ^ (c - θ)` lie in finitely many proper subspaces.  Such a point has gauge
at most `Q ^ (-θ)` in the box `Q ^ c`, so the first minimum of a chain is that small, while the
product of all the minima is bounded below, because the box has volume `1`.  Hence two
consecutive minima, the second of them larger than `Q ^ (-θ)`, differ by the factor `Q ^ (-δ)`,
`δ = θ / (2 M)`, and the point lies in the span of the chain up to that gap.

## Main statements

* `SUnitEquation.exists_finset_of_inBox_of_gap`: the parametric theorem, from the gap theorem
  for the system `L`.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι]

/-- A non-zero `S`-integral point of a box enlarged by `t` lies in the span of the points of a
minimal chain before any point whose minimum exceeds `t`. -/
theorem MinimalChain.mem_flag_of_lt {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ}
    (ch : MinimalChain L A) {x : ι → K} {t : ℝ} (hx : InBox L A t x)
    {k : Fin (Fintype.card ι)} (hk : t < ch.mu k) : x ∈ ch.flag k := by
  by_contra hmem
  exact absurd (ch.le_of_notMem k x t hx hmem) (not_le.mpr hk)

/-- The first minimum of a minimal chain is at most the gauge of any non-zero `S`-integral
point. -/
theorem MinimalChain.mu_le_of_ne_zero {L : Place K S → Matrix ι ι ℤ} {A : Place K S → ι → ℝ}
    (ch : MinimalChain L A) {x : ι → K} {t : ℝ} (hx : InBox L A t x) (hx0 : x ≠ 0)
    {k : Fin (Fintype.card ι)} (hk : (k : ℕ) = 0) : ch.mu k ≤ t := by
  refine ch.le_of_notMem k x t hx fun hmem => hx0 ?_
  have hempty : {j : Fin (Fintype.card ι) | j < k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun j hj => by
      have : (j : ℕ) < k := hj
      omega
  rw [hempty, Set.image_empty, Submodule.span_empty] at hmem
  exact (Submodule.mem_bot K).mp hmem

/-- If a finite sequence starts below `τ` and no term above `τ` is at least `ρ` times the
previous one, then the term of index `k` is at most `ρ ^ k * τ`. -/
private theorem le_pow_mul_of_no_gap {M : ℕ} (μ : Fin M → ℝ) {τ ρ : ℝ} (hτ : 0 ≤ τ)
    (hρ : 1 ≤ ρ) (h0 : ∀ k : Fin M, (k : ℕ) = 0 → μ k ≤ τ)
    (hstep : ∀ k k' : Fin M, (k : ℕ) + 1 = k' → τ < μ k' → μ k' < ρ * μ k) (k : Fin M) :
    μ k ≤ ρ ^ (k : ℕ) * τ := by
  obtain ⟨n, hn⟩ := k
  induction n with
  | zero => simpa using h0 ⟨0, hn⟩ rfl
  | succ n ih =>
    have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
    by_cases hlt : τ < μ ⟨n + 1, hn⟩
    · have h1 := hstep ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl hlt
      have h2 := ih (by omega)
      calc μ ⟨n + 1, hn⟩ ≤ ρ * μ ⟨n, by omega⟩ := h1.le
        _ ≤ ρ * (ρ ^ n * τ) := mul_le_mul_of_nonneg_left h2 hρ0
        _ = ρ ^ (n + 1) * τ := by ring
    · calc μ ⟨n + 1, hn⟩ ≤ τ := not_lt.mp hlt
        _ = 1 * τ := (one_mul τ).symm
        _ ≤ ρ ^ (n + 1) * τ := mul_le_mul_of_nonneg_right (one_le_pow₀ hρ) hτ

/-- **Parametric subspace theorem for integer forms, from the gap theorem.** Let the system `L`
of forms of non-zero determinants satisfy the gap theorem for the exponents `c` of sum `0`
(`hgap`).  Then for `θ > 0` and `Q` large the non-zero `S`-integral points `x` with
`|L_{v,i}(x)|_v ≤ Q ^ (c v i - θ)` lie in finitely many proper subspaces. -/
theorem exists_finset_of_inBox_of_gap [DecidableEq ι] [Nontrivial ι]
    (L : Place K S → Matrix ι ι ℤ) (hL : ∀ v, (L v).det ≠ 0) (c : Place K S → ι → ℝ)
    (hc : ∑ v, ∑ i, c v i = 0) {θ : ℝ} (hθ : 0 < θ)
    (hgap : ∀ δ : ℝ, 0 < δ → ∀ (p : ℕ) (k k' : Fin (Fintype.card ι)), (k : ℕ) + 1 = p →
      (k' : ℕ) = p →
      ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
        ∀ Q : ℝ, Q₀ ≤ Q → ∀ ch : MinimalChain L (fun v i => Q ^ c v i),
          ch.mu k ≤ Q ^ (-δ) * ch.mu k' → ∃ T ∈ 𝒯, ch.flag p ≤ T) :
    ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ x : ι → K, x ≠ 0 →
        InBox L (fun v i => Q ^ (c v i - θ)) 1 x → ∃ T ∈ 𝒯, x ∈ T := by
  obtain ⟨c₁, hc₁, hdet⟩ := exists_pos_le_of_linearIndependent L hL
  set M := Fintype.card ι with hM
  set s := Fintype.card (Place K S) with hs
  have hM1 : 1 < M := Fintype.one_lt_card
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hs0 : 0 < s := Fintype.card_pos
  -- the size of the gap and the exponent of the contradiction
  set δ : ℝ := θ / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  set e : ℝ := θ / 2 * M * s with he
  have he0 : 0 < e := by
    have : (0 : ℝ) < s := by exact_mod_cast hs0
    positivity
  -- the finitely many subspaces of the gap theorem, one family for each position of the gap
  have hgap' : ∀ k' : Fin M, ∃ Q₀ : ℝ, ∃ 𝒯 : Finset (Submodule K (ι → K)),
      (∀ T ∈ 𝒯, T ≠ ⊤) ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ch : MinimalChain L (fun v i => Q ^ c v i),
        ∀ k : Fin M, (k : ℕ) + 1 = k' → ch.mu k ≤ Q ^ (-δ) * ch.mu k' →
        ∃ T ∈ 𝒯, ch.flag k' ≤ T := by
    intro k'
    by_cases h0 : (k' : ℕ) = 0
    · exact ⟨0, ∅, by simp, fun Q _ ch k hk => by omega⟩
    · obtain ⟨Q₀, 𝒯, h𝒯, h⟩ := hgap δ hδ0 (k' : ℕ) ⟨(k' : ℕ) - 1, by omega⟩ k'
        (by simp only; omega) rfl
      refine ⟨Q₀, 𝒯, h𝒯, fun Q hQ ch k hk hmu => h Q hQ ch ?_⟩
      have hkk : k = ⟨(k' : ℕ) - 1, by omega⟩ := Fin.ext (by simp only; omega)
      rwa [← hkk]
  choose Q₁ 𝒯 h𝒯 hgap' using hgap'
  refine ⟨max 2 (c₁ ^ (-1 / e) + 1) + ∑ k', |Q₁ k'|, Finset.univ.biUnion 𝒯, ?_, ?_⟩
  · intro T hT
    obtain ⟨k', -, hk'⟩ := Finset.mem_biUnion.mp hT
    exact h𝒯 k' T hk'
  intro Q hQ x hx0 hx
  have hsum : 0 ≤ ∑ k', |Q₁ k'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans ((le_add_of_nonneg_right hsum).trans hQ)
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQc : c₁ ^ (-1 / e) < Q :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans ((le_add_of_nonneg_right hsum).trans hQ))
  have hQk : ∀ k', Q₁ k' ≤ Q := fun k' =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k')).trans ((le_add_of_nonneg_left (by positivity)).trans hQ))
  -- a minimal chain of the box `Q ^ c`, of volume `1`
  have hA : ∀ (v : Place K S) (i : ι), 0 < Q ^ c v i := fun v i => Real.rpow_pos_of_pos hQ0 _
  obtain ⟨ch⟩ := nonempty_minimalChain L hL (fun v i => Q ^ c v i) hA
  have hvol : ∏ v, ∏ i, Q ^ c v i = 1 := by
    simp_rw [← Real.rpow_sum_of_pos hQ0]
    rw [hc, Real.rpow_zero]
  -- the point has gauge at most `Q ^ (-θ)` in this box
  have hx' : InBox L (fun v i => Q ^ c v i) (Q ^ (-θ)) x := by
    refine ⟨hx.1, fun v i => ?_⟩
    have h : formAbv L v i x ≤ 1 * Q ^ (c v i - θ) := hx.2 v i
    rw [one_mul, sub_eq_neg_add, Real.rpow_add hQ0] at h
    exact h
  by_contra hcon
  replace hcon : ∀ T ∈ Finset.univ.biUnion 𝒯, x ∉ T := fun T hT hxT => hcon ⟨T, hT, hxT⟩
  -- no gap above `Q ^ (-θ)`: all the minima are small
  have hτ : 0 ≤ Q ^ (-θ) := (Real.rpow_pos_of_pos hQ0 _).le
  have hρ : 1 ≤ Q ^ δ := Real.one_le_rpow hQ1 hδ0.le
  have hstep : ∀ k k' : Fin M, (k : ℕ) + 1 = k' → Q ^ (-θ) < ch.mu k' →
      ch.mu k' < Q ^ δ * ch.mu k := by
    intro k k' hk hlt
    by_contra hge
    rw [not_lt] at hge
    have hmu : ch.mu k ≤ Q ^ (-δ) * ch.mu k' := by
      rw [Real.rpow_neg hQ0.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hQ0 _)]
      exact hge
    obtain ⟨T, hT, hle⟩ := hgap' k' Q (hQk k') ch k hk hmu
    exact hcon T (Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hT⟩)
      (hle (ch.mem_flag_of_lt hx' hlt))
  have hall : ∀ k : Fin M, ch.mu k ≤ Q ^ (-(θ / 2)) := by
    intro k
    have h1 := le_pow_mul_of_no_gap ch.mu hτ hρ
      (fun k hk => ch.mu_le_of_ne_zero hx' hx0 hk) hstep k
    have h2 : (Q ^ δ) ^ (k : ℕ) ≤ (Q ^ δ) ^ M := pow_le_pow_right₀ hρ k.2.le
    have h3 : (Q ^ δ) ^ M * Q ^ (-θ) = Q ^ (-(θ / 2)) := by
      rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_add hQ0]
      congr 1
      rw [hδ]
      field_simp
      ring
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hτ).trans h3.le)
  -- against the determinant bound
  have hprod : ∏ k, ch.mu k ≤ (Q ^ (-(θ / 2))) ^ M := by
    have := Finset.prod_le_prod (s := Finset.univ) (fun k _ => (ch.mu_pos hL hA k).le)
      (fun k _ => hall k)
    simpa [hM] using this
  have hlow := hdet _ hA ch.pt ch.mu ch.linearIndependent ch.inBox
  rw [hvol, mul_one] at hlow
  have hup : (∏ k, ch.mu k) ^ s ≤ Q ^ (-e) := by
    calc (∏ k, ch.mu k) ^ s ≤ ((Q ^ (-(θ / 2))) ^ M) ^ s :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => (ch.mu_pos hL hA k).le) hprod s
      _ = Q ^ (-e) := by
          rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_mul_natCast hQ0.le]
          congr 1
          rw [he]
          ring
  have hsmall : Q ^ (-e) < c₁ := by
    have h1 : Q ^ (-e) < (c₁ ^ (-1 / e)) ^ (-e) :=
      Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hc₁ _) hQc (neg_lt_zero.mpr he0)
    have h2 : (c₁ ^ (-1 / e)) ^ (-e) = c₁ := by
      rw [← Real.rpow_mul hc₁.le]
      have : -1 / e * -e = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  exact absurd (hlow.trans hup) (not_le.mpr hsmall)

end SUnitEquation
