import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Lemmas.VonNeumann.RelativeDixmier

/-!
# Finitely many elements near a dyadic matrix subalgebra

Let `M` be a von Neumann algebra, `Ξ` a square-summable sequence of vectors with its functional
`vecSum Ξ` (for a trace vector: the trace) and its norm `a ↦ ‖ampApply Ξ a‖` (the trace norm), and
`A n` an increasing sequence of `*`-subalgebras whose union is dense in `M` for that norm.
Suppose that every `A n` is, off a projection `R` of arbitrarily small trace that commutes with
it, contained in the span of a system of `2 ^ k × 2 ^ k` matrix units of `M`.  Then finitely many
elements of `M` are simultaneously as close as we like, in the trace norm, to the span of such a
system.

## Main statements

* `VonNeumannAlgebra.norm_ampApply_lt_of_isStarProjection`: the trace norm of a projection whose
  trace is less than `δ ^ 2` is less than `δ`.
* `VonNeumannAlgebra.exists_dyadic_units_near_of_units`: the statement above.
-/

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A projection whose trace is less than `δ ^ 2` has trace norm less than `δ`. -/
theorem norm_ampApply_lt_of_isStarProjection (Ξ : lp (fun _ : ℕ => H) 2) {R : H →L[ℂ] H}
    (hR : IsStarProjection R) {δ : ℝ} (hδ : 0 < δ) (h : (vecSum Ξ R).re < δ ^ 2) :
    ‖ampApply Ξ R‖ < δ := by
  have h1 : vecSum Ξ R = ((‖ampApply Ξ R‖ ^ 2 : ℝ) : ℂ) := by
    rw [← vecSum_star_mul_self, hR.isSelfAdjoint.star_eq, hR.isIdempotentElem.eq]
  rw [h1, Complex.ofReal_re] at h
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le h

/-- If every member of a chain of `*`-subalgebras, dense in `M` for the trace norm, lies in the
span of a system of dyadic matrix units of `M` off a commuting projection of small trace, then
finitely many elements of `M` are close in the trace norm to the span of one such system: for
`a` in the chain near `x`, the element `(1 - R) * a` of the span is near `x`, because
`‖R * a‖₂ = ‖a * R‖₂ ≤ ‖a‖ * ‖R‖₂` and `‖R‖₂ ^ 2` is the trace of `R`. -/
theorem exists_dyadic_units_near_of_units
    {A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} (hmono : Monotone A)
    (hdense : ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ A n, ‖ampApply Ξ (x - a)‖ < ε)
    (hunits : ∀ (n k₀ : ℕ) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H) (R : H →L[ℂ] H), k₀ ≤ k ∧
        IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧ R ∈ M ∧ IsStarProjection R ∧
        (vecSum Ξ R).re < ε ∧ ∀ a ∈ A n, R * a = a * R ∧ (1 - R) * a ∈ unitsSpan e)
    {m : ℕ} (x : Fin m → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), k₀ ≤ k ∧
      IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧
      ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (x i - y)‖ < ε := by
  choose n a ha hlt using fun i => hdense (x i) (hx i) (ε / 2) (half_pos hε)
  -- one member of the chain holds all the approximants
  set N : ℕ := Finset.univ.sup n with hN
  have haN : ∀ i, a i ∈ A N := fun i => hmono (Finset.le_sup (Finset.mem_univ i)) (ha i)
  -- a common bound for their operator norms
  set C : ℝ := ∑ i, ‖a i‖ + 1 with hC
  have hCpos : 0 < C := by positivity
  have haC : ∀ i, ‖a i‖ ≤ C := fun i => by
    have h := Finset.single_le_sum (f := fun i => ‖a i‖) (fun j _ => norm_nonneg (a j))
      (Finset.mem_univ i)
    linarith
  have hδ : 0 < ε / (2 * C) := by positivity
  obtain ⟨k, e, R, hk, he, hemem, -, hRR, hRlt, hRA⟩ :=
    hunits N k₀ ((ε / (2 * C)) ^ 2) (by positivity)
  have hRnorm : ‖ampApply Ξ R‖ < ε / (2 * C) :=
    norm_ampApply_lt_of_isStarProjection Ξ hRR hδ hRlt
  refine ⟨k, e, hk, he, hemem, fun i => ⟨(1 - R) * a i, (hRA (a i) (haN i)).2, ?_⟩⟩
  have hsplit : x i - (1 - R) * a i = (x i - a i) + a i * R := by
    rw [← (hRA (a i) (haN i)).1]
    noncomm_ring
  have h1 : ‖ampApply Ξ (a i * R)‖ < ε / 2 :=
    calc ‖ampApply Ξ (a i * R)‖ ≤ ‖a i‖ * ‖ampApply Ξ R‖ := norm_ampApply_mul_left_le Ξ _ _
      _ ≤ C * ‖ampApply Ξ R‖ := mul_le_mul_of_nonneg_right (haC i) (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hRnorm hCpos
      _ = ε / 2 := by field_simp
  calc ‖ampApply Ξ (x i - (1 - R) * a i)‖
      = ‖ampApply Ξ (x i - a i) + ampApply Ξ (a i * R)‖ := by rw [hsplit, ampApply_add]
    _ ≤ ‖ampApply Ξ (x i - a i)‖ + ‖ampApply Ξ (a i * R)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hlt i) h1
    _ = ε := add_halves ε

end VonNeumannAlgebra
