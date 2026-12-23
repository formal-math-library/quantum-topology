import Canon.LinearAlgebra.Matrix.MinimalPolynomial.LinearRecurrence
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial

namespace LinearRecurrence

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- `(a X^n) ⋆ Ψ = a α_n`. -/
theorem starProd_monomial (n : ℕ) (a : R) (Ψ : ℕ → V) : starProd (monomial n a) Ψ = a • Ψ n :=
  sum_monomial_index a (fun j b => b • Ψ j) (zero_smul R _)

/-- The star product is additive in the polynomial. -/
theorem starProd_add (g h : R[X]) (Ψ : ℕ → V) :
    starProd (g + h) Ψ = starProd g Ψ + starProd h Ψ :=
  sum_add_index g h _ (fun _ => zero_smul R _) fun _ a b => add_smul a b _

/-- Characterisation: `X^j ⋆ Ψ = α_j` (the pairing reads `g` as a recurrence polynomial, not
its reversal, and starts at index `0`).
Catalogue: nt-not-star-product-of-a-polynomial-and-a-sequence. -/
theorem starProd_X_pow (j : ℕ) (Ψ : ℕ → V) : starProd (X ^ j : R[X]) Ψ = Ψ j := by
  rw [← monomial_one_right_eq_X_pow, starProd_monomial, one_smul]

/-- `1 ⋆ Ψ = α_0`. -/
theorem starProd_one (Ψ : ℕ → V) : starProd (1 : R[X]) Ψ = Ψ 0 := by
  rw [← pow_zero (X : R[X]), starProd_X_pow]

/-- `X ⋆ Ψ = α_1`. -/
theorem starProd_X (Ψ : ℕ → V) : starProd (X : R[X]) Ψ = Ψ 1 := by
  rw [← pow_one (X : R[X]), starProd_X_pow]

/-- `C a ⋆ Ψ = a α_0`. -/
theorem starProd_C (a : R) (Ψ : ℕ → V) : starProd (C a) Ψ = a • Ψ 0 := by
  rw [← monomial_zero_left, starProd_monomial]

/-- `(C a X) ⋆ Ψ = a α_1`. -/
theorem starProd_C_mul_X (a : R) (Ψ : ℕ → V) : starProd (C a * X) Ψ = a • Ψ 1 := by
  rw [C_mul_X_eq_monomial, starProd_monomial]

/-- Multiplying by `X^i` shifts the sequence by `i`. -/
theorem starProd_X_pow_mul (i : ℕ) (g : R[X]) (Ψ : ℕ → V) :
    starProd (X ^ i * g) Ψ = starProd g fun j => Ψ (j + i) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, starProd_add, starProd_add, hp, hq]
  | monomial n a => rw [X_pow_mul_monomial, starProd_monomial, starProd_monomial]

/-- Degenerate case: the zero sequence is linearly generated, by the empty recurrence (`k = 0`).
Catalogue: nt-def-linear-recurring-sequence. -/
theorem isLinearlyGenerated_zero : IsLinearlyGenerated R (0 : ℕ → V) :=
  ⟨0, Fin.elim0, fun i => by simp⟩

/-- Test (degenerate part): every polynomial, including `1`, generates the zero sequence.
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
theorem isGeneratingPoly_zero_seq (g : R[X]) : IsGeneratingPoly g (0 : ℕ → V) := fun i => by
  simp [starProd, Polynomial.sum_def]

/-- `G(0)` is all of `R[X]`.
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
theorem generatingPolys_zero_seq : generatingPolys R (0 : ℕ → V) = Set.univ :=
  Set.eq_univ_of_forall isGeneratingPoly_zero_seq

/-- Degenerate case: the zero polynomial is a generating polynomial of every sequence.
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
theorem zero_mem_generatingPolys (Ψ : ℕ → V) : (0 : R[X]) ∈ generatingPolys R Ψ := fun i => by
  rw [mul_zero]
  simp [starProd]

end Semiring

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Agreement: on the sequence `(τ^i(β))`, `g ⋆ Ψ = g(τ)(β)` (Mathlib's `aeval`).
Catalogue: nt-not-star-product-of-a-polynomial-and-a-sequence. -/
theorem starProd_iterate (τ : Module.End F V) (β : V) (g : F[X]) :
    starProd g (fun i => (τ ^ i) β) = aeval τ g β :=
  (aeval_endomorphism τ β g).symm

/-- A non-zero constant sequence has `X - 1` as a generating polynomial but not `1`.
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
theorem isGeneratingPoly_const {α : V} (hα : α ≠ 0) :
    IsGeneratingPoly (X - 1 : F[X]) (fun _ => α) ∧ ¬ IsGeneratingPoly (1 : F[X]) fun _ => α := by
  refine ⟨fun i => ?_, fun h => hα ?_⟩
  · rw [starProd_X_pow_mul]
    show starProd (X - 1 : F[X]) (fun _ => α) = 0
    have h := starProd_add (X - 1 : F[X]) 1 fun _ : ℕ => α
    rw [sub_add_cancel, starProd_X, starProd_one] at h
    simpa using h
  · have h0 := h 0
    rwa [pow_zero, one_mul, starProd_one] at h0

/-- Non-instance: `1 ⋆ Ψ = 0` for `Ψ = (0, 1, 0, 0, …)`, but `1` is not a generating polynomial
(`(X · 1) ⋆ Ψ = 1`): the condition is on every shift, not only on `g ⋆ Ψ`.
Catalogue: nt-def-generating-polynomial-of-a-sequence. -/
theorem not_isGeneratingPoly_one_delta :
    ¬ IsGeneratingPoly (1 : ℚ[X]) fun i => if i = 1 then (1 : ℚ) else 0 := fun h => by
  have h1 := h 1
  rw [mul_one, starProd_X_pow] at h1
  simp at h1

/-- `g ⋆ (α^{j+i})_j = g(α) α^i` in an `F`-algebra. -/
theorem starProd_pow_add {E : Type*} [Ring E] [Algebra F E] (α : E) (i : ℕ) (g : F[X]) :
    starProd g (fun j => α ^ (j + i)) = aeval α g * α ^ i := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [starProd_add, hp, hq, map_add, add_mul]
  | monomial n a => rw [starProd_monomial, aeval_monomial, Algebra.smul_def, pow_add, mul_assoc]

/-- Test (Example 18.2): the powers `α^i` of an integral element of an `F`-algebra form a
linearly generated sequence, with the recurrence read off the minimal polynomial of `α`.
Catalogue: nt-def-linear-recurring-sequence. -/
theorem isLinearlyGenerated_pow {E : Type*} [Ring E] [Algebra F E] {α : E}
    (hα : IsIntegral F α) : IsLinearlyGenerated F fun i => α ^ i := by
  have hm := minpoly.monic hα
  refine ⟨(minpoly F α).natDegree, fun j => -(minpoly F α).coeff j, fun i => ?_⟩
  have h := minpoly.aeval F α
  rw [hm.as_sum] at h
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h
  have h' := eq_neg_of_add_eq_zero_left h
  show α ^ ((minpoly F α).natDegree + i) =
    ∑ j : Fin (minpoly F α).natDegree, -(minpoly F α).coeff j • α ^ ((j : ℕ) + i)
  rw [Fin.sum_univ_eq_sum_range (fun j => -(minpoly F α).coeff j • α ^ (j + i)), pow_add, h',
    neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_smul, Algebra.smul_def, pow_add, mul_assoc]

/-- Non-instance: the standard basis vectors `e_0, e_1, …` of `ℕ →₀ ℚ` form no linearly generated
sequence (each `e_k` is independent of `e_0, …, e_{k-1}`).
Catalogue: nt-def-linear-recurring-sequence. -/
theorem not_isLinearlyGenerated_single :
    ¬ IsLinearlyGenerated ℚ fun i => (Finsupp.single i 1 : ℕ →₀ ℚ) := by
  rintro ⟨k, c, h⟩
  have hk : ∀ j : Fin k, (j : ℕ) ≠ k := fun j => j.isLt.ne
  have h1 := congrArg (fun v : ℕ →₀ ℚ => v k) (h 0)
  simp [hk] at h1

/-- Test (Examples 18.2): the powers of an integral element `α` have full rank:
`1, α, …, α^{m-1}` are linearly independent for `m` the degree of the minimal polynomial.
Catalogue: nt-def-full-rank-linearly-generated-sequence. -/
theorem isFullRank_pow {E : Type*} [Ring E] [Algebra F E] {α : E} (hα : IsIntegral F α) :
    IsFullRank F fun i => α ^ i :=
  ⟨minpoly F α, minpoly.ne_zero hα,
    fun i => by rw [starProd_X_pow_mul, starProd_pow_add, minpoly.aeval, zero_mul],
    linearIndependent_pow α⟩

/-- Degenerate case: the zero sequence (minimal polynomial `1`, `m = 0`) has full rank.
Catalogue: nt-def-full-rank-linearly-generated-sequence. -/
theorem isFullRank_zero : IsFullRank F (0 : ℕ → V) :=
  ⟨1, one_ne_zero, isGeneratingPoly_zero_seq 1, by
    rw [natDegree_one]
    exact linearIndependent_empty_type⟩

/-- Non-instance: `α_i = i + 1` in `ℚ` has minimal polynomial `(X - 1)^2`, and `α_0 = 1`,
`α_1 = 2` are linearly dependent in the line `ℚ`: not full rank.
Catalogue: nt-def-full-rank-linearly-generated-sequence. -/
theorem not_isFullRank_succ : ¬ IsFullRank ℚ fun i : ℕ => (i : ℚ) + 1 := by
  rintro ⟨g, hg0, hgen, hli⟩
  rcases Nat.lt_or_ge g.natDegree 2 with hd | hd
  · have hg := eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
    have h0 := hgen 0
    have h1 := hgen 1
    rw [starProd_X_pow_mul, hg, starProd_add, starProd_C_mul_X, starProd_C] at h0 h1
    norm_num at h0 h1
    have ha : g.coeff 1 = 0 := by linarith
    have hb : g.coeff 0 = 0 := by linarith
    exact hg0 (by rw [hg, ha, hb, map_zero, zero_mul, add_zero])
  · have key := Fintype.linearIndependent_iff.mp
      (hli.comp (fun i : Fin 2 => (⟨i, lt_of_lt_of_le i.isLt hd⟩ : Fin g.natDegree))
        fun a b h => Fin.ext (Fin.mk.inj h)) ![2, -1] (by norm_num [Fin.sum_univ_two]) 0
    norm_num at key

/-- Projecting `α_i = (1, i)` in `ℚ × ℚ` to the second coordinate gives `i`; at `i = 3`,
`3` (not `1`, the first coordinate, nor `4`, a shifted index).
Catalogue: nt-con-projected-sequence. -/
theorem projectedSeq_snd_three :
    projectedSeq (LinearMap.snd ℚ ℚ ℚ) (fun i : ℕ => ((1 : ℚ), (i : ℚ))) 3 = 3 := by
  simp [projectedSeq]

/-- Characterisation: a projection commutes with the star product, `g ⋆ Ψ_π = π(g ⋆ Ψ)`.
Catalogue: nt-con-projected-sequence. -/
theorem starProd_projectedSeq (π : Module.Dual F V) (Ψ : ℕ → V) (g : F[X]) :
    starProd g (projectedSeq π Ψ) = π (starProd g Ψ) := by
  simp only [starProd, projectedSeq, Polynomial.sum_def, map_sum, map_smul]

/-- Characterisation: every generating polynomial of `Ψ` generates `Ψ_π`, so `G(Ψ) ⊆ G(Ψ_π)`.
Catalogue: nt-con-projected-sequence. -/
theorem generatingPolys_subset_projectedSeq (π : Module.Dual F V) (Ψ : ℕ → V) :
    generatingPolys F Ψ ⊆ generatingPolys F (projectedSeq π Ψ) := fun g hg i => by
  have hg' : IsGeneratingPoly g Ψ := hg
  show starProd (X ^ i * g) (projectedSeq π Ψ) = 0
  rw [starProd_projectedSeq π Ψ (X ^ i * g), hg' i, map_zero]

end Field

section Scalar

variable {F : Type*} [Field F]

/-- Characterisation: the truncated extended Euclidean loop stops at the first triple whose
remainder has degree `< r*`.
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
theorem extendedEuclidUntil_of_lt {rstar fuel : ℕ} {r s t : F[X]} (b : F[X] × F[X] × F[X])
    (h : r.degree < rstar) : extendedEuclidUntil rstar (fuel + 1) (r, s, t) b = (r, s, t) := by
  simp only [extendedEuclidUntil, h, ↓reduceIte]

/-- Characterisation: otherwise it passes to the next Euclidean triple
`(r, s, t) - q (r', s', t')` with `q = r / r'`.
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
theorem extendedEuclidUntil_of_not_lt {rstar fuel : ℕ} {r s t : F[X]} (b : F[X] × F[X] × F[X])
    (h : ¬ r.degree < rstar) : extendedEuclidUntil rstar (fuel + 1) (r, s, t) b =
      extendedEuclidUntil rstar fuel b
        (r - b.1 * (r / b.1), s - b.2.1 * (r / b.1), t - b.2.2 * (r / b.1)) := by
  simp only [extendedEuclidUntil, h, ↓reduceIte]

/-- On the geometric sequence `q^i` with bound `M = 1` the algorithm returns `X - q`
(not the reversed `1 - qX`, nor the unnormalised `-(X - q)`).
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
theorem minpolyOfInitialSegment_geometric (q : F) :
    minpolyOfInitialSegment 1 (fun i => q ^ i) = X - C q := by
  have hh : ∑ i ∈ Finset.range (2 * 1), C (q ^ i) * (X : F[X]) ^ (2 * 1 - 1 - i) = X + C q := by
    simp [Finset.sum_range_succ]
  have hdiv : (X ^ (2 * 1) : F[X]) / (X + C q) = X - C q := by
    rw [← divByMonic_eq_div _ (monic_X_add_C q)]
    refine (div_modByMonic_unique (X - C q) (C (q ^ 2)) (monic_X_add_C q) ⟨?_, ?_⟩).1
    · rw [map_pow]; ring
    · rw [degree_X_add_C]; exact degree_C_lt
  have h0 : ¬ (X ^ (2 * 1) : F[X]).degree < ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_X_pow]; exact_mod_cast (by norm_num : ¬ (2 * 1 : ℕ) < 1)
  have h1 : ¬ (X + C q : F[X]).degree < ((1 : ℕ) : WithBot ℕ) := by
    rw [degree_X_add_C]; exact_mod_cast lt_irrefl 1
  have h2 : (X ^ (2 * 1) - (X + C q) * (X - C q) : F[X]).degree < ((1 : ℕ) : WithBot ℕ) := by
    rw [show (X ^ (2 * 1) - (X + C q) * (X - C q) : F[X]) = C (q ^ 2) by rw [map_pow]; ring]
    exact_mod_cast degree_C_lt
  have key : (extendedEuclidUntil 1 (2 * 1 + 2) ((X : F[X]) ^ (2 * 1), 1, 0)
      (∑ i ∈ Finset.range (2 * 1), C (q ^ i) * X ^ (2 * 1 - 1 - i), 0, 1)).2.2 = -(X - C q) := by
    rw [hh, show 2 * 1 + 2 = 3 + 1 from rfl, extendedEuclidUntil_of_not_lt _ h0, hdiv,
      extendedEuclidUntil_of_not_lt _ h1, extendedEuclidUntil_of_lt _ h2]
    show (0 : F[X]) - 1 * (X - C q) = -(X - C q)
    ring
  have e : minpolyOfInitialSegment 1 (fun i => q ^ i) =
      (fun t : F[X] => t * C t.leadingCoeff⁻¹) (extendedEuclidUntil 1 (2 * 1 + 2)
        ((X : F[X]) ^ (2 * 1), 1, 0)
        (∑ i ∈ Finset.range (2 * 1), C (q ^ i) * X ^ (2 * 1 - 1 - i), 0, 1)).2.2 := rfl
  rw [e, key]
  show -(X - C q) * C (-(X - C q)).leadingCoeff⁻¹ = X - C q
  rw [leadingCoeff_neg, (monic_X_sub_C q).leadingCoeff, inv_neg, inv_one, map_neg, map_one,
    mul_neg_one, neg_neg]

/-- Degenerate case: on the zero sequence the algorithm returns `1`, the minimal polynomial of
the zero sequence, for every bound `M`.
Catalogue: nt-con-algorithm-computing-the-minimal-polynomial-of-a-scalar-linea. -/
theorem minpolyOfInitialSegment_zero (M : ℕ) : minpolyOfInitialSegment M (0 : ℕ → F) = 1 := by
  have hs : ∑ i ∈ Finset.range (2 * M), C ((0 : ℕ → F) i) * (X : F[X]) ^ (2 * M - 1 - i) = 0 := by
    simp
  have h0 : ¬ ((X : F[X]) ^ (2 * M)).degree < (M : WithBot ℕ) := by
    rw [degree_X_pow]; exact_mod_cast (by omega : ¬ 2 * M < M)
  have h1 : (0 : F[X]).degree < (M : WithBot ℕ) := by
    rw [degree_zero]; exact WithBot.bot_lt_coe M
  have key : (extendedEuclidUntil M (2 * M + 2) ((X : F[X]) ^ (2 * M), 1, 0)
      (∑ i ∈ Finset.range (2 * M), C ((0 : ℕ → F) i) * X ^ (2 * M - 1 - i), 0, 1)).2.2 = 1 := by
    rw [hs, show 2 * M + 2 = (2 * M + 1) + 1 by omega, extendedEuclidUntil_of_not_lt _ h0,
      extendedEuclidUntil_of_lt _ h1]
  have e : minpolyOfInitialSegment M (0 : ℕ → F) =
      (fun t : F[X] => t * C t.leadingCoeff⁻¹) (extendedEuclidUntil M (2 * M + 2)
        ((X : F[X]) ^ (2 * M), 1, 0)
        (∑ i ∈ Finset.range (2 * M), C ((0 : ℕ → F) i) * X ^ (2 * M - 1 - i), 0, 1)).2.2 := rfl
  rw [e, key]
  show (1 : F[X]) * C (1 : F[X]).leadingCoeff⁻¹ = 1
  rw [leadingCoeff_one, inv_one, map_one, mul_one]

end Scalar

end LinearRecurrence

namespace Module.End

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Horner's loop over `0, …, n-1` started at `ν` gives
`Σ_{j<n} a_j τ^j(β) + τ^n(ν)`. -/
theorem foldr_horner (τ : Module.End F V) (β : V) (g : F[X]) (init : V) : ∀ n : ℕ,
    (List.range n).foldr (fun j ν => τ ν + g.coeff j • β) init =
      ∑ j ∈ Finset.range n, g.coeff j • (τ ^ j) β + (τ ^ n) init
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldr_append, foldr_horner τ β g _ n, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, map_add, map_smul, pow_succ, Module.End.mul_apply]
    abel

/-- Characterisation: the just-in-time Horner evaluation computes `g ⋆ (τ^i(β)) = g(τ)(β)`.
Catalogue: nt-con-just-in-time-evaluation-strategy-for-algorithm-mp-applied-to. -/
theorem hornerStar_eq_aeval (τ : Module.End F V) (β : V) (g : F[X]) :
    hornerStar τ β g = aeval τ g β := by
  rw [hornerStar, foldr_horner, map_zero, add_zero, aeval_eq_sum_range]
  simp [LinearMap.sum_apply]

/-- For `g = X + c`, Horner's scheme gives `τ(β) + c β` (coefficients taken from the top
down; the bottom-up order would give `c τ(β) + β`).
Catalogue: nt-con-just-in-time-evaluation-strategy-for-algorithm-mp-applied-to. -/
theorem hornerStar_X_add_C (τ : Module.End F V) (β : V) (c : F) :
    hornerStar τ β (X + C c) = τ β + c • β := by
  simp [hornerStar, List.range_succ, coeff_X, coeff_C]

/-- Agreement: the just-in-time projections are the first `n` terms of the projected sequence
`(π(τ^i(β)))_i`.
Catalogue: nt-con-just-in-time-evaluation-strategy-for-algorithm-mp-applied-to. -/
theorem iterateProjections_eq (τ : Module.End F V) (π : Module.Dual F V) :
    ∀ (n : ℕ) (β : V), iterateProjections τ π n β =
      (List.range n).map (LinearRecurrence.projectedSeq π fun i => (τ ^ i) β)
  | 0, _ => rfl
  | n + 1, β => by
    rw [iterateProjections, iterateProjections_eq τ π n (τ β), List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp [LinearRecurrence.projectedSeq, pow_succ]

/-- Characterisation (correctness): if `φ(τ)(δ) = 0` and `φ(0) ≠ 0`, the output `γ` solves
`τ(γ) = δ`.
Catalogue: nt-con-algorithm-for-solving-when-is-bijective. -/
theorem wiedemannSolve_spec (τ : Module.End F V) (δ : V) {φ : F[X]} (hφ : aeval τ φ δ = 0)
    (h0 : φ.coeff 0 ≠ 0) : τ (wiedemannSolve τ δ φ) = δ := by
  rw [← X_mul_divX_add φ, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply] at hφ
  rw [wiedemannSolve, map_smul, hornerStar_eq_aeval, eq_neg_of_add_eq_zero_left hφ, neg_smul,
    smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- For `τ = 2` on `ℚ`, `δ = 1` and `φ = X - 2`, the output is `γ = 1/2`.
Catalogue: nt-con-algorithm-for-solving-when-is-bijective. -/
theorem wiedemannSolve_two :
    wiedemannSolve ((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) (1 : ℚ) (X - C 2) = 1 / 2 := by
  have h := wiedemannSolve_spec ((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) (1 : ℚ)
    (φ := (X - C 2 : ℚ[X])) (by simp [Module.algebraMap_end_apply, LinearMap.smul_apply])
    (by simp)
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h
  linarith

/-- Characterisation (correctness): if `φ(τ)(β) = 0` and the attempt returns `γ`, then
`τ(γ) = 0`.
Catalogue: nt-con-algorithm-for-finding-a-non-zero-element-of-ker-when-is-not. -/
theorem wiedemannKernelAttempt_spec [DecidableEq F] (τ : Module.End F V) (β : V) {φ : F[X]}
    (hφ : aeval τ φ β = 0) {γ : V} (h : wiedemannKernelAttempt τ β φ = some γ) : τ γ = 0 := by
  unfold wiedemannKernelAttempt at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  rw [← X_mul_divX_add φ, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, h0, zero_smul, add_zero] at hφ
  rw [hornerStar_eq_aeval]
  exact hφ

/-- For `τ = 0` on `ℚ`, `β = 1` and `φ = X` (the minimal polynomial of `(1, 0, 0, …)`),
the attempt succeeds with the kernel vector `γ = 1`.
Catalogue: nt-con-algorithm-for-finding-a-non-zero-element-of-ker-when-is-not. -/
theorem wiedemannKernelAttempt_zero_X :
    wiedemannKernelAttempt (0 : Module.End ℚ ℚ) 1 X = some 1 := by
  have hX : divX (X : ℚ[X]) = 1 := by
    ext n
    rw [coeff_divX, coeff_X, coeff_one]
    by_cases hn : n = 0 <;> simp [hn]
  rw [wiedemannKernelAttempt, if_pos coeff_X_zero, hX, hornerStar_eq_aeval]
  simp

/-- Non-instance: when `φ(0) ≠ 0` the vector `β` is bad and the attempt returns nothing.
Catalogue: nt-con-algorithm-for-finding-a-non-zero-element-of-ker-when-is-not. -/
theorem wiedemannKernelAttempt_eq_none [DecidableEq F] (τ : Module.End F V) (β : V) {φ : F[X]}
    (h0 : φ.coeff 0 ≠ 0) : wiedemannKernelAttempt τ β φ = none := by
  simp [wiedemannKernelAttempt, h0]

end Module.End
