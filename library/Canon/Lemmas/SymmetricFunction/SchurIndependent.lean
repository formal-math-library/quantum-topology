/-
The Schur functions are homogeneous and linearly independent.
-/
import Canon.Lemmas.Young.AlcoveResidues
import Canon.SymmetricFunction.Schur
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Linarith

/-!
# Independence of the Schur functions

Give the monomial `h_(a₀) h_(a₁) ⋯` the weight `∑ aᵢ²`.  In the determinant of Jacobi and Trudi of
`μ` the diagonal term `h_(μ₀) h_(μ₁) ⋯` has the weight `∑ μᵢ²` and, the rows decreasing, every
other term has a larger one.  As the monomial determines the rows of `μ`, the Schur functions are
linearly independent over every commutative ring.

## Main results

* `SymmetricFunction.coeff_schur`: the coefficients at the diagonal monomials.
* `SymmetricFunction.linearIndependent_schur`: independence.
-/

noncomputable section

open Finset MvPolynomial

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- The exponents of the monomial `h_a`. -/
def completeExponent (a : ℤ) : ℕ →₀ ℕ :=
  if 0 < a then Finsupp.single (a.toNat - 1) 1 else 0

/-- The weight `∑ aᵢ²` of a monomial `h_(a₀) h_(a₁) ⋯`. -/
def squareWeight : (ℕ →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun j => (Nat.castAddMonoidHom ℤ).comp
    (AddMonoidHom.mulRight ((j + 1) ^ 2))

/-- The number of factors `h_a` with `a > c` of a monomial. -/
def countAbove (c : ℕ) : (ℕ →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom fun j => if c ≤ j then AddMonoidHom.id ℕ else 0

/-- The monomial `h_a` has the weight `a ^ 2`. -/
theorem squareWeight_completeExponent {a : ℤ} (ha : 0 ≤ a) :
    squareWeight (completeExponent a) = a ^ 2 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [completeExponent]
  · rw [completeExponent, if_pos (by omega), squareWeight, Finsupp.liftAddHom_apply_single]
    simp only [Int.toNat_natCast, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, one_mul,
      Nat.coe_castAddMonoidHom]
    rw [Nat.sub_add_cancel hk]
    push_cast
    rfl

/-- The monomial `h_k` has one factor above `c` exactly when `c < k`. -/
theorem countAbove_completeExponent (c k : ℕ) :
    countAbove c (completeExponent k) = if c < k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [completeExponent]
  · rw [completeExponent, if_pos (by omega), countAbove, Finsupp.liftAddHom_apply_single,
      Int.toNat_natCast]
    by_cases hc : c < k
    · rw [if_pos (by omega), if_pos hc]
      rfl
    · rw [if_neg (by omega), if_neg hc]
      rfl

/-- The exponents of the diagonal term of the determinant of a diagram. -/
def rowExponent (μ : YoungDiagram) : ℕ →₀ ℕ :=
  ∑ i : Fin (μ.colLen 0), completeExponent (μ.rowLen i)

/-- The diagonal term has the sum of the squares of the rows as weight. -/
theorem squareWeight_rowExponent (μ : YoungDiagram) :
    squareWeight (rowExponent μ) = ∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) ^ 2 := by
  rw [rowExponent, map_sum]
  exact Finset.sum_congr rfl fun i _ => squareWeight_completeExponent (Int.natCast_nonneg _)

/-- The numbers of factors above each degree are the lengths of the columns. -/
theorem countAbove_rowExponent (c : ℕ) (μ : YoungDiagram) :
    countAbove c (rowExponent μ) = μ.colLen c := by
  rw [rowExponent, map_sum]
  simp only [countAbove_completeExponent]
  rw [Finset.sum_boole, Nat.cast_id]
  have hle : μ.colLen c ≤ μ.colLen 0 := μ.colLen_anti 0 c (Nat.zero_le c)
  have h : (Finset.univ.filter fun i : Fin (μ.colLen 0) => c < μ.rowLen i) =
      Finset.univ.filter fun i : Fin (μ.colLen 0) => (i : ℕ) < μ.colLen c := by
    refine Finset.filter_congr fun i _ => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  rw [h, Fin.card_filter_val_lt, min_eq_right hle]

/-- A diagram is determined by the exponents of its diagonal term. -/
theorem rowExponent_injective : Function.Injective rowExponent := fun μ ν h => by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.mem_iff_lt_colLen, ← countAbove_rowExponent, h, countAbove_rowExponent]

/-- A product of complete functions is a monomial, or zero when an index is negative. -/
theorem prod_complete {ι : Type*} [Fintype ι] (a : ι → ℤ) :
    ∏ i, complete R (a i) =
      if ∀ i, 0 ≤ a i then monomial (∑ i, completeExponent (a i)) 1 else 0 := by
  split_ifs with h
  · rw [monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [complete, if_neg (not_lt.2 (h i)), completeExponent]
    by_cases h0 : a i = 0
    · rw [if_pos h0, if_neg (by omega)]
      rfl
    · rw [if_neg h0, if_pos (by have := h i; omega)]
      rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [complete, if_pos hi])

/-- The terms off the diagonal weigh more. -/
theorem squareWeight_lt_of_ne_one (μ : YoungDiagram) {σ : Equiv.Perm (Fin (μ.colLen 0))}
    (hσ : σ ≠ 1) (hnn : ∀ i : Fin (μ.colLen 0), 0 ≤ (μ.rowLen i : ℤ) - (i : ℕ) + (σ i : ℕ)) :
    squareWeight (rowExponent μ) <
      squareWeight (∑ i : Fin (μ.colLen 0),
        completeExponent ((μ.rowLen i : ℤ) - (i : ℕ) + (σ i : ℕ))) := by
  rw [squareWeight_rowExponent, map_sum,
    Finset.sum_congr rfl fun i _ => squareWeight_completeExponent (hnn i)]
  have hanti : Antivary (fun i : Fin (μ.colLen 0) => (μ.rowLen i : ℤ))
      fun i : Fin (μ.colLen 0) => ((i : ℕ) : ℤ) := fun i j hij => by
    simp only [Nat.cast_lt] at hij
    simp only [Nat.cast_le]
    exact μ.rowLen_anti _ _ hij.le
  have h1 : ∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) * ((i : ℕ) : ℤ) ≤
      ∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) * ((σ i : ℕ) : ℤ) := by
    simpa only [smul_eq_mul] using hanti.sum_smul_le_sum_smul_comp_perm (σ := σ)
  have h2 : 0 < ∑ i : Fin (μ.colLen 0), (((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hall
      exact hσ (Equiv.ext fun i => not_not.1 fun hi => hall ⟨i, hi⟩)
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    have : ((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ 0 := by
      intro e
      exact hi (Fin.ext (by omega))
    positivity
  have h3 : ∑ i : Fin (μ.colLen 0), ((μ.rowLen i : ℤ) - (i : ℕ) + (σ i : ℕ)) ^ 2 =
      (∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) ^ 2) +
        2 * ((∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) * ((σ i : ℕ) : ℤ)) -
          ∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℤ) * ((i : ℕ) : ℤ)) +
        ∑ i : Fin (μ.colLen 0), (((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **The coefficient of the diagonal monomial of `μ` in `s_ν`**, when `ν` weighs at least as
much as `μ`. -/
theorem coeff_schur (μ ν : YoungDiagram) [Decidable (ν = μ)]
    (h : squareWeight (rowExponent μ) ≤ squareWeight (rowExponent ν)) :
    (schur R ν).coeff (rowExponent μ) = if ν = μ then 1 else 0 := by
  classical
  rw [schur, ← Matrix.det_transpose, Matrix.det_apply', coeff_sum]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, sub_add_cancel]
    rw [prod_complete, if_pos fun i => Int.natCast_nonneg _, coeff_monomial]
    exact if_congr rowExponent_injective.eq_iff rfl rfl
  · intro σ _ hσ
    rw [prod_complete]
    split_ifs with hnn
    · rw [← map_intCast (C : R →+* MvPolynomial ℕ R), coeff_C_mul, coeff_monomial,
        if_neg fun e => ?_, mul_zero]
      have := squareWeight_lt_of_ne_one ν hσ hnn
      rw [e] at this
      exact lt_irrefl _ (lt_of_le_of_lt h this)
    · rw [mul_zero, coeff_zero]

variable (R) in
/-- **The Schur functions are linearly independent.** -/
theorem linearIndependent_schur : LinearIndependent R (schur R) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum μ hμ
  by_contra hg
  obtain ⟨μ', hμ', hmin⟩ := Finset.exists_min_image (s.filter fun ν => g ν ≠ 0)
    (fun ν => squareWeight (rowExponent ν)) ⟨μ, Finset.mem_filter.2 ⟨hμ, hg⟩⟩
  refine (Finset.mem_filter.1 hμ').2 ?_
  have h := congrArg (coeff (rowExponent μ')) hsum
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single_of_mem μ' (Finset.mem_filter.1 hμ').1,
    coeff_smul, coeff_schur μ' μ' le_rfl, if_pos rfl, smul_eq_mul, mul_one] at h
  · exact h
  intro ν hν hne
  by_cases hgν : g ν = 0
  · rw [hgν, zero_smul, coeff_zero]
  · rw [coeff_smul, coeff_schur μ' ν (hmin ν (Finset.mem_filter.2 ⟨hν, hgν⟩)), if_neg hne,
      smul_zero]

end SymmetricFunction
