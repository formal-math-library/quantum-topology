import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The leading part of the probe matrix

At a transcendental loop value `δ` the matrix of the powers `δ ^ loops` of the matchings of a row
of `n` points is invertible, its inverse being `δ ^ (-n / 2)` times a matrix that is regular and
equal to one at `δ = ∞`. So a matrix whose entries sum products of such inverses over the edges,
times powers of `δ` of at most half the total number of points, is invertible as soon as the
matrix counting the terms of top degree is.
-/

noncomputable section

open Finset Function Polynomial

namespace Canon.TL

open PlanarMatching

variable {K : Type*} [Field K] {δ : K}

variable (δ) in
/-- The powers of the loop value of the matchings of a row closed up two by two. -/
def gramMatrix (n : ℕ) : Matrix (PlanarMatching 0 n) (PlanarMatching 0 n) K :=
  Matrix.of fun D E => δ ^ Gluing.loops (rowMap D) (rowMap E)

/-- The inverse of a transcendental number is transcendental. -/
theorem injective_aeval_inv (hδ : Injective (aeval (R := ℤ) δ)) :
    Injective (aeval (R := ℤ) δ⁻¹) := by
  rw [← transcendental_iff_injective] at hδ ⊢
  exact mt IsAlgebraic.inv_iff.1 hδ

/-- Two matchings of a row of `n` points close up to at most `n / 2` loops, and to as many only
if they are equal. -/
theorem two_mul_loops_rowMap {n : ℕ} (D E : PlanarMatching 0 n) :
    2 * Gluing.loops (rowMap D) (rowMap E) ≤ n ∧
      (2 * Gluing.loops (rowMap D) (rowMap E) = n ↔ D = E) := by
  have h := Gluing.two_mul_loops_le (rowMap_ne D) (rowMap_ne E)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  refine ⟨h, fun he => ?_, ?_⟩
  · by_contra hne
    have := Gluing.two_mul_loops_lt (rowMap_ne D) (rowMap_ne E) (rowMap_injective.ne hne)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · rintro rfl
    simpa using Gluing.two_mul_loops_self (rowMap_involutive D) (rowMap_ne D)

/-- The inverse of the matrix of a row, cleared of its denominator, is polynomial in `δ⁻¹` after
division by `δ⁻¹ ^ (n / 2)`, with the identity as constant part. -/
theorem exists_gramMatrix_inv (hδ : Injective (aeval (R := ℤ) δ)) (n : ℕ) :
    ∃ (q : ℤ[X]) (Q : Matrix (PlanarMatching 0 n) (PlanarMatching 0 n) ℤ[X]),
      q.eval 0 = 1 ∧ (∀ D E, (Q D E).eval 0 = if D = E then 1 else 0) ∧
        ∀ D E, aeval δ⁻¹ q * (gramMatrix δ n)⁻¹ D E = δ⁻¹ ^ (n / 2) * aeval δ⁻¹ (Q D E) := by
  classical
  have hδ0 : δ ≠ 0 := fun h => X_ne_zero (hδ (by simp [h]))
  set P : Matrix (PlanarMatching 0 n) (PlanarMatching 0 n) ℤ[X] :=
    Matrix.of fun D E => X ^ (n / 2 - Gluing.loops (rowMap D) (rowMap E)) with hP
  have hP0 : (evalRingHom (0 : ℤ)).mapMatrix P = 1 := by
    refine Matrix.ext fun D E => ?_
    obtain ⟨hle, hiff⟩ := two_mul_loops_rowMap D E
    simp only [hP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
      eval_pow, eval_X, Matrix.one_apply, zero_pow_eq]
    by_cases hDE : D = E
    · have := hiff.2 hDE
      rw [if_pos (by omega), if_pos hDE]
    · have := mt hiff.1 hDE
      have := Gluing.two_mul_loops_self (rowMap_involutive D) (rowMap_ne D)
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      rw [if_neg (by omega), if_neg hDE]
  have hdet : P.det.eval 0 = 1 := by
    rw [← coe_evalRingHom, RingHom.map_det, hP0, Matrix.det_one]
  refine ⟨P.det, P.adjugate, hdet, fun D E => ?_, ?_⟩
  · have := congrFun₂ (RingHom.map_adjugate (evalRingHom (0 : ℤ)) P) D E
    rw [hP0, Matrix.adjugate_one] at this
    simpa [Matrix.one_apply] using this
  set d := aeval δ⁻¹ P.det with hd
  have hd0 : d ≠ 0 := fun h => by
    have h' := congrArg (Polynomial.eval 0) (injective_aeval_inv hδ (h.trans (map_zero _).symm))
    simp [hdet] at h'
  have hG : gramMatrix δ n = δ ^ (n / 2) • (aeval δ⁻¹).mapMatrix P := by
    refine Matrix.ext fun D E => ?_
    obtain ⟨hle, -⟩ := two_mul_loops_rowMap D E
    simp only [gramMatrix, hP, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, map_pow, aeval_X, smul_eq_mul, inv_pow]
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hδ0), ← pow_add]
    congr 1
    omega
  have hinv : (gramMatrix δ n)⁻¹ =
      (δ⁻¹ ^ (n / 2) * d⁻¹) • (aeval δ⁻¹).mapMatrix P.adjugate := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, Matrix.mul_adjugate, smul_smul]
    refine Matrix.ext fun D E => ?_
    simp only [Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul, map_mul, ← hd]
    split_ifs
    · rw [map_one, mul_one, inv_pow]
      field_simp
    · simp
  intro D E
  rw [hinv, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
  field_simp

/-- A row with two matchings has an even number of points. -/
theorem two_mul_div_two {n : ℕ} (D : PlanarMatching 0 n) : 2 * (n / 2) = n := by
  have := (two_mul_loops_rowMap D D).2.2 rfl
  omega

/-- A sum over pairs of families of matchings of the rows of the edges, weighted by the inverses
of the matrices of the rows and by powers of `δ` of at most half the number of points, gives an
invertible matrix if the count of the diagonal families of top degree does. -/
theorem det_sum_gramMatrix_inv_ne_zero (hδ : Injective (aeval (R := ℤ) δ)) {S E : Type*}
    [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E] (n : S → S → E → ℕ)
    (cyc : ∀ s t, (∀ e, PlanarMatching 0 (n s t e)) → (∀ e, PlanarMatching 0 (n s t e)) → ℕ)
    (hcyc : ∀ s t m m', 2 * cyc s t m m' ≤ ∑ e, n s t e)
    (hlead : (Matrix.of fun s t =>
      ((univ.filter fun m : ∀ e, PlanarMatching 0 (n s t e) =>
        2 * cyc s t m m = ∑ e, n s t e).card : ℤ)).det ≠ 0) :
    (Matrix.of fun s t => ∑ m : ∀ e, PlanarMatching 0 (n s t e),
      ∑ m' : ∀ e, PlanarMatching 0 (n s t e),
        (∏ e, (gramMatrix δ (n s t e))⁻¹ (m e) (m' e)) * δ ^ cyc s t m m').det ≠ 0 := by
  classical
  have hδ0 : δ ≠ 0 := fun h => X_ne_zero (hδ (by simp [h]))
  have hinj := injective_aeval_inv hδ
  choose q Q hq hQ hinv using exists_gramMatrix_inv hδ
  set den : S × S → ℤ[X] := fun p => ∏ e, q (n p.1 p.2 e) with hden
  set c : ℤ[X] := ∏ p, den p with hc
  have hden0 : ∀ p, (den p).eval 0 = 1 := fun p => by simp [hden, eval_prod, hq]
  set P : Matrix S S ℤ[X] := Matrix.of fun s t =>
    (∏ p ∈ univ.erase (s, t), den p) * ∑ m : ∀ e, PlanarMatching 0 (n s t e),
      ∑ m' : ∀ e, PlanarMatching 0 (n s t e), (∏ e, Q (n s t e) (m e) (m' e)) *
        X ^ ((∑ e, n s t e) / 2 - cyc s t m m') with hP
  set M : Matrix S S K := Matrix.of fun s t => ∑ m : ∀ e, PlanarMatching 0 (n s t e),
      ∑ m' : ∀ e, PlanarMatching 0 (n s t e),
        (∏ e, (gramMatrix δ (n s t e))⁻¹ (m e) (m' e)) * δ ^ cyc s t m m' with hM
  have hMP : aeval δ⁻¹ c • M = (aeval δ⁻¹).mapMatrix P := by
    refine Matrix.ext fun s t => ?_
    simp only [hM, hP, hc, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul, map_mul, map_sum, map_pow, map_prod, aeval_X]
    rw [← Finset.mul_prod_erase univ _ (mem_univ (s, t)), mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun m' _ => ?_
    simp only [hden, map_prod]
    rw [mul_comm (∏ e, aeval δ⁻¹ (q (n s t e))), mul_assoc, ← mul_assoc (∏ e, aeval δ⁻¹ (q _)),
      ← prod_mul_distrib]
    simp only [hinv, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [mul_comm (δ⁻¹ ^ _), mul_assoc (∏ e, aeval δ⁻¹ (Q _ _ _))]
    congr 2
    have h2 := hcyc s t m m'
    have h4 : ∑ e, n s t e = 2 * ∑ e, n s t e / 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun e _ => (two_mul_div_two (m e)).symm
    rw [show (∑ e, n s t e) / 2 - cyc s t m m' =
      (∑ e, n s t e / 2) - cyc s t m m' by omega, inv_pow, inv_pow,
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hδ0), eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hδ0),
      ← pow_add]
    congr 1
    omega
  have hP0 : (evalRingHom (0 : ℤ)).mapMatrix P = Matrix.of fun s t =>
      ((univ.filter fun m : ∀ e, PlanarMatching 0 (n s t e) =>
        2 * cyc s t m m = ∑ e, n s t e).card : ℤ) := by
    refine Matrix.ext fun s t => ?_
    simp only [hP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom,
      eval_mul, eval_prod, eval_finsetSum, eval_pow, eval_X, hden0, hQ, prod_const_one, one_mul,
      natCast_card_filter]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_eq_single m (fun m' _ hne => ?_) fun h => absurd (mem_univ m) h]
    · have h2 := hcyc s t m m
      have h4 : ∑ e, n s t e = 2 * ∑ e, n s t e / 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => (two_mul_div_two (m e)).symm
      simp only [if_true, prod_const_one, one_mul, zero_pow_eq]
      split_ifs <;> omega
    · obtain ⟨e, he⟩ := Function.ne_iff.1 hne
      rw [prod_eq_zero (mem_univ e) (if_neg he.symm), zero_mul]
  intro hdet
  apply hlead
  have h1 : aeval δ⁻¹ P.det = 0 := by
    rw [AlgHom.map_det, ← hMP, Matrix.det_smul, show M.det = 0 from hdet, mul_zero]
  rw [← hP0, ← RingHom.map_det, hinj (h1.trans (map_zero _).symm), map_zero]

/-- The eigenvalues `-A^(2k+2) - A^(-(2k+2))` with `k ≥ 1` differ from the loop value
`-A² - A⁻²` when `A` is transcendental. -/
theorem prod_loopValue_sub_ne_zero {A : Kˣ} (hA : Injective (aeval (R := ℤ) (A : K))) (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, ((-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) -
      (-(A : K) ^ (2 * k + 2) - ((A⁻¹ : Kˣ) : K) ^ (2 * k + 2))) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun k hk h => ?_
  have hk : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  have hne : ∀ m : ℕ, 0 < m → (A : K) ^ m - 1 ≠ 0 := fun m hm h => by
    have h' : (X ^ m - 1 : ℤ[X]) = 0 := hA (by simpa using h)
    simpa [eval_sub, hm.ne'] using congrArg (Polynomial.eval 0) h'
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  refine mul_ne_zero (hne (2 * k) (by omega)) (hne (2 * k + 4) (by omega)) ?_
  have h2 : ((A⁻¹ : Kˣ) : K) * A = 1 := by simp
  have h3 : ((A⁻¹ : Kˣ) : K) ^ 2 * (A : K) ^ 2 = 1 := by rw [← mul_pow, h2, one_pow]
  have h4 : ((A⁻¹ : Kˣ) : K) ^ (2 * k + 2) * (A : K) ^ (2 * k + 2) = 1 := by
    rw [← mul_pow, h2, one_pow]
  linear_combination (A : K) ^ (2 * k + 2) * h + (A : K) ^ (2 * k) * h3 - h4

end Canon.TL
