import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# MacMahon's master theorem for a nilpotent matrix

For a square matrix with entries in an ideal whose `K`-th power vanishes, the sum over exponents
`e` of the coefficient of `y ^ e` in the product of the linear forms of the rows, each to the power
of its exponent, is inverse to `det (1 - M)`. The proof eliminates one variable at a time.
-/

namespace Canon.FiniteType.WKnot

open Finset

variable {R : Type*} [CommRing R]

/-- The sums `∑ (i + j).choose j * a ^ i` are the powers of the geometric sum. -/
theorem sum_choose_mul_pow {a : R} {K : ℕ} (ha : a ^ K = 0) :
    ∀ j : ℕ, ∑ i ∈ range K, ((i + j).choose j : R) * a ^ i = (∑ i ∈ range K, a ^ i) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have h : ∑ i ∈ range K, ((i + (j + 1)).choose (j + 1) : R) * a ^ i * (1 - a) =
        ∑ i ∈ range K, ((i + j).choose j : R) * a ^ i := by
      have tele : ∀ L : ℕ, ∑ i ∈ range L, ((i + (j + 1)).choose (j + 1) : R) * a ^ i * (1 - a) =
          ∑ i ∈ range L, ((i + j).choose j : R) * a ^ i - ((L + j).choose (j + 1) : R) * a ^ L := by
        intro L
        induction L with
        | zero => simp
        | succ L ih =>
          rw [sum_range_succ, sum_range_succ, ih]
          have e : ((L + (j + 1)).choose (j + 1) : R) =
              (L + j).choose j + (L + j).choose (j + 1) := by
            rw [← Nat.cast_add, ← Nat.choose_succ_succ, ← Nat.add_assoc]
          rw [show L + 1 + j = L + (j + 1) by omega, e, pow_succ]
          ring
      rw [tele, ha, mul_zero, sub_zero]
    have hu : (1 - a) * ∑ i ∈ range K, a ^ i = 1 := by rw [mul_neg_geom_sum, ha, sub_zero]
    calc ∑ i ∈ range K, ((i + (j + 1)).choose (j + 1) : R) * a ^ i
        = (∑ i ∈ range K, ((i + (j + 1)).choose (j + 1) : R) * a ^ i * (1 - a)) *
            ∑ i ∈ range K, a ^ i := by rw [← sum_mul, mul_assoc, hu, mul_one]
      _ = _ := by rw [h, sum_choose_mul_pow ha j, pow_succ (_ : R) (j + 1)]

/-- Summing out one variable: `∑ₙ [Xⁿ] (a X + r)ⁿ G` is `G (r u) u` with `u = 1 / (1 - a)`. -/
theorem sum_coeff_mul_pow {J : Ideal R} {K : ℕ} (hJ : J ^ K = ⊥) {a r : R} (ha : a ∈ J)
    (hr : r ∈ J) (G : Polynomial R) :
    ∑ m ∈ range K, ((Polynomial.C a * Polynomial.X + Polynomial.C r) ^ m * G).coeff m =
      G.eval (r * ∑ i ∈ range K, a ^ i) * ∑ i ∈ range K, a ^ i := by
  have hz : ∀ i j, K ≤ i + j → a ^ i * r ^ j = 0 := fun i j h => by
    have := Ideal.pow_le_pow_right h
      (pow_add J i j ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow ha i) (Ideal.pow_mem_pow hr j))
    rwa [hJ, Ideal.mem_bot] at this
  have haK : a ^ K = 0 := by simpa using hz K 0 le_rfl
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, Polynomial.coeff_add, sum_add_distrib, hp, hq, Polynomial.eval_add,
      add_mul]
  | monomial j c =>
    have hcoeff : ∀ m, ((Polynomial.C a * Polynomial.X + Polynomial.C r) ^ m *
        Polynomial.monomial j c).coeff m =
        if j ≤ m then c * ((m.choose j : R) * a ^ (m - j) * r ^ j) else 0 := fun m => by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow',
        Polynomial.coeff_mul_C]
      split_ifs with h
      · rw [add_pow, Polynomial.finsetSum_coeff, sum_eq_single (m - j)]
        · rw [Nat.sub_sub_self h, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
            ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
            Polynomial.coeff_C_mul_X_pow, if_pos rfl, Nat.choose_symm h]
          ring
        · intro i _ hi
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
            Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow,
            if_neg (Ne.symm hi)]
          simp
        · intro h'
          exact absurd (mem_range.2 (by omega)) h'
      · rfl
    simp only [hcoeff, Polynomial.eval_monomial]
    rw [← sum_filter, mul_pow, mul_assoc c, mul_assoc (r ^ j), ← pow_succ,
      ← sum_choose_mul_pow haK j, mul_sum, mul_sum]
    refine sum_bij_ne_zero (fun m _ _ => m - j) ?_ ?_ ?_ ?_
    · intro m hm _
      simp only [mem_filter, mem_range] at hm ⊢
      omega
    · intro m hm _ m' hm' _ h
      simp only [mem_filter, mem_range] at hm hm'
      omega
    · intro i hi hne
      simp only [mem_range] at hi
      have hlt : i + j < K := by
        by_contra hge
        refine hne ?_
        rw [show c * (r ^ j * (((i + j).choose j : R) * a ^ i)) =
          c * ((i + j).choose j : R) * (a ^ i * r ^ j) by ring, hz i j (by omega), mul_zero]
      refine ⟨i + j, by simp [hlt], ?_, by simp⟩
      rw [Nat.add_sub_cancel]
      intro e; exact hne (by linear_combination e)
    · intro m hm _
      simp only [mem_filter, mem_range] at hm
      rw [show m - j + j = m by omega]
      ring

variable {d : ℕ}

/-- The linear form of a row. -/
noncomputable def rowForm {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j

/-- The term of the master sum with exponents `e`. -/
noncomputable def masterTerm {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (e : ι → ℕ) : R :=
  (∏ i, rowForm M i ^ e i).coeff (Finsupp.equivFunOnFinite.symm e)

/-- The sum over the exponents below `K`. -/
noncomputable def masterSum (K : ℕ) (M : Matrix (Fin d) (Fin d) R) : R :=
  ∑ e ∈ Fintype.piFinset fun _ : Fin d => range K, masterTerm M e

/-- The matrix left when the first variable is summed out. -/
noncomputable def eliminate (K : ℕ) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun b c => M b.succ c.succ + M b.succ 0 * (∑ i ∈ range K, M 0 0 ^ i) * M 0 c.succ

theorem masterSum_eliminate {J : Ideal R} {K : ℕ} (hJ : J ^ K = ⊥)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (hM : ∀ i j, M i j ∈ J) :
    masterSum K M = (∑ i ∈ range K, M 0 0 ^ i) * masterSum K (eliminate K M) := by
  set u := ∑ i ∈ range K, M 0 0 ^ i
  let J' : Ideal (MvPolynomial (Fin d) R) := J.map MvPolynomial.C
  have hJ' : J' ^ K = ⊥ := by rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  let r : MvPolynomial (Fin d) R := ∑ c : Fin d, MvPolynomial.C (M 0 c.succ) * MvPolynomial.X c
  have hr : r ∈ J' := Submodule.sum_mem _ fun c _ =>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hM _ _))
  have hrow : ∀ i, MvPolynomial.finSuccEquiv R d (rowForm M i) =
      Polynomial.C (MvPolynomial.C (M i 0)) * Polynomial.X +
        Polynomial.C (∑ c : Fin d, MvPolynomial.C (M i c.succ) * MvPolynomial.X c) := fun i => by
    simp [rowForm, Fin.sum_univ_succ, MvPolynomial.finSuccEquiv_apply]
  have key : ∀ e : Fin d → ℕ, ∑ m ∈ range K, masterTerm M (Fin.cons m e) =
      u * masterTerm (eliminate K M) e := by
    intro e
    set G := ∏ b, (Polynomial.C (MvPolynomial.C (M b.succ 0)) * Polynomial.X +
        Polynomial.C (∑ c : Fin d, MvPolynomial.C (M b.succ c.succ) * MvPolynomial.X c)) ^ e b
    have hterm : ∀ m, masterTerm M (Fin.cons m e) =
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm e)
          (((Polynomial.C (MvPolynomial.C (M 0 0)) * Polynomial.X + Polynomial.C r) ^ m * G).coeff
            m) := fun m => by
      have ec : Finsupp.equivFunOnFinite.symm (Fin.cons m e : Fin (d + 1) → ℕ) =
          Finsupp.cons m (Finsupp.equivFunOnFinite.symm e) := by
        refine Finsupp.ext fun i => ?_
        cases i using Fin.cases <;> simp
      rw [masterTerm, ec, ← MvPolynomial.finSuccEquiv_coeff_coeff, map_prod, Fin.prod_univ_succ]
      simp only [map_pow, hrow, Fin.cons_zero, Fin.cons_succ]
      rfl
    simp only [hterm, ← MvPolynomial.coeff_sum]
    rw [sum_coeff_mul_pow hJ' (Ideal.mem_map_of_mem _ (hM 0 0)) hr G]
    rw [show (∑ i ∈ range K, MvPolynomial.C (M 0 0) ^ i : MvPolynomial (Fin d) R) =
      MvPolynomial.C u by simp [u, map_sum]]
    rw [mul_comm _ (MvPolynomial.C u), MvPolynomial.coeff_C_mul, masterTerm]
    congr 2
    simp only [G, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine prod_congr rfl fun b _ => congrArg (· ^ e b) ?_
    simp only [rowForm, eliminate, Matrix.of_apply, r, map_add, add_mul, sum_add_distrib,
      sum_mul, mul_sum]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, ← mul_sum, map_mul, map_mul]
    ring
  rw [masterSum, masterSum, mul_sum, ← sum_congr rfl fun e _ => key e, sum_comm, ← sum_product']
  refine sum_bij' (fun e _ => (e 0, Fin.tail e)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Fintype.mem_piFinset] at he
    simp [Fin.tail, he]
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    cases i using Fin.cases <;> simp [hp.1, hp.2]
  · intro e _; simp
  · intro p _; simp
  · intro e _; simp

theorem det_one_sub_eliminate {K : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (ha : M 0 0 ^ K = 0) :
    (1 - M).det = (1 - M 0 0) * (1 - eliminate K M).det := by
  set u := ∑ i ∈ range K, M 0 0 ^ i
  have hu : (1 - M 0 0) * u = 1 := by rw [mul_neg_geom_sum, ha, sub_zero]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.of fun i =>
    Fin.cases ((1 - M) 0) (fun b j => (1 - M) b.succ j + M b.succ 0 * u * (1 - M) 0 j) i
  have hB : B.det = (1 - M).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (Fin.cases 0 fun b => M b.succ 0 * u) 0 rfl fun i j => ?_
    cases i using Fin.cases <;> simp [B]
  rw [← hB, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  rw [sum_eq_zero, add_zero]
  · have h0 : B 0 0 = 1 - M 0 0 := by simp [B]
    have hm : B.submatrix Fin.succ Fin.succ = 1 - eliminate K M := by
      ext b c
      simp [B, eliminate, Matrix.one_apply, (Fin.succ_ne_zero c).symm]
      ring
    simp [h0, hm]
  · intro b _
    have : B b.succ 0 = 0 := by
      simp [B, Matrix.one_apply]
      linear_combination M b.succ 0 * hu
    simp [this]

theorem det_one_sub_mul_masterSum {J : Ideal R} {K : ℕ} (hJ : J ^ K = ⊥) :
    ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) R), (∀ i j, M i j ∈ J) →
      (1 - M).det * masterSum K M = 1
  | 0, M, _ => by
    have e0 : ∀ e : Fin 0 → ℕ, Finsupp.equivFunOnFinite.symm e = 0 := fun _ => Subsingleton.elim _ _
    simp [masterSum, masterTerm, e0]
  | d + 1, M, hM => by
    have ha : M 0 0 ^ K = 0 := by
      simpa [hJ] using Ideal.pow_mem_pow (hM 0 0) K
    have hE : ∀ b c, eliminate K M b c ∈ J := fun b c =>
      J.add_mem (hM _ _) (J.mul_mem_left _ (hM _ _))
    rw [det_one_sub_eliminate M ha, masterSum_eliminate hJ M hM,
      show (1 - M 0 0) * (1 - eliminate K M).det *
        ((∑ i ∈ range K, M 0 0 ^ i) * masterSum K (eliminate K M)) =
        (1 - M 0 0) * (∑ i ∈ range K, M 0 0 ^ i) *
          ((1 - eliminate K M).det * masterSum K (eliminate K M)) by ring,
      det_one_sub_mul_masterSum hJ _ hE, mul_one, mul_neg_geom_sum, ha, sub_zero]

/-- The master theorem for an index type of any shape. -/
theorem det_one_sub_mul_sum_masterTerm {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Ideal R}
    {K : ℕ} (hJ : J ^ K = ⊥) (M : Matrix ι ι R) (hM : ∀ i j, M i j ∈ J) :
    (1 - M).det * ∑ e ∈ Fintype.piFinset fun _ : ι => range K, masterTerm M e = 1 := by
  let g := Fintype.equivFin ι
  have h := det_one_sub_mul_masterSum hJ (M.submatrix g.symm g.symm) fun i j => hM _ _
  rw [show (1 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R) -
      M.submatrix g.symm g.symm = (1 - M).submatrix g.symm g.symm by
    ext i j; simp [Matrix.one_apply], Matrix.det_submatrix_equiv_self, masterSum] at h
  rw [← h]
  congr 1
  refine sum_bij' (fun e _ => e ∘ g.symm) (fun e _ => e ∘ g) ?_ ?_ ?_ ?_ ?_
  · intro e he; simp only [Fintype.mem_piFinset] at he ⊢; exact fun i => he _
  · intro e he; simp only [Fintype.mem_piFinset] at he ⊢; exact fun i => he _
  · intro e _; funext i; simp
  · intro e _; funext i; simp
  · intro e _
    simp only [masterTerm]
    have hr : ∀ i, MvPolynomial.rename g (rowForm M (g.symm i)) =
        rowForm (M.submatrix g.symm g.symm) i := fun i => by
      simp only [rowForm, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Matrix.submatrix_apply]
      exact Fintype.sum_equiv g _ _ fun j => by simp
    have hp : MvPolynomial.rename g (∏ i, rowForm M i ^ e i) =
        ∏ i, rowForm (M.submatrix g.symm g.symm) i ^ (e ∘ g.symm) i := by
      rw [map_prod]
      exact Fintype.prod_equiv g _ _ fun j => by simp [← hr]
    rw [← hp, ← MvPolynomial.coeff_rename_mapDomain g g.injective]
    congr 1
    refine Finsupp.ext fun i => ?_
    obtain ⟨j, rfl⟩ := g.surjective i
    rw [Finsupp.mapDomain_apply g.injective]
    simp

end Canon.FiniteType.WKnot
