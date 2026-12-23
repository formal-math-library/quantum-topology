/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.OblomkovRozansky.MatrixCasimir
import Canon.Lemmas.OblomkovRozansky.RationalLie

/-!
# Substitutions in polynomials in the entries of a matrix

Right multiplication of the generic square matrix by a matrix acts on the polynomials in the
entries, which over `det ^ k` are regular functions on `GL n`.  The derivatives along elementary
matrices are the matrix units, and the eigenvectors of the diagonal matrices are those of the
diagonal units.

## Main definitions

* `OblomkovRozansky.colSubst`: the substitution.
* `OblomkovRozansky.levelFunction`: a polynomial over `det ^ k` as a regular function.

## Main results

* `OblomkovRozansky.curveDeriv_colSubst`.
* `OblomkovRozansky.levelUnit_eq_smul_iff`.
* `OblomkovRozansky.levelUnit_det_mul`.
-/

noncomputable section

open MvPolynomial MatrixFactorization

namespace OblomkovRozansky

variable {m n : ℕ}

/-- Right multiplication of the generic matrix by a matrix. -/
def colSubst (M : Matrix (Fin n) (Fin n) ℂ) : EntryPoly m n →ₐ[ℂ] EntryPoly m n :=
  aeval fun v => ∑ j, C (M j v.2) * X (v.1, j)

@[simp]
theorem colSubst_X (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin m × Fin n) :
    colSubst M (X v) = ∑ j, C (M j v.2) * X (v.1, j) := by
  simp [colSubst]

@[simp]
theorem colSubst_one (p : EntryPoly m n) : colSubst 1 p = p := by
  suffices colSubst (m := m) (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ from
    AlgHom.congr_fun this p
  exact algHom_ext fun v => by simp [Matrix.one_apply]

/-- The derivative along an off-diagonal unit is its derivation. -/
theorem curveDeriv_colSubst {a b : Fin n} (hab : a ≠ b) (p : EntryPoly m n) :
    (fun t => colSubst (Matrix.transvection a b t) p) ∈ regularMaps polyRing (EntryPoly m n) ∧
      curveDeriv (fun t => colSubst (Matrix.transvection a b t) p) = colDerivation a b p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : ∀ t, colSubst (Matrix.transvection a b t) (C c : EntryPoly m n) = C c := fun t => by
      simp [colSubst]
    simp only [h]
    exact ⟨const_mem_regularMaps _, by simp⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1,
      (curveDeriv_add hp.1 hq.1).trans (congrArg₂ (· + ·) hp.2 hq.2)⟩
  | mul_X p v hp =>
    have hX : ∀ t, colSubst (Matrix.transvection a b t) (X v) =
        X v + t • colDerivation a b (X v : EntryPoly m n) + (t * t) • (0 : EntryPoly m n) :=
      fun t => by
        obtain ⟨r, e⟩ := v
        simp only [colSubst_X, colDerivation_X, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply, map_add, add_mul, Finset.sum_add_distrib, smul_zero, add_zero]
        congr 1
        · simp [apply_ite C]
        · by_cases he : e = b
          · subst he
            rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi.symm]) (by simp)]
            simp [MvPolynomial.smul_eq_C_mul]
          · simp [he, Ne.symm he]
    have hXm : (fun t => colSubst (Matrix.transvection a b t) (X v : EntryPoly m n)) ∈
        regularMaps polyRing (EntryPoly m n) := by
      simp only [hX, smul_zero, add_zero]
      exact add_mem (const_mem_regularMaps _) (smul_vec_mem_regularMaps id_mem_polyRing _)
    simp only [map_mul]
    refine ⟨bilinear_mem_regularMaps (LinearMap.mul ℂ (EntryPoly m n)) hp.1 hXm, ?_⟩
    have h := curveDeriv_bilinear (LinearMap.mul ℂ (EntryPoly m n)) hp.1 hXm
    rw [curveDeriv_quadratic _ _ 0 hX, hp.2] at h
    refine h.trans ?_
    simp only [Matrix.transvection_zero, colSubst_one, LinearMap.mul_apply', Derivation.leibniz,
      smul_eq_mul]
    ring

/-- A diagonal matrix scales the coefficients by the column degrees. -/
theorem coeff_colSubst_diagonal (c : Fin n → ℂ) (p : EntryPoly m n)
    (s : Fin m × Fin n →₀ ℕ) :
    coeff s (colSubst (Matrix.diagonal c) p) = (∏ a, c a ^ ∑ t, s (t, a)) * coeff s p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u r =>
    have h : colSubst (Matrix.diagonal c) (monomial u r : EntryPoly m n) =
        monomial u ((∏ a, c a ^ ∑ t, u (t, a)) * r) := by
      rw [monomial_eq, monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod]
      simp only [colSubst, aeval_C, map_pow, aeval_X, MvPolynomial.algebraMap_eq,
        Matrix.diagonal_apply, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_pow, Finset.prod_mul_distrib]
      rw [map_mul C, map_prod C, Fintype.prod_prod_type, Finset.prod_comm]
      simp only [map_pow, Finset.prod_pow_eq_pow_sum, Fintype.prod_prod_type]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hu
    · rw [hu]
    · rw [mul_zero]
  | add p q hp hq => simp [map_add, mul_add, hp, hq]

/-- A diagonal unit from the right counts the degree in its column. -/
theorem coeff_colDerivation_self (a : Fin n) (p : EntryPoly m n) (s : Fin m × Fin n →₀ ℕ) :
    coeff s (colDerivation a a p) = (∑ t, s (t, a) : ℕ) * coeff s p := by
  have hD : colDerivation (m := m) a a =
      ∑ t, (X (t, a) : EntryPoly m n) • pderiv (R := ℂ) (t, a) :=
    derivation_ext fun v => by
      obtain ⟨t, e⟩ := v
      rw [sum_derivation_apply]
      by_cases h : e = a
      · subst h
        simp [smul_derivation_apply, Pi.single_apply]
      · simp [smul_derivation_apply, h]
  rw [hD, sum_derivation_apply, coeff_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_derivation_apply]
  induction p using MvPolynomial.induction_on' with
  | monomial u r =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split_ifs with h <;> simp [*]
  | add p q hp hq => simp [map_add, mul_add, hp, hq]

/-- The generic determinant is multiplied by the determinant. -/
theorem colSubst_det (M : Matrix (Fin n) (Fin n) ℂ) :
    colSubst M (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
      C M.det * (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
  rw [AlgHom.map_det, mul_comm (C M.det),
    show C M.det = (M.map (C : ℂ →+* EntryPoly n n)).det from RingHom.map_det _ M, ← Matrix.det_mul]
  refine congrArg Matrix.det (Matrix.ext fun r e => ?_)
  simp [Matrix.mul_apply, mul_comm]

/-- The generic determinant is an eigenvector of the matrix units. -/
theorem colDerivation_det (a b : Fin n) :
    colDerivation a b (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det =
      (if a = b then (1 : ℂ) else 0) • (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
  set δ := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
  by_cases hab : a = b
  · subst hab
    refine MvPolynomial.ext _ _ fun s => ?_
    rw [coeff_colDerivation_self, coeff_smul, if_pos rfl, one_smul]
    rcases eq_or_ne (coeff s δ) 0 with h0 | h0
    · rw [h0, mul_zero]
    · have h := congrArg (coeff s) (colSubst_det (Matrix.diagonal (Function.update 1 a (2 : ℂ))))
      rw [coeff_colSubst_diagonal, coeff_C_mul, Matrix.det_diagonal] at h
      have h2 := mul_right_cancel₀ h0 h
      have hp : ∀ e : Fin n → ℕ, ∏ i, Function.update (1 : Fin n → ℂ) a 2 i ^ e i = 2 ^ e a :=
        fun e => by
          rw [Finset.prod_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
          simp
      have hp1 := hp fun _ => 1
      simp only [pow_one] at hp1
      rw [hp, hp1] at h2
      have : (2 : ℕ) ^ (∑ t, s (t, a)) = 2 ^ 1 := by exact_mod_cast h2
      rw [Nat.pow_right_injective le_rfl this, Nat.cast_one, one_mul]
  · rw [if_neg hab, zero_smul, ← (curveDeriv_colSubst hab δ).2]
    have h : (fun t => colSubst (Matrix.transvection a b t) δ) = fun _ => δ := funext fun t => by
      rw [colSubst_det, Matrix.det_transvection_of_ne _ _ hab, map_one, one_mul]
    rw [h, curveDeriv_const]

/-- Multiplying by the determinant raises the twist by one. -/
theorem levelUnit_det_mul (k : ℕ) (a b : Fin n) (q : EntryPoly n n) :
    levelUnit (k + 1) a b ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * q) =
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * levelUnit k a b q := by
  rw [levelUnit_apply, levelUnit_apply, Derivation.leibniz, colDerivation_det]
  simp only [MvPolynomial.smul_eq_C_mul, smul_eq_mul]
  by_cases h : a = b
  · simp [h]
    ring
  · simp [h]

/-- The degree in a column of a monomial in an eigenvector of the twisted diagonal units. -/
theorem colDegree_eq_of_levelUnit_eq_smul {k : ℕ} {a : Fin n} {ν : ℤ} {p : EntryPoly m n}
    (h : levelUnit k a a p = (ν : ℂ) • p) {s : Fin m × Fin n →₀ ℕ} (hs : s ∈ p.support) :
    ((∑ t, s (t, a) : ℕ) : ℤ) = ν + k := by
  have h1 := congrArg (coeff s) h
  rw [levelUnit_apply, if_pos rfl, coeff_sub, coeff_smul, coeff_smul,
    coeff_colDerivation_self, smul_eq_mul, smul_eq_mul, ← sub_mul] at h1
  have h2 := mul_right_cancel₀ (mem_support_iff.1 hs) h1
  have h3 : (((∑ t, s (t, a) : ℕ) : ℤ) : ℂ) = ((ν + k : ℤ) : ℂ) := by
    push_cast at h2 ⊢
    linear_combination h2
  exact Int.cast_injective h3

/-- The eigenvectors of the twisted diagonal units are those of the diagonal matrices. -/
theorem levelUnit_eq_smul_iff (k : ℕ) (ν : Fin n → ℤ) (p : EntryPoly m n) :
    (∀ a, levelUnit k a a p = (ν a : ℂ) • p) ↔
      ∀ c : Fin n → ℂˣ, ((∏ a, (c a : ℂ))⁻¹) ^ k • colSubst (Matrix.diagonal fun a => (c a : ℂ)) p =
        (∏ a, (c a : ℂ) ^ ν a) • p := by
  have key : (∀ a, levelUnit k a a p = (ν a : ℂ) • p) ↔
      ∀ s ∈ p.support, ∀ a, ((∑ t, s (t, a) : ℕ) : ℤ) = ν a + k := by
    constructor
    · exact fun h s hs a => colDegree_eq_of_levelUnit_eq_smul (h a) hs
    · intro h a
      refine MvPolynomial.ext _ _ fun s => ?_
      rw [levelUnit_apply, if_pos rfl, coeff_sub, coeff_smul, coeff_smul,
        coeff_colDerivation_self, smul_eq_mul, smul_eq_mul, ← sub_mul]
      by_cases hs : s ∈ p.support
      · congr 1
        have h3 : (((∑ t, s (t, a) : ℕ) : ℤ) : ℂ) = ((ν a + k : ℤ) : ℂ) := by rw [h s hs a]
        push_cast at h3 ⊢
        linear_combination h3
      · simp [notMem_support_iff.1 hs]
  rw [key]
  constructor
  · intro h c
    refine MvPolynomial.ext _ _ fun s => ?_
    rw [coeff_smul, coeff_smul, coeff_colSubst_diagonal, smul_eq_mul, smul_eq_mul]
    by_cases hs : s ∈ p.support
    · rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← zpow_natCast (c a : ℂ) (∑ t, s (t, a)), h s hs a, zpow_add₀ (c a).ne_zero,
        zpow_natCast, inv_pow, mul_comm (((c a : ℂ)) ^ k)⁻¹,
        mul_inv_cancel_right₀ (pow_ne_zero _ (c a).ne_zero)]
    · simp [notMem_support_iff.1 hs]
  · intro h s hs a
    have h1 := congrArg (coeff s) (h (Function.update 1 a (Units.mk0 2 two_ne_zero)))
    rw [coeff_smul, coeff_smul, coeff_colSubst_diagonal, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h1
    have h2 := mul_right_cancel₀ (mem_support_iff.1 hs) h1
    have hp : ∀ f : ℂ → Fin n → ℂ, (∀ i, f 1 i = 1) →
        ∏ i, f ((Function.update (1 : Fin n → ℂˣ) a (Units.mk0 2 two_ne_zero) i : ℂˣ) : ℂ) i =
          f 2 a := fun f hf => by
      rw [Finset.prod_eq_single a (fun i _ hi => by simp [hi, hf]) (by simp)]
      simp
    rw [hp (fun x _ => x) (fun _ => rfl), hp (fun x i => x ^ ∑ t, s (t, i)) (fun _ => one_pow _),
      hp (fun x i => x ^ ν i) (fun _ => one_zpow _)] at h2
    have h3 : (2 : ℂ) ^ ((∑ t, s (t, a) : ℕ) : ℤ) = (2 : ℂ) ^ (ν a + k : ℤ) := by
      rw [zpow_natCast, zpow_add₀ two_ne_zero, ← h2, zpow_natCast, inv_pow,
        mul_comm ((2 : ℂ) ^ k)⁻¹,
        inv_mul_cancel_right₀ (pow_ne_zero _ two_ne_zero)]
    have h4 : (2 : ℝ) ^ ((∑ t, s (t, a) : ℕ) : ℤ) = (2 : ℝ) ^ (ν a + k : ℤ) := by
      simpa [norm_zpow] using congrArg norm h3
    exact zpow_right_injective₀ two_pos (by norm_num) h4

/-- A polynomial in the entries is regular on `GL n`. -/
theorem eval_mem_regularFunctions (p : EntryPoly n n) :
    (fun g : GL (Fin n) ℂ => eval (fun v => g.val v.1 v.2) p) ∈
      LinearAlgebraicGroup.regularFunctions (Fin n) ℂ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact Subalgebra.algebraMap_mem (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) c
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    exact mul_mem hp (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ v.1 v.2)

/-- A polynomial over `det ^ k` as a regular function. -/
def levelFunction (k : ℕ) :
    EntryPoly n n →ₗ[ℂ] LinearAlgebraicGroup.regularFunctions (Fin n) ℂ where
  toFun p := ⟨fun g => (g.val.det⁻¹) ^ k * eval (fun v => g.val v.1 v.2) p,
    mul_mem (pow_mem (LinearAlgebraicGroup.det_inv_mem_regularFunctions ℂ) k)
      (eval_mem_regularFunctions p)⟩
  map_add' p q := Subtype.ext (funext fun g => by simp [mul_add])
  map_smul' c p := Subtype.ext (funext fun g => by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul]
    ring)

theorem coe_levelFunction (k : ℕ) (p : EntryPoly n n) (g : GL (Fin n) ℂ) :
    (levelFunction k p).1 g = (g.val.det⁻¹) ^ k * eval (fun v => g.val v.1 v.2) p :=
  rfl

/-- Evaluation after substitution. -/
theorem eval_colSubst (M N : Matrix (Fin n) (Fin n) ℂ) (p : EntryPoly n n) :
    eval (fun v => N v.1 v.2) (colSubst M p) = eval (fun v => (N * M) v.1 v.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [colSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X, colSubst_X]
    simp [Matrix.mul_apply, mul_comm]

/-- The inclusion of a level is injective. -/
theorem levelFunction_injective (k : ℕ) : Function.Injective (levelFunction (n := n) k) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : p * (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_zero, RingHom.map_det]
    set M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
    rw [show (eval x).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) = M from
      Matrix.ext fun i j => by simp [M]]
    by_cases hd : M.det = 0
    · rw [hd, mul_zero]
    · have h := congrFun (congrArg Subtype.val hp) (Matrix.GeneralLinearGroup.mkOfDetNeZero M hd)
      rw [coe_levelFunction] at h
      have h0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hd))
      change eval x p = 0 at h0
      rw [h0, zero_mul]
  exact (mul_eq_zero.1 h).resolve_right (Matrix.det_mvPolynomialX_ne_zero _ _)

/-- A multiple of the determinant is a function of the level below. -/
theorem levelFunction_det_mul (k : ℕ) (p : EntryPoly n n) :
    levelFunction (k + 1) ((Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det * p) =
      levelFunction k p :=
  Subtype.ext <| funext fun g => by
    rw [coe_levelFunction, coe_levelFunction, map_mul, RingHom.map_det,
      Matrix.mvPolynomialX_mapMatrix_eval]
    have hd : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    rw [pow_succ]
    field_simp

/-- Every regular function has some level. -/
theorem exists_levelFunction_eq (f : LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) :
    ∃ k p, levelFunction k p = f := by
  obtain ⟨f, hf⟩ := f
  suffices ∃ k : ℕ, ∃ p : EntryPoly n n,
      (fun g : GL (Fin n) ℂ => (g.val.det⁻¹) ^ k * eval (fun v => g.val v.1 v.2) p) = f
    from let ⟨k, p, h⟩ := this; ⟨k, p, Subtype.ext h⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨v, rfl⟩ | rfl
    · exact ⟨0, X v, funext fun g => by simp⟩
    · exact ⟨1, 1, funext fun g => by simp⟩
  | algebraMap c => exact ⟨0, C c, funext fun g => by simp [Pi.algebraMap_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, p, rfl⟩ := hx
    obtain ⟨l, q, rfl⟩ := hy
    set δ := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
    refine ⟨k + l, δ ^ l * p + δ ^ k * q, funext fun g => ?_⟩
    have hd : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    have hδ : eval (fun v => g.val v.1 v.2) δ = g.val.det := by
      rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]
    simp only [map_add, map_mul, map_pow, hδ, Pi.add_apply, inv_pow, pow_add]
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨k, p, rfl⟩ := hx
    obtain ⟨l, q, rfl⟩ := hy
    refine ⟨k + l, p * q, funext fun g => ?_⟩
    simp only [map_mul, Pi.mul_apply, pow_add]
    ring

end OblomkovRozansky
