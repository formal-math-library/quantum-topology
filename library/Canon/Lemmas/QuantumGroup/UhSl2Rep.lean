/-
The two-dimensional representation of the h-adic quantum group of rank one.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The vector representation of `U_h` in rank one

For a Cartan datum of rank one, with any symmetrizer, the matrices
`E ↦ !![0, 1; 0, 0]`, `F ↦ !![0, 0; 1, 0]`, `H ↦ !![1, 0; 0, -1]` over `k⟦X⟧` satisfy the
defining relations of `QuantumGroup.UhB k C t`.  This gives an algebra homomorphism to the
algebra of `2 × 2` matrices over `k⟦X⟧`, which separates elements of `U_h` in tests and
counter-proofs.

## Main statements

* `QuantumGroup.UhB.cartanEval_nsmul_exp`: `e^{X s (n b)} = e^{X (n s) b}`.
* `QuantumGroup.UhB.cartanEval_diagonal`: the value of a series at a diagonal matrix with
  constant entries is computed entrywise.
* `QuantumGroup.UhB.map_cartanEval`: algebra homomorphisms between complete algebras commute
  with the values of series.
* `QuantumGroup.UhB.rankOneRep`: the representation, with its values on the generators and on
  the exponentials of multiples of `H`.
* `QuantumGroup.UhB.coeff_one_q_zpow`: the linear coefficient of `q ^ m`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Series

variable {k : Type*} [CommRing k]

/-- The exponent `X T s` is additive in `s`: on a multiple of `s`. -/
theorem cartanArg_nsmul (s : k⟦X⟧) (n : ℕ) :
    cartanArg k (n • s) = PowerSeries.C (n : Polynomial k) * cartanArg k s := by
  simp only [cartanArg, nsmul_eq_mul, map_mul, map_natCast]
  ring

/-- The exponent `X T s` vanishes at `s = 0`. -/
theorem cartanArg_zero : cartanArg k (0 : k⟦X⟧) = 0 := by
  simp [cartanArg]

variable [Algebra ℚ k]

/-- The linear coefficient of `e^a` is the linear coefficient of `a`, for a power series `a`
without constant term. -/
theorem coeff_one_exp_subst {a : k⟦X⟧} (ha : constantCoeff a = 0) :
    coeff 1 ((exp k).subst a) = coeff 1 a := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  obtain ⟨g, hg⟩ : (X : k⟦X⟧) ^ 2 ∣ exp k - 1 - X := by
    rw [X_pow_dvd_iff]
    intro m hm
    rcases m with _ | _ | m
    · simp
    · simp [coeff_exp]
    · omega
  obtain ⟨b, hb⟩ : (X : k⟦X⟧) ∣ a := X_dvd_iff.2 ha
  have e : exp k = 1 + X + X ^ 2 * g := by
    rw [← hg]
    ring
  have e2 : (exp k).subst a = 1 + a + X ^ 2 * (b ^ 2 * g.subst a) := by
    have h2 : a ^ 2 = X ^ 2 * b ^ 2 := by
      rw [hb]
      ring
    rw [e, ← coe_substAlgHom hs, map_add, map_add, map_one, map_mul, map_pow, substAlgHom_X, h2]
    ring
  rw [e2, map_add, map_add, coeff_X_pow_mul', if_neg (by norm_num), add_zero, coeff_one,
    if_neg one_ne_zero, zero_add]

/-- The linear coefficient of `q ^ m` is `m` times the constant coefficient of `t`. -/
theorem coeff_one_q_zpow (t : k⟦X⟧) (m : ℤ) :
    coeff 1 ((q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) = (m : k) * constantCoeff t := by
  rw [q_zpow_val, coeff_one_exp_subst (by simp), coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

/-- The value at `T = c` of the series `e^{X T s}` is `e^{X c s}`. -/
theorem map_eval_exp_subst_cartanArg (c : k) (s : k⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom c) ((exp (Polynomial k)).subst (cartanArg k s)) =
      (exp k).subst (PowerSeries.C c * (X * s)) := by
  have h : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id k := by
    ext r
    simp
  rw [map_exp_subst_cartanArg, h, PowerSeries.map_id]
  simp

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The exponential series takes the value `1` at `0`. -/
theorem cartanEval_zero_exp (s : k⟦X⟧) :
    cartanEval k (0 : B) ((exp (Polynomial k)).subst (cartanArg k s)) = 1 := by
  have h := cartanEval_algebraMap_exp (B := B) s (0 : k)
  simpa [exp_subst_zero] using h

/-- `e^{X s (n b)} = e^{X (n s) b}`. -/
theorem cartanEval_nsmul_exp (b : B) (s : k⟦X⟧) (n : ℕ) :
    cartanEval k (n • b) ((exp (Polynomial k)).subst (cartanArg k s)) =
      cartanEval k b ((exp (Polynomial k)).subst (cartanArg k (n • s))) := by
  induction n with
  | zero =>
    rw [zero_smul, zero_smul, cartanEval_zero_exp, cartanArg_zero, exp_subst_zero, map_one]
  | succ n ih =>
    have hc : Commute (n • b) b := (Commute.refl b).smul_left n
    rw [succ_nsmul, cartanEval_add_exp s hc, ih, ← map_mul, cartanArg_nsmul, cartanArg_nsmul,
      Nat.cast_succ, exp_subst_add_mul _ _ (constantCoeff_cartanArg k s), map_one, one_mul]

end Series

section Diagonal

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- A polynomial evaluated at a diagonal matrix with constant entries. -/
theorem polyHom_diagonal (c : n → k) (a : Polynomial k) :
    polyHom k (Matrix.diagonal fun i => (C (c i) : k⟦X⟧)) a =
      Matrix.diagonal fun i => (C (a.eval (c i)) : k⟦X⟧) := by
  have key : polyHom k (Matrix.diagonal fun i => (C (c i) : k⟦X⟧)) =
      (Matrix.diagonalRingHom n k⟦X⟧).comp
        (RingHom.pi fun i => (C : k →+* k⟦X⟧).comp (Polynomial.evalRingHom (c i))) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · rw [polyHom_C, Matrix.algebraMap_eq_diagonal]
      change _ = Matrix.diagonal fun i => (C ((Polynomial.C r).eval (c i)) : k⟦X⟧)
      simp [Pi.algebraMap_def]
    · rw [polyHom_X]
      change _ = Matrix.diagonal fun i => (C ((Polynomial.X : Polynomial k).eval (c i)) : k⟦X⟧)
      simp
  rw [key]
  rfl

/-- The value of a series at a diagonal matrix with constant entries is the diagonal matrix of
the values at the entries. -/
theorem cartanEval_diagonal (c : n → k) (P : (Polynomial k)⟦X⟧) :
    cartanEval k (Matrix.diagonal fun i => (C (c i) : k⟦X⟧)) P =
      Matrix.diagonal fun i => PowerSeries.map (Polynomial.evalRingHom (c i)) P := by
  ext i j : 1
  have h := Hadic.seriesEval_matrix_apply_of_C
    (polyHom k (Matrix.diagonal fun i => (C (c i) : k⟦X⟧)))
    (fun a i j => if i = j then a.eval (c i) else 0)
    (fun a i j => by
      rw [polyHom_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp) P i j
  rw [cartanEval, h, Matrix.diagonal_apply]
  split_ifs with hij
  · ext m
    simp
  · ext m
    simp

end Diagonal

section Natural

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- An algebra homomorphism between complete algebras commutes with the values of series. -/
theorem map_cartanEval (φ : A →ₐ[k⟦X⟧] B) (a : A) (P : (Polynomial k)⟦X⟧) :
    φ (cartanEval k a P) = cartanEval k (φ a) P := by
  rw [cartanEval_apply, cartanEval_apply]
  have h := Hadic.map_hsum (X : k⟦X⟧) φ.toLinearMap fun n => polyHom k a (coeff n P)
  rw [AlgHom.toLinearMap_apply] at h
  rw [h]
  refine Hadic.hsum_congr _ fun n => ?_
  rw [AlgHom.toLinearMap_apply]
  simp only [polyHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact (Polynomial.aeval_algHom_apply φ a _).symm

end Natural

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [Subsingleton I]
  (C : CartanDatum I) (t : k⟦X⟧)

omit [Algebra ℚ k] in
/-- The diagonal matrix of `H` in the vector representation, as a diagonal matrix with
constant entries. -/
theorem rankOneH_eq :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) =
      Matrix.diagonal fun i => (PowerSeries.C (![1, -1] i : k) : k⟦X⟧) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp

/-- The value of `Z(T) = sinh(X T s) / sinh(X s)` at `T = 1` is `1`. -/
theorem map_eval_one_cartanSeries (s : k⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom (1 : k)) (cartanSeries k s) = 1 := by
  have h : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have hX : (Polynomial.evalRingHom (1 : k)) Polynomial.X = 1 := by simp
  rw [map_cartanSeries, h, PowerSeries.map_id, hX, id_eq, id_eq, map_one, one_mul, one_mul]
  exact mul_invOfUnit _ 1 (constantCoeff_sinhc_subst (by simp))

/-- The value of `Z(T) = sinh(X T s) / sinh(X s)` at `T = -1` is `-1`. -/
theorem map_eval_neg_one_cartanSeries (s : k⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : k)) (cartanSeries k s) = -1 := by
  have h : (Polynomial.evalRingHom (-1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have hc : constantCoeff (X * s) = 0 := by simp
  have hX : (Polynomial.evalRingHom (-1 : k)) Polynomial.X = -1 := by simp
  have e1 : (PowerSeries.C (-1 : k) : k⟦X⟧) * (X * s) = -(PowerSeries.C (1 : k) * (X * s)) := by
    simp
  rw [map_cartanSeries, h, PowerSeries.map_id, hX, id_eq, id_eq, e1, sinhc_subst_neg 1 hc, map_one,
    one_mul, map_neg, map_one, neg_one_mul, neg_mul,
    mul_invOfUnit _ 1 (constantCoeff_sinhc_subst hc)]

/-- The matrices of the vector representation satisfy the defining relations of `U_h` for a
Cartan datum of rank one. -/
theorem rankOne_relations :
    ∀ r ∈ relators k t C,
      preEval k (fun _ : I => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧))
        (fun _ => !![0, 0; 1, 0]) (fun _ => !![1, 0; 0, -1]) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · rw [Subsingleton.elim j i, C.cartan_diag]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; norm_num)
  · rw [Subsingleton.elim j i, C.cartan_diag]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; norm_num)
  · rw [rankOneH_eq, cartanEval_diagonal]
    ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp [map_eval_one_cartanSeries, map_eval_neg_one_cartanSeries]

/-- The vector representation of `U_h` for a Cartan datum of rank one: the algebra
homomorphism to the `2 × 2` matrices over `k⟦X⟧` with `E ↦ !![0, 1; 0, 0]`,
`F ↦ !![0, 0; 1, 0]`, `H ↦ !![1, 0; 0, -1]`. -/
noncomputable def rankOneRep : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ :=
  lift k C t _ _ _ (rankOne_relations k C t)

theorem rankOneRep_E (i : I) : rankOneRep k C t (E k C t i) = !![0, 1; 0, 0] :=
  lift_E _ _ _ _ i

theorem rankOneRep_F (i : I) : rankOneRep k C t (F k C t i) = !![0, 0; 1, 0] :=
  lift_F _ _ _ _ i

theorem rankOneRep_H (i : I) : rankOneRep k C t (H k C t i) = !![1, 0; 0, -1] :=
  lift_H _ _ _ _ i

/-- In the vector representation, the value of a series at a multiple `c • H` of the Cartan
generator is the diagonal matrix of its values at `c` and `-c`. -/
theorem rankOneRep_cartanEval_smul_H (i : I) (c : ℤ) (P : (Polynomial k)⟦X⟧) :
    rankOneRep k C t (cartanEval k (c • H k C t i) P) =
      Matrix.diagonal fun a => PowerSeries.map (Polynomial.evalRingHom (![(c : k), -c] a)) P := by
  rw [map_cartanEval, map_zsmul, rankOneRep_H]
  have e : (c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) =
      Matrix.diagonal fun a => (PowerSeries.C (![(c : k), -c] a) : k⟦X⟧) := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  rw [e, cartanEval_diagonal]

/-- In the vector representation, `e^{X s (c • H)}` is the diagonal matrix with entries
`e^{X c s}` and `e^{-X c s}`. -/
theorem rankOneRep_exp_smul_H (i : I) (c : ℤ) (s : k⟦X⟧) :
    rankOneRep k C t
        (cartanEval k (c • H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) =
      Matrix.diagonal ![(exp k).subst (PowerSeries.C (c : k) * (X * s)),
        (exp k).subst (PowerSeries.C (-(c : k)) * (X * s))] := by
  rw [rankOneRep_cartanEval_smul_H]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [map_eval_exp_subst_cartanArg]

/-- In the vector representation `K` is the diagonal matrix with entries `q_i` and `q_i⁻¹`,
where `q_i = q ^ d`. -/
theorem rankOneRep_K (i : I) :
    rankOneRep k C t (K k C t i : UhB k C t) =
      !![((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have h := rankOneRep_exp_smul_H k C t i 1 (C.d i • t)
  rw [one_smul] at h
  rw [K_eq_cartanEval, h, q_pow_val, q_pow_inv_val]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp

/-- In the vector representation `K⁻¹` is the diagonal matrix with entries `q_i⁻¹` and `q_i`. -/
theorem rankOneRep_K_inv (i : I) :
    rankOneRep k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      !![(((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have h1 : rankOneRep k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      rankOneRep k C t (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : (!![((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0,
        (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] : Matrix (Fin 2) (Fin 2) k⟦X⟧) *
      !![(((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] =
      1 := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp [← mul_pow]
  rw [rankOneRep_K] at h1
  rw [← one_mul (!![(((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0,
    ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] : Matrix (Fin 2) (Fin 2) k⟦X⟧), ← h1, mul_assoc, h2,
    mul_one]

/-- The linear coefficient of the first diagonal entry of `e^{X s (c • H)}` in the vector
representation is `c` times the constant coefficient of `s`. -/
theorem coeff_one_rankOneRep_exp_smul_H (i : I) (c : ℤ) (s : k⟦X⟧) :
    coeff 1 (rankOneRep k C t
        (cartanEval k (c • H k C t i) ((exp (Polynomial k)).subst (cartanArg k s))) 0 0) =
      (c : k) * constantCoeff s := by
  rw [rankOneRep_exp_smul_H]
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
  rw [coeff_one_exp_subst (by simp), coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
    coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]

end RankOne

section RankOneK

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- A representation on `k⟦X⟧²` in which `H_i` acts by `diag(1, -1)` sends `K_i` to
`diag(q_i, q_i⁻¹)`, with `q_i = q ^ d_i`. -/
theorem map_K_of_map_H (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧) (i : I)
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) :
    ρ (K k C t i : UhB k C t) =
      !![((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, (((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have h1 : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have h2 : (Polynomial.evalRingHom (-1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [K_eq_cartanEval, map_cartanEval, hH, rankOneH_eq, cartanEval_diagonal, q_pow_val,
    q_pow_inv_val]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [map_exp_subst_cartanArg, h1, h2]

/-- A representation on `k⟦X⟧²` in which `H_i` acts by `diag(1, -1)` sends `K_i⁻¹` to
`diag(q_i⁻¹, q_i)`, with `q_i = q ^ d_i`. -/
theorem map_K_inv_of_map_H (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧) (i : I)
    (hH : ρ (H k C t i) = !![1, 0; 0, -1]) :
    ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      !![(((q k t ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0; 0, ((q k t ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have h1 : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  have h2 : (Polynomial.evalRingHom (-1 : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [K_inv_eq_cartanEval, map_cartanEval, hH, rankOneH_eq, cartanEval_diagonal, q_pow_val,
    q_pow_inv_val]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [map_exp_subst_neg_cartanArg, h1, h2]

end RankOneK

end UhB

end QuantumGroup
