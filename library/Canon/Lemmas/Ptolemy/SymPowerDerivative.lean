/-
The derivative of the irreducible representations of `SL(2, ℂ)` and the scaling of the
Cheeger–Chern–Simons invariant.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Pushforward
import Canon.Lemmas.Lie.CompactReal.FundamentalSum
import Canon.Ptolemy.SymPower
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The representations `σₙ` on the Lie algebra

The substitution of linear forms extends `Ptolemy.symPowerRep n` to a multiplicative map of all
`2 × 2` matrices. Its derivative at `1` sends `X` to the matrix of the derivation given by `X`,
and multiplies the trace form by `(n + 1).choose 3`.

## Main results

* `Ptolemy.trace_pushLie_mul_pushLie`: the trace form.
* `Ptolemy.isFlatConnectionValue_symPowerRep`: the value of a flat connection is multiplied by
  `(n + 1).choose 3`.
-/

open MvPolynomial Matrix Gauge
open scoped Matrix.Norms.L2Operator Manifold ContDiff Real

noncomputable section

namespace Ptolemy

/-- The linear forms that replace the variables under the action of a matrix. -/
def linearForm (a : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  ∑ j, C (a j i) * X j

/-- The substitution given by a matrix. -/
def substitution (a : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval (linearForm a)

lemma substitution_mul (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    substitution (a * b) = (substitution a).comp (substitution b) := by
  refine algHom_ext fun i => ?_
  simp only [substitution, AlgHom.comp_apply, aeval_X, linearForm, map_sum, map_mul,
    aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma substitution_one : substitution 1 = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  refine algHom_ext fun i => ?_
  fin_cases i <;> simp [substitution, linearForm]

lemma substitution_mem {m : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ∈ homogeneousSubmodule (Fin 2) ℂ m) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    substitution a p ∈ homogeneousSubmodule (Fin 2) ℂ m :=
  (mem_homogeneousSubmodule _ _).2 <| by
    have h := ((mem_homogeneousSubmodule _ _).1 hp).aeval (g := linearForm a)
      fun i => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
    rwa [one_mul] at h

/-- The multiplicative map of all `2 × 2` matrices extending `symPowerRep n`. -/
def symPowerExtension (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin n) (Fin n) ℂ where
  toFun a := Matrix.of fun i j =>
    coeff (symExponent n i) (substitution a (monomial (symExponent n j) 1))
  map_one' := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.of_apply, substitution_one, AlgHom.id_apply, coeff_monomial, Matrix.one_apply]
    exact if_congr ((symExponent_injective n).eq_iff.trans eq_comm) rfl rfl
  map_mul' a b := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.of_apply, substitution_mul, AlgHom.comp_apply, Matrix.mul_apply]
    have h : substitution b (monomial (symExponent n j) 1) = _ :=
      congrArg Subtype.val (eq_sum_coeff_symExponent (by have := i.isLt; omega)
        ⟨_, substitution_mem (monomial_symExponent_mem n j) b⟩)
    conv_lhs => rw [h, Submodule.coe_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
    rfl

lemma symPowerExtension_apply (n : ℕ) (a : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    symPowerExtension n a i j =
      coeff (symExponent n i) (substitution a (monomial (symExponent n j) 1)) := rfl

lemma coe_symPowerRep (n : ℕ) (g : SpecialLinearGroup (Fin 2) ℂ) :
    (symPowerRep n g : Matrix (Fin n) (Fin n) ℂ) =
      symPowerExtension n (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.ext fun i j => ?_
  have e : substitution (g : Matrix (Fin 2) (Fin 2) ℂ) =
      aeval fun k => ∑ l, ((SpecialLinearGroup.toGL g : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) l k • (X l : MvPolynomial (Fin 2) ℂ) :=
    algHom_ext fun k => by simp [substitution, linearForm, smul_eq_C_mul]
  rw [symPowerExtension_apply, e]
  exact rfl

lemma det_symPowerExtension (n : ℕ) {a : Matrix (Fin 2) (Fin 2) ℂ} (h : a.det = 1) :
    (symPowerExtension n a).det = 1 := by
  rw [← coe_symPowerRep n ⟨a, h⟩]
  exact (symPowerRep n ⟨a, h⟩).2

/-- The derivation given by a matrix. -/
def linearDerivation (x : Matrix (Fin 2) (Fin 2) ℂ) :
    Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
  mkDerivation ℂ (linearForm x)

lemma differentiable_coeff_substitution (p : MvPolynomial (Fin 2) ℂ) :
    ∀ e, Differentiable ℝ fun a : Matrix (Fin 2) (Fin 2) ℂ => coeff e (substitution a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => exact fun e => by simp [substitution]
  | add p q hp hq =>
    intro e
    simp only [map_add, coeff_add]
    exact (hp e).add (hq e)
  | mul_X p i hp =>
    intro e
    have he : ∀ j k : Fin 2, Differentiable ℝ fun a : Matrix (Fin 2) (Fin 2) ℂ => a j k :=
      fun j k => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ j k)).differentiable
    simp only [map_mul, coeff_mul]
    refine Differentiable.fun_sum fun x _ => (hp x.1).mul ?_
    simp only [substitution, aeval_X, linearForm, coeff_sum, coeff_C_mul]
    exact Differentiable.fun_sum fun j _ => (he j i).mul_const _

lemma differentiable_symPowerExtension (n : ℕ) : Differentiable ℝ (symPowerExtension n) := by
  have hs : ∀ a, symPowerExtension n a =
      ∑ i, ∑ j, symPowerExtension n a i j • (Matrix.single i j (1 : ℂ)) := fun a => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (symPowerExtension n a)]
    simp [Matrix.smul_single]
  rw [show (symPowerExtension n : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin n) (Fin n) ℂ) =
    fun a => ∑ i, ∑ j, symPowerExtension n a i j • (Matrix.single i j (1 : ℂ)) from funext hs]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (differentiable_coeff_substitution _ _).smul_const _

lemma hasDerivAt_coeff_substitution (x : Matrix (Fin 2) (Fin 2) ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    ∀ e, HasDerivAt (fun t : ℝ => coeff e (substitution (1 + t • x) p))
      (coeff e (linearDerivation x p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro e
    have hC : linearDerivation x (C r) = 0 := derivation_C _ r
    simpa [substitution, hC] using hasDerivAt_const (0 : ℝ) (coeff e (C r : MvPolynomial (Fin 2) ℂ))
  | add p q hp hq =>
    intro e
    simp only [map_add, coeff_add]
    exact (hp e).add (hq e)
  | mul_X p i hp =>
    intro e
    have hX : ∀ e, HasDerivAt (fun t : ℝ => coeff e (substitution (1 + t • x) (X i)))
        (coeff e (linearForm x i)) 0 := fun e => by
      simp only [substitution, aeval_X, linearForm, coeff_sum, coeff_C_mul]
      refine HasDerivAt.fun_sum fun j _ => HasDerivAt.mul_const ?_ _
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (x j i)).const_add
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) j i)
      simpa [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] using h
    have h := HasDerivAt.fun_sum (u := Finset.HasAntidiagonal.antidiagonal e)
      fun y _ => (hp y.1).mul (hX y.2)
    simp only [map_mul, coeff_mul]
    refine h.congr_deriv ?_
    have hone : substitution ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (0 : ℝ) • x) =
        AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by simp [substitution_one]
    have hd : linearDerivation x (X i) = linearForm x i := mkDerivation_X _ _ i
    rw [Finset.sum_add_distrib, Derivation.leibniz, hd, smul_eq_mul, smul_eq_mul, coeff_add,
      hone, mul_comm (X i : MvPolynomial (Fin 2) ℂ), coeff_mul, coeff_mul, add_comm]
    simp only [AlgHom.id_apply]

lemma pushLie_apply (n : ℕ) (x : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    pushLie (symPowerExtension n) x i j =
      coeff (symExponent n i) (linearDerivation x (monomial (symExponent n j) 1)) := by
  have hline : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let ev : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have h : HasDerivAt (fun t : ℝ => symPowerExtension n (1 + t • x))
      (pushLie (symPowerExtension n) x) 0 :=
    (differentiable_symPowerExtension n 1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by simp)
  exact (ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).unique
    (hasDerivAt_coeff_substitution x _ _)

/-- The diagonal part of the image of the Lie algebra. -/
def weightMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => ((n - 1 - j : ℕ) : ℂ) - (j : ℕ)

/-- The part of the image of the Lie algebra above the diagonal. -/
def raiseMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j then ((j : ℕ) : ℂ) else 0

/-- The part of the image of the Lie algebra below the diagonal. -/
def lowerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (j : ℕ) + 1 = i then ((n - 1 - j : ℕ) : ℂ) else 0

lemma symExponent_apply (n : ℕ) (j : Fin n) :
    symExponent n j 0 = n - 1 - j ∧ symExponent n j 1 = j := by
  simp [symExponent]

lemma pushLie_symPowerExtension (n : ℕ) {x : Matrix (Fin 2) (Fin 2) ℂ} (hx : x.trace = 0) :
    pushLie (symPowerExtension n) x =
      x 0 0 • weightMatrix n + (x 0 1 • raiseMatrix n + x 1 0 • lowerMatrix n) := by
  refine Matrix.ext fun i j => ?_
  have h11 : x 1 1 = -x 0 0 := by
    rw [Matrix.trace_fin_two] at hx
    exact eq_neg_of_add_eq_zero_right hx
  rw [pushLie_apply]
  obtain ⟨hj0, hj1⟩ := symExponent_apply n j
  obtain ⟨hi0, hi1⟩ := symExponent_apply n i
  have hi := i.isLt
  have hj := j.isLt
  have hsum : linearDerivation x (monomial (symExponent n j) 1) =
      ∑ k, monomial (symExponent n j - Finsupp.single k 1) ((symExponent n j k : ℕ) : ℂ) *
        linearForm x k := by
    rw [linearDerivation, mkDerivation_monomial, one_smul,
      Finsupp.sum_fintype _ _ (fun k => by simp)]
    exact Finset.sum_congr rfl fun k _ => rfl
  have key : ∀ k l : Fin 2, coeff (symExponent n i)
      (monomial (symExponent n j - Finsupp.single k 1) ((symExponent n j k : ℕ) : ℂ) *
        (C (x l k) * X l)) =
      if symExponent n j - Finsupp.single k 1 + Finsupp.single l 1 = symExponent n i then
        ((symExponent n j k : ℕ) : ℂ) * x l k else 0 := fun k l => by
    rw [X, C_mul_monomial, mul_one, monomial_mul, coeff_monomial]
  have hev : ∀ k l : Fin 2,
      symExponent n j - Finsupp.single k 1 + Finsupp.single l 1 = symExponent n i ↔
        ((n - 1 - j : ℕ) - (if k = 0 then 1 else 0) + (if l = 0 then 1 else 0) = n - 1 - i ∧
          (j : ℕ) - (if k = 1 then 1 else 0) + (if l = 1 then 1 else 0) = i) := fun k l => by
    simp [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply, hi0, hi1, hj0, hj1]
  rw [hsum, coeff_sum]
  simp only [linearForm, Fin.sum_univ_two, mul_add, coeff_add, key, hev]
  have e01 : ¬((0 : Fin 2) = 1) := by decide
  have e10 : ¬((1 : Fin 2) = 0) := by decide
  simp only [e01, e10, if_true, if_false, hj0, hj1]
  simp only [weightMatrix, raiseMatrix, lowerMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.diagonal_apply, Fin.ext_iff, smul_eq_mul, h11]
  have hterm : ∀ (c : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] (z : ℂ), (c ≠ 0 → (P ↔ Q)) →
      (if P then (c : ℂ) * z else 0) = if Q then (c : ℂ) * z else 0 := fun c P Q _ _ z hPQ => by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact if_congr (hPQ hc) rfl rfl
  rw [hterm (n - 1 - j) ((n - 1 - j : ℕ) - 1 + 1 = n - 1 - i ∧ (j : ℕ) - 0 + 0 = i)
      ((i : ℕ) = j) _ (fun _ => by omega),
    hterm (n - 1 - j) ((n - 1 - j : ℕ) - 1 + 0 = n - 1 - i ∧ (j : ℕ) - 0 + 1 = i)
      ((j : ℕ) + 1 = i) _ (fun _ => by omega),
    hterm (j : ℕ) ((n - 1 - j : ℕ) - 0 + 1 = n - 1 - i ∧ (j : ℕ) - 1 + 0 = i)
      ((i : ℕ) + 1 = j) _ (fun _ => by omega),
    hterm (j : ℕ) ((n - 1 - j : ℕ) - 0 + 0 = n - 1 - i ∧ (j : ℕ) - 1 + 1 = i)
      ((i : ℕ) = j) _ (fun _ => by omega)]
  rcases eq_or_ne (i : ℕ) j with h | h
  · simp only [h, if_true, Nat.succ_ne_self, if_false]
    ring
  · simp only [if_neg h]
    split_ifs <;> ring

lemma six_mul_sum_weights (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i : ℂ) + 1) * ((n : ℂ) - 1 - i) = (n + 1) * n * (n - 1) ∧
    6 * ∑ i ∈ Finset.range n, ((i : ℂ) + 1) = 3 * (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∑ i ∈ Finset.range n, ((i : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) - 1 - i) =
        ∑ i ∈ Finset.range n, ((i : ℂ) + 1) * ((n : ℂ) - 1 - i) +
          ∑ i ∈ Finset.range n, ((i : ℂ) + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e]
    push_cast
    constructor
    · linear_combination ih.1 + ih.2
    · linear_combination ih.2

lemma six_mul_choose_three (n : ℕ) :
    6 * (((n + 1).choose 3 : ℕ) : ℂ) = (n + 1) * n * (n - 1) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, Nat.cast_choose_two]
    push_cast
    linear_combination ih

/-- The derivative of `σₙ` multiplies the trace form by `(n + 1).choose 3`. -/
theorem trace_pushLie_mul_pushLie (n : ℕ) {x y : Matrix (Fin 2) (Fin 2) ℂ} (hx : x.trace = 0)
    (hy : y.trace = 0) :
    (pushLie (symPowerExtension n) x * pushLie (symPowerExtension n) y).trace =
      (((n + 1).choose 3 : ℕ) : ℝ) • (x * y).trace := by
  have hsum : ∀ f : ℕ → ℕ → ℂ, ∑ i : Fin n, ∑ k : Fin n, f i k =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f i k := fun f => by
    rw [← Fin.sum_univ_eq_sum_range fun i => ∑ k ∈ Finset.range n, f i k]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (f i) n
  have hne : ∀ i k : Fin n, (i : ℕ) + 1 = k → i ≠ k := fun i k h e => by subst e; omega
  have z1 : ∀ d : Fin n → ℂ, (Matrix.diagonal d * raiseMatrix n).trace = 0 ∧
      (Matrix.diagonal d * lowerMatrix n).trace = 0 := fun d => by
    simp [Matrix.trace, Matrix.diagonal_mul, raiseMatrix, lowerMatrix]
  have z2 : (raiseMatrix n * raiseMatrix n).trace = 0 ∧
      (lowerMatrix n * lowerMatrix n).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, raiseMatrix, lowerMatrix,
      Matrix.of_apply]
    constructor <;> refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_ <;>
      split_ifs <;> first | omega | simp
  have hEF : 6 * (raiseMatrix n * lowerMatrix n).trace = (n + 1) * n * (n - 1) := by
    rw [← (six_mul_sum_weights n).1]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, raiseMatrix, lowerMatrix,
      Matrix.of_apply, ite_zero_mul_ite_zero]
    rw [hsum fun i k => if i + 1 = k ∧ i + 1 = k then (k : ℂ) * ((n - 1 - i : ℕ) : ℂ) else 0]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [and_self, Finset.sum_ite_eq, Finset.mem_range]
    have hcast : ((n - 1 - i : ℕ) : ℂ) = (n : ℂ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    split_ifs with h
    · rw [hcast]; push_cast; ring
    · obtain rfl : n = i + 1 := by omega
      push_cast
      ring
  have hFE : (lowerMatrix n * raiseMatrix n).trace = (raiseMatrix n * lowerMatrix n).trace :=
    Matrix.trace_mul_comm _ _
  have hHH : 6 * (weightMatrix n * weightMatrix n).trace = 2 * ((n + 1) * n * (n - 1)) := by
    rw [weightMatrix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_eq_sum_range fun j =>
        (((n - 1 - j : ℕ) : ℂ) - (j : ℕ)) * (((n - 1 - j : ℕ) : ℂ) - (j : ℕ))]
    obtain ⟨h1, h2⟩ := six_mul_sum_weights n
    have h3 : ∀ i ∈ Finset.range n, (((n - 1 - i : ℕ) : ℂ) - (i : ℕ)) *
        (((n - 1 - i : ℕ) : ℂ) - (i : ℕ)) =
        ((n : ℂ) + 1) ^ 2 - 4 * (((i : ℂ) + 1) * ((n : ℂ) - 1 - i)) - 4 * ((i : ℂ) + 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination -4 * h1 - 4 * h2
  have hxy : (x * y).trace = 2 * (x 0 0 * y 0 0) + (x 0 1 * y 1 0 + x 1 0 * y 0 1) := by
    rw [Matrix.trace_fin_two] at hx hy
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eq_neg_of_add_eq_zero_right hx,
      eq_neg_of_add_eq_zero_right hy]
    ring
  rw [pushLie_symPowerExtension n hx, pushLie_symPowerExtension n hy, hxy, Complex.real_smul,
    Complex.ofReal_natCast]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, z2.1, z2.2, hFE]
  rw [show weightMatrix n = Matrix.diagonal fun j : Fin n => ((n - 1 - j : ℕ) : ℂ) - (j : ℕ)
    from rfl] at hHH ⊢
  rw [Matrix.trace_mul_comm (raiseMatrix n) (Matrix.diagonal _),
    Matrix.trace_mul_comm (lowerMatrix n) (Matrix.diagonal _), (z1 _).1, (z1 _).2]
  have h6 := six_mul_choose_three n
  linear_combination (x 0 0 * y 0 0 / 6) * hHH +
    ((x 0 1 * y 1 0 + x 1 0 * y 0 1) / 6) * hEF -
    ((2 * (x 0 0 * y 0 0) + (x 0 1 * y 1 0 + x 1 0 * y 0 1)) / 6) * h6

/-- The value of a flat connection is multiplied by `(n + 1).choose 3` under `σₙ`. -/
theorem isFlatConnectionValue_symPowerRep {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)}
    (h : IsFlatConnectionValue o ρ v) (n : ℕ)
    (hρ' : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ((symPowerRep n).comp ρ)) :
    IsFlatConnectionValue o ((symPowerRep n).comp ρ) ((n + 1).choose 3 • v) := by
  refine h.pushforward (φ := symPowerExtension n) (differentiable_symPowerExtension n)
    (fun x hx t => ?_) (fun a ha => det_symPowerExtension n ha)
    (fun x y hx hy => trace_pushLie_mul_pushLie n hx hy) (fun x hx i j hij => ?_)
    (fun p => coe_symPowerRep n (ρ p)) hρ'
  · show (NormedSpace.exp (t • pushLie (symPowerExtension n) x)).det = 1
    refine det_exp_of_trace_eq_zero ?_
    rw [Matrix.trace_smul, pushLie_symPowerExtension n hx]
    have hr : (raiseMatrix n).trace = 0 := by simp [Matrix.trace, raiseMatrix]
    have hl : (lowerMatrix n).trace = 0 := by simp [Matrix.trace, lowerMatrix]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, hr, hl, weightMatrix, Matrix.trace_diagonal, smul_zero, smul_zero,
      add_zero, add_zero]
    have hre := Equiv.sum_comp (Equiv.mk (Fin.rev (n := n)) Fin.rev Fin.rev_rev Fin.rev_rev)
      fun j : Fin n => ((j : ℕ) : ℂ)
    rw [Finset.sum_sub_distrib, ← hre]
    simp [Fin.val_rev, Nat.sub_sub, add_comm]
  · have hx0 : x.trace = 0 := by
      simp [Matrix.trace_fin_two, hx 0 0 le_rfl, hx 1 1 le_rfl]
    rw [pushLie_symPowerExtension n hx0, hx 0 0 le_rfl, hx 1 0 (Fin.zero_le 1), zero_smul,
      zero_smul, add_zero, zero_add, Matrix.smul_apply, raiseMatrix, Matrix.of_apply,
      if_neg (by have : (j : ℕ) ≤ i := hij; omega), smul_zero]

end Ptolemy

end
