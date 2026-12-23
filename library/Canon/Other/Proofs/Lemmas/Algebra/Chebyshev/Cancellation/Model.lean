import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Triple
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A family of representations of skew-commuting triples

Weighted shifts on finitely supported functions on `ℤ`, acting from the right, represent
skew-commuting triples: the first element is diagonal with entries `xₙ + xₙ⁻¹`, `xₙ = t A^(2n)`,
and the others move the index by one step up or down. At a root of unity the Chebyshev polynomials
of the latter two have two nonzero entries in each row, which gives the product formula in this
family.
-/

noncomputable section

namespace Canon.SkewCommModel

open Polynomial Finsupp

/-- Endomorphisms of finitely supported functions on `ℤ`, composed as right actions. -/
abbrev RowAlg : Type := (Module.End ℂ (ℤ →₀ ℂ))ᵐᵒᵖ

/-- The basis vector at `n`. -/
abbrev e (n : ℤ) : ℤ →₀ ℂ := Finsupp.single n 1

/-- The diagonal operator with entries `a`. -/
def diagOp (a : ℤ → ℂ) : RowAlg :=
  MulOpposite.op (Finsupp.linearCombination ℂ fun n => a n • e n)

/-- The operator moving one step up with weight `u` and one step down with weight `d`. -/
def shiftOp (u d : ℤ → ℂ) : RowAlg :=
  MulOpposite.op (Finsupp.linearCombination ℂ fun n => u n • e (n + 1) + d n • e (n - 1))

/-- The row of an operator at `n`. -/
def row (P : RowAlg) (n : ℤ) : ℤ →₀ ℂ := P.unop (e n)

/-- The row of a product is moved by the second factor. -/
lemma row_mul (P Q : RowAlg) (n : ℤ) : row (P * Q) n = Q.unop (row P n) := rfl

/-- The row of the identity. -/
lemma row_one (n : ℤ) : row 1 n = e n := rfl

/-- The row of a sum. -/
lemma row_add (P Q : RowAlg) (n : ℤ) : row (P + Q) n = row P n + row Q n := rfl

/-- The row of a difference. -/
lemma row_sub (P Q : RowAlg) (n : ℤ) : row (P - Q) n = row P n - row Q n := rfl

/-- The row of a multiple. -/
lemma row_smul (r : ℂ) (P : RowAlg) (n : ℤ) : row (r • P) n = r • row P n := rfl

/-- Operators with the same rows are equal. -/
lemma ext_row {P Q : RowAlg} (h : ∀ n, row P n = row Q n) : P = Q :=
  MulOpposite.unop_injective (Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n))

/-- A diagonal operator on a basis vector. -/
@[simp] lemma diagOp_apply_e (a : ℤ → ℂ) (n : ℤ) : (diagOp a).unop (e n) = a n • e n := by
  simp [diagOp]

/-- A shift on a basis vector. -/
@[simp] lemma shiftOp_apply_e (u d : ℤ → ℂ) (n : ℤ) :
    (shiftOp u d).unop (e n) = u n • e (n + 1) + d n • e (n - 1) := by
  simp [shiftOp]

/-- The coordinates of a diagonal operator applied to a vector. -/
lemma diagOp_apply (a : ℤ → ℂ) (v : ℤ →₀ ℂ) (m : ℤ) :
    (diagOp a).unop v m = a m * v m := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw, mul_add]
  | single n r =>
    simp only [diagOp, MulOpposite.unop_op, linearCombination_single, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

/-- The coordinates of a shift applied to a vector. -/
lemma shiftOp_apply (u d : ℤ → ℂ) (v : ℤ →₀ ℂ) (m : ℤ) :
    (shiftOp u d).unop v m = u (m - 1) * v (m - 1) + d (m + 1) * v (m + 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]; ring
  | single n r =>
    simp only [shiftOp, MulOpposite.unop_op, linearCombination_single, Finsupp.smul_apply,
      Finsupp.add_apply, smul_eq_mul, Finsupp.single_apply]
    rcases eq_or_ne n (m - 1) with rfl | h1
    · rw [if_pos (by ring), if_neg (by omega), if_pos rfl, if_neg (by omega)]; ring
    rcases eq_or_ne n (m + 1) with rfl | h2
    · rw [if_neg (by omega), if_pos (by ring), if_neg (by omega), if_pos rfl]; ring
    rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]; ring

/-- Constant multiples of a shift multiply its weights. -/
lemma shiftOp_mul_left (r : ℂ) (u d : ℤ → ℂ) :
    shiftOp (fun n => r * u n) (fun n => r * d n) = r • shiftOp u d :=
  ext_row fun n => by simp [row, smul_add, mul_smul]

/-- A polynomial of a diagonal operator is diagonal. -/
lemma row_aeval_diagOp (a : ℤ → ℂ) (p : ℂ[X]) (n : ℤ) :
    row (aeval (diagOp a) p) n = p.eval (a n) • e n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, row_add, hp, hq, eval_add, add_smul]
  | monomial k r =>
    have hk : row (diagOp a ^ k) n = a n ^ k • e n := by
      induction k with
      | zero => simp [row_one]
      | succ k ih => rw [pow_succ, row_mul, ih, map_smul, diagOp_apply_e, smul_smul, ← pow_succ]
    rw [aeval_monomial, ← Algebra.smul_def, row_smul, hk, eval_monomial, smul_smul]

/-- The recursion of `T_k` of an operator, row by row. -/
lemma row_aeval_C_add_two (P : RowAlg) (k : ℕ) (n : ℤ) :
    row (aeval P (Chebyshev.C ℂ ((k + 2 : ℕ) : ℤ))) n =
      P.unop (row (aeval P (Chebyshev.C ℂ ((k + 1 : ℕ) : ℤ))) n) -
        row (aeval P (Chebyshev.C ℂ (k : ℤ))) n := by
  push_cast
  rw [Chebyshev.C_add_two, mul_comm X, map_sub, map_mul, aeval_X, row_sub, row_mul]

/-- `T_k` of a shift moves by at most `k`, with the parity of `k`, and its extreme entries are
products of weights. -/
lemma chebyshev_shiftOp (u d : ℤ → ℂ) (n : ℤ) (k : ℕ) :
    (∀ m, (n + k < m ∨ m < n - k ∨ ¬ (2 : ℤ) ∣ m - n - k) →
        row (aeval (shiftOp u d) (Chebyshev.C ℂ (k : ℤ))) n m = 0) ∧
      (k ≠ 0 → row (aeval (shiftOp u d) (Chebyshev.C ℂ (k : ℤ))) n (n + k) =
          ∏ i ∈ Finset.range k, u (n + i) ∧
        row (aeval (shiftOp u d) (Chebyshev.C ℂ (k : ℤ))) n (n - k) =
          ∏ i ∈ Finset.range k, d (n - i)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun m hm => ?_, fun h => absurd rfl h⟩
    have : m ≠ n := by rintro rfl; simp at hm
    have h2 : row (2 : RowAlg) n = (2 : ℂ) • e n := by
      rw [← one_add_one_eq_two, row_add, row_one, ← two_smul ℂ (e n)]
    rw [Nat.cast_zero, Chebyshev.C_zero, map_ofNat, h2, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne this, smul_zero]
  | one =>
    have hr : row (aeval (shiftOp u d) (Chebyshev.C ℂ ((1 : ℕ) : ℤ))) n =
        u n • e (n + 1) + d n • e (n - 1) := by
      simp [row, Chebyshev.C_one]
    simp only [hr, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    refine ⟨fun m hm => ?_, fun _ => ?_⟩
    · rw [if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_pos (by simp), if_neg (by omega), if_neg (by omega), if_pos (by simp)]
      simp
  | more k h0 h1 =>
    refine ⟨fun m hm => ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [row_aeval_C_add_two, Finsupp.sub_apply, shiftOp_apply, h0.1 m (by omega),
        h1.1 (m - 1) (by omega), h1.1 (m + 1) (by omega)]
      ring
    · rw [row_aeval_C_add_two, Finsupp.sub_apply, shiftOp_apply, h0.1 _ (by omega),
        h1.1 (n + ((k + 2 : ℕ) : ℤ) + 1) (by omega),
        show n + ((k + 2 : ℕ) : ℤ) - 1 = n + ((k + 1 : ℕ) : ℤ) by omega, (h1.2 (by omega)).1,
        Finset.prod_range_succ _ (k + 1)]
      ring
    · rw [row_aeval_C_add_two, Finsupp.sub_apply, shiftOp_apply, h0.1 _ (by omega),
        h1.1 (n - ((k + 2 : ℕ) : ℤ) - 1) (by omega),
        show n - ((k + 2 : ℕ) : ℤ) + 1 = n - ((k + 1 : ℕ) : ℤ) by omega, (h1.2 (by omega)).2,
        Finset.prod_range_succ _ (k + 1)]
      ring

variable (A : ℂˣ) (t : ℂ)

/-- The point `xₙ = t A^(2n)`. -/
def point (n : ℤ) : ℂ := t * ((A : ℂ) ^ 2) ^ n

/-- The diagonal entries `xₙ + xₙ⁻¹` of the first element. -/
def diagEntry (n : ℤ) : ℂ := point A t n + (point A t n)⁻¹

/-- The coefficient `1 / ((xₙ - xₙ⁻¹) (xₙ₋₁ - xₙ₋₁⁻¹))` of the homogeneous model. -/
def gap (n : ℤ) : ℂ :=
  ((point A t n - (point A t n)⁻¹) * (point A t (n - 1) - (point A t (n - 1))⁻¹))⁻¹

/-- The first element of the model. -/
def opA : RowAlg := diagOp (diagEntry A t)

/-- The second element of the model, with scale `r` and downward weights `f`. -/
def opB (r : ℂ) (f : ℤ → ℂ) : RowAlg := shiftOp (fun _ => r) (fun n => r * f n)

/-- The third element of the model, with scale `r` and downward weights `f`. -/
def opC (r : ℂ) (f : ℤ → ℂ) : RowAlg :=
  shiftOp (fun n => r * (((A⁻¹ : ℂˣ) : ℂ) * (point A t n)⁻¹))
    (fun n => r * (((A⁻¹ : ℂˣ) : ℂ) * point A t n * f n))

variable {A t}

/-- One step multiplies the point by `A²`. -/
lemma point_add_one (n : ℤ) : point A t (n + 1) = point A t n * (A : ℂ) ^ 2 := by
  rw [point, point, zpow_add_one₀ (pow_ne_zero 2 A.ne_zero), mul_assoc]

/-- One step back divides the point by `A²`. -/
lemma point_sub_one (n : ℤ) : point A t (n - 1) = point A t n / (A : ℂ) ^ 2 := by
  rw [point, point, zpow_sub_one₀ (pow_ne_zero 2 A.ne_zero), ← mul_assoc, div_eq_mul_inv]

/-- The points are nonzero. -/
lemma point_ne_zero (ht : t ≠ 0) (n : ℤ) : point A t n ≠ 0 :=
  mul_ne_zero ht (zpow_ne_zero _ (pow_ne_zero 2 A.ne_zero))

/-- The norm of every point is that of the base point. -/
lemma norm_point (hA : ‖(A : ℂ)‖ = 1) (n : ℤ) : ‖point A t n‖ = ‖t‖ := by
  simp [point, hA]

/-- Off the unit circle no point is its own inverse. -/
lemma point_sub_inv_ne_zero (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) (n : ℤ) :
    point A t n - (point A t n)⁻¹ ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.1 h)
  rw [norm_inv, norm_point hA] at this
  linarith [inv_lt_one_of_one_lt₀ ht]

/-- The `A`-commutator of the last two elements of the model is diagonal. -/
lemma opB_opC_rel (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) :
    (A : ℂ) • (opB r f * opC A t r f) - ((A⁻¹ : ℂˣ) : ℂ) • (opC A t r f * opB r f) =
      diagOp fun n => r ^ 2 * ((point A t (n + 1) - (((A⁻¹ : ℂˣ) : ℂ)) ^ 2 * (point A t n)⁻¹) *
        f (n + 1) + ((point A t (n - 1))⁻¹ - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * point A t n) * f n) := by
  refine ext_row fun n => ?_
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hx : point A t n ≠ 0 := point_ne_zero ht n
  simp only [row, MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, opB, opC, map_add, map_smul,
    shiftOp_apply_e, diagOp_apply_e, add_sub_cancel_right, sub_add_cancel]
  simp only [point_add_one, point_sub_one, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

/-- The first two elements have the third as their `A`-commutator. -/
lemma opA_opB_rel (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) :
    (A : ℂ) • (opA A t * opB r f) - ((A⁻¹ : ℂˣ) : ℂ) • (opB r f * opA A t) =
      ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • opC A t r f := by
  refine ext_row fun n => ?_
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hx : point A t n ≠ 0 := point_ne_zero ht n
  simp only [row, MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, opA, opB, opC, map_add,
    map_smul, shiftOp_apply_e, diagOp_apply_e, diagEntry, point_add_one, point_sub_one,
    Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

/-- The third and first elements have the second as their `A`-commutator. -/
lemma opC_opA_rel (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) :
    (A : ℂ) • (opC A t r f * opA A t) - ((A⁻¹ : ℂˣ) : ℂ) • (opA A t * opC A t r f) =
      ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • opB r f := by
  refine ext_row fun n => ?_
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hx : point A t n ≠ 0 := point_ne_zero ht n
  simp only [row, MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, opA, opB, opC, map_add,
    map_smul, shiftOp_apply_e, diagOp_apply_e, diagEntry, point_add_one, point_sub_one,
    Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

/-- The other curve `A ab - A² c` of the model is a shift too. -/
lemma opA_opB_third (ht : t ≠ 0) (r : ℂ) (f : ℤ → ℂ) :
    (A : ℂ) • (opA A t * opB r f) - (A : ℂ) ^ 2 • opC A t r f =
      shiftOp (fun n => r * ((A : ℂ) * point A t n))
        (fun n => r * ((A : ℂ) * (point A t n)⁻¹ * f n)) := by
  refine ext_row fun n => ?_
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hx : point A t n ≠ 0 := point_ne_zero ht n
  simp only [row, MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, opA, opB, opC,
    map_smul, shiftOp_apply_e, diagOp_apply_e, diagEntry, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

/-- With downward weights `s² + gap` and scale `r`, the commutator of the last two elements is
`(r s)²` times a multiple of the first. -/
lemma opB_opC_gap (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) (r s : ℂ) :
    (A : ℂ) • (opB r (fun n => s ^ 2 + gap A t n) * opC A t r (fun n => s ^ 2 + gap A t n)) -
        ((A⁻¹ : ℂˣ) : ℂ) •
          (opC A t r (fun n => s ^ 2 + gap A t n) * opB r (fun n => s ^ 2 + gap A t n)) =
      ((r * s) ^ 2 * ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) • opA A t := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  rw [opB_opC_rel ht0]
  refine ext_row fun n => ?_
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hgap : (point A t (n + 1) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (point A t n)⁻¹) * gap A t (n + 1) +
      ((point A t (n - 1))⁻¹ - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * point A t n) * gap A t n = 0 := by
    have e1 : point A t (n + 1) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (point A t n)⁻¹ =
        point A t (n + 1) - (point A t (n + 1))⁻¹ := by
      rw [point_add_one, mul_inv, Units.val_inv_eq_inv_val, inv_pow]; ring
    have e2 : (point A t (n - 1))⁻¹ - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * point A t n =
        -(point A t (n - 1) - (point A t (n - 1))⁻¹) := by
      rw [point_sub_one, Units.val_inv_eq_inv_val, inv_pow]; ring
    rw [e1, e2, gap, gap, add_sub_cancel_right]
    rw [mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (point_sub_inv_ne_zero hA ht (n + 1)),
      one_mul, neg_mul, mul_left_comm, mul_inv_cancel₀ (point_sub_inv_ne_zero hA ht (n - 1)),
      mul_one, add_neg_cancel]
  simp only [row, MulOpposite.unop_smul, LinearMap.smul_apply, opA, diagOp_apply_e, diagEntry,
    smul_smul]
  congr 1
  have hx : point A t n ≠ 0 := point_ne_zero ht0 n
  rw [point_add_one, point_sub_one, inv_div, Units.val_inv_eq_inv_val] at hgap ⊢
  linear_combination r ^ 2 * hgap

/-- The model at scale `r = s⁻¹` is a skew-commuting triple. -/
lemma isSkewCommTriple_model (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) {r s : ℂ} (hrs : r * s = 1) :
    IsSkewCommTriple A (opA A t) (opB r fun n => s ^ 2 + gap A t n)
      (opC A t r fun n => s ^ 2 + gap A t n) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  exact ⟨opA_opB_rel ht0 r _, by rw [opB_opC_gap hA ht r s, hrs, one_pow, one_mul],
    opC_opA_rel ht0 r _⟩

/-- The product of `k` consecutive points going up. -/
lemma prod_point_add (n : ℤ) (k : ℕ) :
    (∏ i ∈ Finset.range k, point A t (n + i)) * (A : ℂ) ^ k =
      point A t n ^ k * (A : ℂ) ^ (k ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : point A t (n + k) = point A t n * ((A : ℂ) ^ 2) ^ k := by
      rw [point, point, zpow_add₀ (pow_ne_zero 2 A.ne_zero), zpow_natCast, mul_assoc]
    rw [Finset.prod_range_succ, this]
    linear_combination (point A t n * ((A : ℂ) ^ 2) ^ k * (A : ℂ)) * ih

/-- The product of `k` consecutive points going down. -/
lemma prod_point_sub (n : ℤ) (k : ℕ) :
    (∏ i ∈ Finset.range k, point A t (n - i)) * (A : ℂ) ^ (k ^ 2) =
      point A t n ^ k * (A : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : point A t (n - k) * ((A : ℂ) ^ 2) ^ k = point A t n := by
      rw [point, point, zpow_sub₀ (pow_ne_zero 2 A.ne_zero), zpow_natCast, mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero k (pow_ne_zero 2 A.ne_zero))]
    rw [Finset.prod_range_succ]
    linear_combination (point A t (n - k) * ((A : ℂ) ^ 2) ^ k * (A : ℂ)) * ih +
      (point A t n ^ k * (A : ℂ) ^ k * (A : ℂ)) * this

/-- `T_k(x + x⁻¹) = x^k + x^(-k)`. -/
lemma eval_C_add_inv {x : ℂ} (hx : x ≠ 0) (k : ℕ) :
    (Chebyshev.C ℂ (k : ℤ)).eval (x + x⁻¹) = x ^ k + (x ^ k)⁻¹ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Chebyshev.C_zero]; norm_num
  | one => simp
  | more k h0 h1 =>
    push_cast at *
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, h0, h1]
    field_simp
    ring

/-- A shift whose `T_N` commutes with the first element up to `A^(2N)` has only the two extreme
entries in each row of `T_N`. -/
lemma row_chebyshev_shiftOp {N : ℕ} (hN : 0 < N) (hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) {u d : ℤ → ℂ}
    (hcomm : aeval (shiftOp u d) (Chebyshev.C ℂ (N : ℤ)) * opA A t =
      (A : ℂ) ^ (2 * N) • (opA A t * aeval (shiftOp u d) (Chebyshev.C ℂ (N : ℤ)))) (n : ℤ) :
    row (aeval (shiftOp u d) (Chebyshev.C ℂ (N : ℤ))) n =
      (∏ i ∈ Finset.range N, u (n + i)) • e (n + N) +
        (∏ i ∈ Finset.range N, d (n - i)) • e (n - N) := by
  set v := row (aeval (shiftOp u d) (Chebyshev.C ℂ (N : ℤ))) n with hv
  obtain ⟨hsupp, hext⟩ := chebyshev_shiftOp u d n N
  obtain ⟨hup, hdown⟩ := hext hN.ne'
  ext m
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne m (n + N) with rfl | h1
  · rw [if_pos rfl, if_neg (by omega), hup]; ring
  rcases eq_or_ne m (n - N) with rfl | h2
  · rw [if_neg (by omega), if_pos rfl, hdown]; ring
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), mul_zero, mul_zero, add_zero]
  by_contra hne
  have hm : ¬ (n + N < m ∨ m < n - N ∨ ¬ (2 : ℤ) ∣ m - n - N) := fun h => hne (hsupp m h)
  push Not at hm
  have hc := congrArg (fun P => row P n m) hcomm
  simp only [row_mul, row_smul, Finsupp.smul_apply, opA, diagOp_apply, smul_eq_mul] at hc
  rw [show row (diagOp (diagEntry A t)) n = diagEntry A t n • e n from diagOp_apply_e _ _,
    map_smul, Finsupp.smul_apply, smul_eq_mul] at hc
  change diagEntry A t m * v m = (A : ℂ) ^ (2 * N) * (diagEntry A t n * v m) at hc
  set ε := (A : ℂ) ^ (2 * N) with hεdef
  have hε : ε * ε = 1 := by
    rw [hεdef, ← pow_add, show 2 * N + 2 * N = 4 * N by ring, pow_mul]; exact hA4.pow_eq_one
  have hnε : ‖ε‖ = 1 := by simp [hεdef, hA]
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  have hd : diagEntry A t m = ε * diagEntry A t n :=
    mul_right_cancel₀ hne (by rw [hc, mul_assoc])
  have hfac : (point A t m - ε * point A t n) * (point A t m * (ε * point A t n) - 1) = 0 := by
    have hxm := point_ne_zero (A := A) ht0 m
    have hxn := point_ne_zero (A := A) ht0 n
    simp only [diagEntry] at hd
    field_simp at hd
    linear_combination ε * hd + point A t m * hε
  rcases mul_eq_zero.1 hfac with h | h
  · have hpow : ((A : ℂ) ^ 2) ^ (m - n) = ((A : ℂ) ^ 2) ^ (N : ℤ) := by
      rw [zpow_sub₀ (pow_ne_zero 2 A.ne_zero), zpow_natCast, ← pow_mul _ 2 N,
        div_eq_iff (zpow_ne_zero _ (pow_ne_zero 2 A.ne_zero))]
      have := sub_eq_zero.1 h
      simp only [point] at this
      exact mul_left_cancel₀ ht0 (by rw [this, hεdef]; ring)
    have hdvd : (N : ℤ) ∣ m - n := by
      have h4 : ((A : ℂ) ^ 4) ^ (m - n) = 1 := by
        rw [show ((A : ℂ) ^ 4) = ((A : ℂ) ^ 2) * ((A : ℂ) ^ 2) by ring, mul_zpow, hpow,
          zpow_natCast, ← mul_pow, show (A : ℂ) ^ 2 * (A : ℂ) ^ 2 = (A : ℂ) ^ 4 by ring,
          hA4.pow_eq_one]
      exact (hA4.zpow_eq_one_iff_dvd _).1 h4
    have hmn : m = n := by
      obtain ⟨q, hq⟩ := hdvd
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      have h1' : q < 1 := by
        by_contra hq1
        nlinarith [hm.1, lt_of_le_of_ne hm.1 h1]
      have h2' : -1 < q := by
        by_contra hq1
        nlinarith [hm.2.1, lt_of_le_of_ne hm.2.1 (Ne.symm h2)]
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    subst hmn
    obtain ⟨N', rfl⟩ : 2 ∣ N := by omega
    rw [sub_self, zpow_zero, zpow_natCast, ← pow_mul, show 2 * (2 * N') = 4 * N' by ring,
      pow_mul] at hpow
    exact hA4.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow.symm
  · have := congrArg norm (sub_eq_zero.1 h)
    simp [norm_point hA, hnε] at this
    nlinarith

/-- The product formula holds in the model. -/
lemma model_identity {N : ℕ} (hN : 0 < N) (hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) {r : ℂ} {f : ℤ → ℂ}
    (h : IsSkewCommTriple A (opA A t) (opB r f) (opC A t r f)) :
    aeval (opA A t) (Chebyshev.C ℂ (N : ℤ)) * aeval (opB r f) (Chebyshev.C ℂ (N : ℤ)) =
      (A : ℂ) ^ (N ^ 2) • aeval (opC A t r f) (Chebyshev.C ℂ (N : ℤ)) +
        ((A⁻¹ : ℂˣ) : ℂ) ^ (N ^ 2) •
          aeval ((A : ℂ) • (opA A t * opB r f) - (A : ℂ) ^ 2 • opC A t r f)
            (Chebyshev.C ℂ (N : ℤ)) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
  have hA4' : (A : ℂ) ^ (4 * N) = 1 := by rw [pow_mul]; exact hA4.pow_eq_one
  have hb := h.aeval_chebyshev_mul_comm' hA4'
  have hc := h.rotate.rotate.aeval_chebyshev_mul_comm hA4'
  have hz := h.flip.rotate.aeval_chebyshev_mul_comm' hA4'
  rw [opA_opB_third ht0] at hz ⊢
  refine ext_row fun n => ?_
  rw [row_mul, opA, row_aeval_diagOp, map_smul, row_add, row_smul, row_smul]
  change _ • row (aeval (opB r f) (Chebyshev.C ℂ (N : ℤ))) n = _
  simp only [opB, opC] at hb hc ⊢
  rw [row_chebyshev_shiftOp hN hA4 hA ht hb, row_chebyshev_shiftOp hN hA4 hA ht hc,
    row_chebyshev_shiftOp hN hA4 hA ht hz, diagEntry, eval_C_add_inv (point_ne_zero ht0 n)]
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hx := point_ne_zero (A := A) ht0 n
  have hpa : ∏ i ∈ Finset.range N, point A t (n + i) =
      point A t n ^ N * (A : ℂ) ^ (N ^ 2) / (A : ℂ) ^ N := by
    rw [eq_div_iff (pow_ne_zero _ hA0)]; exact prod_point_add n N
  have hps : ∏ i ∈ Finset.range N, point A t (n - i) =
      point A t n ^ N * (A : ℂ) ^ N / (A : ℂ) ^ (N ^ 2) := by
    rw [eq_div_iff (pow_ne_zero _ hA0)]; exact prod_point_sub n N
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib,
    hpa, hps, Units.val_inv_eq_inv_val, inv_pow]
  match_scalars <;> field_simp; ring

end Canon.SkewCommModel
