/-
The R-matrix of quantum `sl₂`: the `q`-exponential, the intertwining property, the hexagon
identities, and the negligible morphisms.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Canon.Lemmas.QuantumGroup.QBinomialTheorem
import Canon.QuantumSl2.RMatrix

/-!
# The R-matrix of quantum `sl₂`

This file proves that the R-matrix of quantum `sl₂` gives a braiding on restricted weight
modules, and that the negligible morphisms form a tensor ideal there.

* The truncated `q`-exponential: the coefficients `qExpCoeff`, the intertwining identity
  `qExp_mul_add` and the addition theorem `qExp_add`.
* A weight module is *restricted* (`QuantumSl2.WeightModuleB.IsRestricted`) when
  `E ^ n = F ^ n = 0` for every `n` with `[n]_q! = 0`.  On restricted modules the quasi-R-matrix
  intertwines the coproduct with a twisted coproduct, the Cartan part untwists it, and so the
  R-matrix followed by the flip is a morphism `X ⊗ Y → Y ⊗ X`
  (`QuantumSl2.WeightModuleB.braidingMatrix_mem`).
* The hexagon identities `(id ⊗ Δ) R = R₁₃ R₁₂` and `(Δ ⊗ id) R = R₁₃ R₂₃`, in matrix entries
  (`rMatrix_tensor_right_apply`, `rMatrix_tensor_left_apply`) and for the braiding matrices
  (`braidingMatrix_hexagon_forward`, `braidingMatrix_hexagon_reverse`); invertibility and
  naturality of the braiding matrices.
* The summands of tensor powers of the fundamental module contain the unit and are closed under
  tensor products (`QuantumSl2.isMonoidal_isFundamentalSummand`), and they are restricted
  (`QuantumSl2.IsFundamentalSummand.isRestricted`).
* The quantum trace `Tr(f K)` is cyclic, the partial trace weighted by `K` over the second factor
  of a morphism `X ⊗ Z ⟶ Y ⊗ Z` is a morphism `X ⟶ Y`
  (`QuantumSl2.WeightModuleB.partialTrace_mem`), and hence the negligible morphisms are stable
  under composition and under tensor products with arbitrary morphisms, on the left for
  restricted modules.
-/

namespace QuantumSl2

open QuantumGroup

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] (v : kˣ)

/-- The constant coefficient of the `q`-exponential is `1`. -/
@[simp]
theorem qExpCoeff_zero : qExpCoeff v 0 = 1 := by
  simp [qExpCoeff]

/-- The coefficient of the `q`-exponential, the exponent written as a binomial coefficient. -/
theorem qExpCoeff_eq (n : ℕ) : qExpCoeff v n = (v : k) ^ n.choose 2 / qFactorial v n := by
  rw [qExpCoeff, Nat.choose_two_right]

/-- The coefficient of the `q`-exponential vanishes when the quantum factorial does. -/
theorem qExpCoeff_of_eq_zero {n : ℕ} (h : qFactorial v n = 0) : qExpCoeff v n = 0 := by
  rw [qExpCoeff, h, div_zero]

/-- If `[n]!` is non-zero then so is `[m]!` for `m ≤ n`. -/
theorem qFactorial_ne_zero_of_le {m n : ℕ} (hmn : m ≤ n) (h : qFactorial v n ≠ 0) :
    qFactorial v m ≠ 0 := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · rw [qFactorial_succ] at h
      exact ih (by omega) (left_ne_zero_of_mul h)
    · obtain rfl : m = n + 1 := by omega
      exact h

/-- Recursion for the coefficients of the `q`-exponential: `c (n + 1) [n + 1] = v ^ n c n`. -/
theorem qExpCoeff_succ {n : ℕ} (h : qFactorial v (n + 1) ≠ 0) :
    qExpCoeff v (n + 1) * qInt v ((n : ℤ) + 1) = (v : k) ^ n * qExpCoeff v n := by
  have h' := h
  rw [qFactorial_succ] at h'
  have h1 := left_ne_zero_of_mul h'
  have h2 := right_ne_zero_of_mul h'
  rw [qExpCoeff_eq, qExpCoeff_eq, qFactorial_succ, Nat.choose_succ_succ', Nat.choose_one_right]
  field_simp
  ring

/-- `(a + b choose 2) = (a choose 2) + (b choose 2) + a b`. -/
theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' b 1, ih]
    simp only [Nat.choose_one_right]
    ring

/-- The coefficient identity behind the addition theorem of the `q`-exponential. -/
theorem qExpCoeff_add {a b : ℕ} (h : qFactorial v (a + b) ≠ 0) :
    qExpCoeff v (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a) =
      qExpCoeff v a * qExpCoeff v b * (v : k) ^ (2 * a * b) := by
  have hf := qBinomial_mul_qFactorial v (show a ≤ a + b by omega)
  rw [Nat.add_sub_cancel_left] at hf
  have ha := qFactorial_ne_zero_of_le v (show a ≤ a + b by omega) h
  have hb := qFactorial_ne_zero_of_le v (show b ≤ a + b by omega) h
  rw [qExpCoeff_eq, qExpCoeff_eq, qExpCoeff_eq, ← hf, choose_two_add]
  have hB : qBinomial v (a + b) a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hf
    exact h hf.symm
  field_simp
  ring

variable {v}

/-- The commutator of `a` with a power of `z`, when `a z - z a = b - b'`, `z b = v² b z` and
`b' z = v² z b'`. -/
theorem mul_pow_succ_of_comm {a b b' z : A} (hz : a * z - z * a = b - b')
    (hzb : z * b = ((v : k) ^ 2) • (b * z)) (hbz : b' * z = ((v : k) ^ 2) • (z * b')) (n : ℕ) :
    a * z ^ (n + 1) = z ^ (n + 1) * a +
      ((((v⁻¹ : kˣ) : k)) ^ n * qInt v ((n : ℤ) + 1)) • (z ^ n * b - b' * z ^ n) := by
  have hw : ((v⁻¹ : kˣ) : k) * (v : k) = 1 := by simp
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, qInt_one, mul_one, one_smul, one_mul,
      mul_one]
    rw [← hz]
    abel
  | succ n ih =>
    have e1 : a * z ^ (n + 1 + 1) = (a * z ^ (n + 1)) * z := by
      rw [pow_succ z (n + 1), mul_assoc]
    have e2 : b * z = (((v⁻¹ : kˣ) : k)) ^ 2 • (z * b) := by
      rw [hzb, smul_smul, ← mul_pow, hw, one_pow, one_smul]
    have e3 : z ^ (n + 1) * b' = (((v⁻¹ : kˣ) : k)) ^ (2 * (n + 1)) • (b' * z ^ (n + 1)) := by
      rw [qcomm_pow_right v hbz (n + 1), smul_smul, ← mul_pow, hw, one_pow, one_smul]
    have e4 : a * z = z * a + b - b' := by
      rw [add_sub_assoc, ← hz]
      abel
    have e5 : z ^ n * b * z = (((v⁻¹ : kˣ) : k)) ^ 2 • (z ^ (n + 1) * b) := by
      rw [mul_assoc, e2, mul_smul_comm, ← mul_assoc, ← pow_succ]
    have q1 := qInt_add_one v ((n : ℤ) + 1)
    have q2 := qInt_add_one' v ((n : ℤ) + 1)
    have p1 : ((v ^ ((n : ℤ) + 1) : kˣ) : k) = (v : k) ^ (n + 1) := by
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Units.val_pow_eq_pow_val]
    have p2 : ((v ^ (-((n : ℤ) + 1)) : kˣ) : k) = (((v⁻¹ : kˣ) : k)) ^ (n + 1) := by
      rw [show (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        ← inv_pow, Units.val_pow_eq_pow_val]
    rw [p2] at q1
    rw [p1] at q2
    rw [e1, ih, add_mul, smul_mul_assoc, sub_mul, mul_assoc (z ^ (n + 1)) a z, e4, mul_sub,
      mul_add, ← mul_assoc, ← pow_succ, e3, e5, mul_assoc b' (z ^ n) z, ← pow_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hwn : (((v⁻¹ : kˣ) : k)) ^ (n + 1) * (v : k) ^ (n + 1) = 1 := by
      rw [← mul_pow, hw, one_pow]
    simp only [Units.val_inv_eq_inv_val] at hw hwn q1 q2 ⊢
    generalize ((v : k))⁻¹ = w at hw hwn q1 q2 ⊢
    match_scalars
    · ring
    · rw [q2]
      linear_combination (-1 : k) * hwn
    · rw [q1]
      linear_combination (w ^ n * qInt v ((n : ℤ) + 1)) * hw

/-- The `q`-exponential truncated at `0` is `0`. -/
theorem qExp_zero (v : kˣ) (z : A) : qExp v 0 z = 0 := by
  simp [qExp]

/-- The `q`-exponential truncated at `N + 1` adds the term of degree `N`. -/
theorem qExp_succ (v : kˣ) (N : ℕ) (z : A) :
    qExp v (N + 1) z = qExp v N z + qExpCoeff v N • z ^ N := by
  rw [qExp, qExp, Finset.sum_range_succ]

/-- The `q`-exponential truncated at `1` is `1`. -/
theorem qExp_one (v : kˣ) (z : A) : qExp v 1 z = 1 := by
  rw [qExp_succ, qExp_zero, zero_add, qExpCoeff_zero, pow_zero, one_smul]

/-- The truncated `q`-exponential of `z` intertwines `a + b` and `a + b'`, up to a boundary
term. -/
theorem add_mul_qExp_sub {a b b' z : A} (hz : a * z - z * a = b - b')
    (hzb : z * b = ((v : k) ^ 2) • (b * z)) (hbz : b' * z = ((v : k) ^ 2) • (z * b'))
    (hT : ∀ n, qFactorial v (n + 1) = 0 → z ^ n * b = b' * z ^ n) (M : ℕ) :
    (a + b') * qExp v (M + 1) z - qExp v (M + 1) z * (a + b) =
      -(qExpCoeff v M • (z ^ M * b - b' * z ^ M)) := by
  induction M with
  | zero =>
    rw [qExp_one, qExpCoeff_zero]
    simp only [mul_one, one_mul, pow_zero, one_smul]
    abel
  | succ M ih =>
    have hc := mul_pow_succ_of_comm hz hzb hbz M
    have key : (qExpCoeff v (M + 1) * ((((v⁻¹ : kˣ) : k)) ^ M * qInt v ((M : ℤ) + 1)) -
        qExpCoeff v M) • (z ^ M * b - b' * z ^ M) = 0 := by
      by_cases h0 : qFactorial v (M + 1) = 0
      · rw [hT M h0, sub_self, smul_zero]
      · have h1 := qExpCoeff_succ v h0
        have hw : (((v⁻¹ : kˣ) : k)) ^ M * (v : k) ^ M = 1 := by
          rw [← mul_pow]
          simp
        have : qExpCoeff v (M + 1) * ((((v⁻¹ : kˣ) : k)) ^ M * qInt v ((M : ℤ) + 1)) -
            qExpCoeff v M = 0 := by
          linear_combination (((v⁻¹ : kˣ) : k)) ^ M * h1 + qExpCoeff v M * hw
        rw [this, zero_smul]
    have step : (a + b') * z ^ (M + 1) - z ^ (M + 1) * (a + b) =
        ((((v⁻¹ : kˣ) : k)) ^ M * qInt v ((M : ℤ) + 1)) • (z ^ M * b - b' * z ^ M) -
          (z ^ (M + 1) * b - b' * z ^ (M + 1)) := by
      rw [add_mul, mul_add, hc]
      abel
    calc (a + b') * qExp v (M + 1 + 1) z - qExp v (M + 1 + 1) z * (a + b)
        = ((a + b') * qExp v (M + 1) z - qExp v (M + 1) z * (a + b)) +
            qExpCoeff v (M + 1) • ((a + b') * z ^ (M + 1) - z ^ (M + 1) * (a + b)) := by
          rw [qExp_succ v (M + 1)]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
          abel
      _ = -(qExpCoeff v (M + 1) • (z ^ (M + 1) * b - b' * z ^ (M + 1))) +
            (qExpCoeff v (M + 1) * ((((v⁻¹ : kˣ) : k)) ^ M * qInt v ((M : ℤ) + 1)) -
              qExpCoeff v M) • (z ^ M * b - b' * z ^ M) := by
          rw [ih, step]
          module
      _ = -(qExpCoeff v (M + 1) • (z ^ (M + 1) * b - b' * z ^ (M + 1))) := by
          rw [key, add_zero]

/-- The truncated `q`-exponential of `z` intertwines `a + b` and `a + b'` when
`a z - z a = b - b'`, `z b = v² b z`, `b' z = v² z b'`, provided the terms beyond the truncation
vanish. -/
theorem qExp_mul_add {a b b' z : A} (hz : a * z - z * a = b - b')
    (hzb : z * b = ((v : k) ^ 2) • (b * z)) (hbz : b' * z = ((v : k) ^ 2) • (z * b')) (N : ℕ)
    (hT : ∀ n, N ≤ n + 1 ∨ qFactorial v (n + 1) = 0 → z ^ n * b = b' * z ^ n) :
    qExp v N z * (a + b) = (a + b') * qExp v N z := by
  rcases N with _ | M
  · rw [qExp_zero, zero_mul, mul_zero]
  · have h := add_mul_qExp_sub hz hzb hbz (fun n hn => hT n (Or.inr hn)) M
    rw [hT M (Or.inl le_rfl), sub_self, smul_zero, neg_zero, sub_eq_zero] at h
    exact h.symm

/-- A sum over the triangle `a + b < N`, written along the antidiagonals, is the sum over the
square when the terms with `N ≤ a + b` vanish. -/
theorem sum_range_sum_range_succ_sub {M : Type*} [AddCommMonoid M] (N : ℕ) (G : ℕ → ℕ → M)
    (hG : ∀ a b, N ≤ a + b → G a b = 0) :
    ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1), G a (n - a) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, G a b := by
  rw [Finset.sum_comm' (s' := fun a => Finset.Ico a N) (t' := Finset.range N)
    (h := fun n a => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hb' => hG a b ?_
  · simp only [Finset.mem_range] at hb ⊢
    omega
  · simp only [Finset.mem_range] at ha hb hb'
    omega

/-- **Addition theorem for the truncated `q`-exponential.**  If `y x = v² x y` and the monomials
`x ^ a y ^ b` beyond the truncation vanish, then `exp_q (x + y) = exp_q y * exp_q x`. -/
theorem qExp_add {x y : A} (h : y * x = ((v : k) ^ 2) • (x * y)) (N : ℕ)
    (h0 : ∀ a b, N ≤ a + b ∨ qFactorial v (a + b) = 0 → x ^ a * y ^ b = 0) :
    qExp v N (x + y) = qExp v N y * qExp v N x := by
  have lhs : qExp v N (x + y) = ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1),
      (qExpCoeff v a * qExpCoeff v (n - a) * (v : k) ^ (2 * a * (n - a))) •
        (x ^ a * y ^ (n - a)) := by
    rw [qExp]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_pow_of_qcomm v h n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hn : a + (n - a) = n := by omega
    by_cases hf : qFactorial v n = 0
    · rw [h0 a (n - a) (Or.inr (by rw [hn]; exact hf)), smul_zero, smul_zero, smul_zero]
    · have := qExpCoeff_add (a := a) (b := n - a) v (by rw [hn]; exact hf)
      rw [hn] at this
      rw [smul_smul, this]
  have rhs : qExp v N y * qExp v N x = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (qExpCoeff v a * qExpCoeff v b * (v : k) ^ (2 * a * b)) • (x ^ a * y ^ b) := by
    rw [qExp, qExp, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, qcomm_pow_pow v h b a, smul_smul]
    congr 1
    ring
  rw [lhs, rhs]
  exact sum_range_sum_range_succ_sub N
    (fun a b => (qExpCoeff v a * qExpCoeff v b * (v : k) ^ (2 * a * b)) • (x ^ a * y ^ b))
    fun a b hab => by rw [h0 a b (Or.inl hab), smul_zero]

/-- The truncation of the `q`-exponential may be changed beyond the order of nilpotency. -/
theorem qExp_eq_of_pow_eq_zero {z : A} {N M : ℕ} (hNM : N ≤ M) (hz : z ^ N = 0) :
    qExp v M z = qExp v N z := by
  rw [qExp, qExp]
  refine (Finset.sum_subset (Finset.range_mono hNM) fun n _ hn => ?_).symm
  rw [Finset.mem_range, not_lt] at hn
  rw [← Nat.sub_add_cancel hn, pow_add, hz, mul_zero, smul_zero]

/-- The truncated `q`-exponential of a nilpotent element is invertible. -/
theorem isUnit_qExp {z : A} {N : ℕ} (hz : z ^ N = 0) : IsUnit (qExp v N z) := by
  rcases N with _ | N
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by rw [← hz, pow_zero])
    exact isUnit_of_subsingleton _
  · have e : qExp v (N + 1) z =
        1 + z * ∑ n ∈ Finset.range N, qExpCoeff v (n + 1) • z ^ n := by
      rw [qExp, Finset.sum_range_succ', qExpCoeff_zero, pow_zero, one_smul, add_comm,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_smul_comm, ← pow_succ']
    rw [e]
    have hc : Commute z (∑ n ∈ Finset.range N, qExpCoeff v (n + 1) • z ^ n) :=
      Commute.sum_right _ _ _ fun n _ => ((Commute.refl z).pow_right n).smul_right _
    exact IsNilpotent.isUnit_one_add (hc.isNilpotent_mul_right ⟨N + 1, hz⟩)

end QuantumSl2

namespace QuantumSl2

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

section WtShift

variable {l m n p : Type*}

/-- A matrix shifts weights by `d` (for weight functions on its row and column indices) when its
entry at `(i, j)` vanishes unless the weight of `i` is the weight of `j` plus `d`. -/
def WtShift (wm : m → ℤ) (wn : n → ℤ) (d : ℤ) (M : Matrix m n k) : Prop :=
  ∀ i j, M i j ≠ 0 → wm i = wn j + d

variable {wl : l → ℤ} {wm : m → ℤ} {wn : n → ℤ} {wp : p → ℤ} {d e : ℤ}

/-- The zero matrix shifts weights by any amount. -/
theorem WtShift.zero : WtShift wm wn d (0 : Matrix m n k) :=
  fun _ _ h => absurd rfl h

/-- Sums of matrices shifting weights by `d` shift weights by `d`. -/
theorem WtShift.add {A B : Matrix m n k} (hA : WtShift wm wn d A) (hB : WtShift wm wn d B) :
    WtShift wm wn d (A + B) := by
  intro i j h
  by_cases hf : A i j = 0
  · exact hB i j fun hg => h (by rw [Matrix.add_apply, hf, hg, add_zero])
  · exact hA i j hf

/-- Scalar multiples of a matrix shifting weights by `d` shift weights by `d`. -/
theorem WtShift.smul {A : Matrix m n k} (hA : WtShift wm wn d A) (c : k) :
    WtShift wm wn d (c • A) :=
  fun i j h => hA i j fun hf => h (by rw [Matrix.smul_apply, hf, smul_zero])

/-- Finite sums of matrices shifting weights by `d` shift weights by `d`. -/
theorem WtShift.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix m n k}
    (hA : ∀ a ∈ s, WtShift wm wn d (A a)) : WtShift wm wn d (∑ a ∈ s, A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtShift.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hA b (Finset.mem_insert_of_mem hb))

/-- Products of weight-shifting matrices shift weights by the sum of the shifts. -/
theorem WtShift.mul [Fintype m] {A : Matrix l m k} {B : Matrix m n k}
    (hA : WtShift wl wm d A) (hB : WtShift wm wn e B) : WtShift wl wn (d + e) (A * B) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA i a (left_ne_zero_of_mul ha), hB a j (right_ne_zero_of_mul ha)]
  ring

/-- Diagonal matrices preserve weights. -/
theorem WtShift.diagonal [DecidableEq m] (c : m → k) : WtShift wm wm 0 (Matrix.diagonal c) := by
  intro i j h
  by_cases hij : i = j
  · rw [hij, add_zero]
  · exact absurd (Matrix.diagonal_apply_ne c hij) h

/-- The identity matrix preserves weights. -/
theorem WtShift.one [DecidableEq m] : WtShift wm wm 0 (1 : Matrix m m k) := by
  rw [← Matrix.diagonal_one]
  exact WtShift.diagonal _

/-- The `r`-th power of a matrix shifting weights by `d` shifts weights by `r d`. -/
theorem WtShift.pow [Fintype m] [DecidableEq m] {A : Matrix m m k} (hA : WtShift wm wm d A)
    (r : ℕ) : WtShift wm wm (r * d) (A ^ r) := by
  induction r with
  | zero => simpa using WtShift.one
  | succ r ih =>
    rw [pow_succ]
    have := ih.mul hA
    rwa [show (r : ℤ) * d + d = ((r + 1 : ℕ) : ℤ) * d by push_cast; ring] at this

/-- Kronecker products of weight-shifting matrices shift the sum of the weights by the sum of the
shifts. -/
theorem WtShift.kronecker {A : Matrix l m k} {B : Matrix n p k} (hA : WtShift wl wm d A)
    (hB : WtShift wn wp e B) :
    WtShift (fun i : l × n => wl i.1 + wn i.2) (fun j : m × p => wm j.1 + wp j.2) (d + e)
      (A ⊗ₖ B) := by
  rintro ⟨i, i'⟩ ⟨j, j'⟩ h
  rw [Matrix.kroneckerMap_apply] at h
  change wl i + wn i' = wm j + wp j' + (d + e)
  rw [hA i j (left_ne_zero_of_mul h), hB i' j' (right_ne_zero_of_mul h)]
  ring

/-- A matrix preserves weights if and only if it commutes with the diagonal matrices given by
functions of the weight. -/
theorem wtShift_zero_iff [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n k) :
    WtShift wm wn 0 M ↔
      ∀ φ : ℤ → k,
        M * Matrix.diagonal (fun j => φ (wn j)) = Matrix.diagonal (fun i => φ (wm i)) * M := by
  constructor
  · intro h φ
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hM : M i j = 0
    · rw [hM, zero_mul, mul_zero]
    · rw [h i j hM, add_zero, mul_comm]
  · intro h i j hM
    have := congrFun (congrFun (h fun w => if w = wn j then 1 else 0) i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, mul_one] at this
    by_contra hne
    rw [add_zero] at hne
    rw [if_neg hne, zero_mul] at this
    exact hM this

/-- Replacing the shift by an equal one. -/
theorem WtShift.congr {A : Matrix m n k} (hA : WtShift wm wn d A) (h : d = e) :
    WtShift wm wn e A :=
  h ▸ hA

/-- A matrix shifting weights by a non-zero amount vanishes on the diagonal blocks; in
particular its power of exponent the number of indices vanishes. -/
theorem WtShift.pow_card_eq_zero [Fintype m] [DecidableEq m] {A : Matrix m m k}
    (hA : WtShift wm wm d A) (hd : d ≠ 0) {r : ℕ} (hr : Fintype.card m ≤ r) : A ^ r = 0 := by
  have key : ∀ (r : ℕ) (i j : m), (A ^ r) i j ≠ 0 →
      ∀ t ∈ Finset.range (r + 1), wm j + t * d ∈ Finset.image wm Finset.univ := by
    intro r
    induction r with
    | zero =>
      intro i j _ t ht
      rw [Finset.mem_range] at ht
      obtain rfl : t = 0 := by omega
      simp
    | succ r ih =>
      intro i j h t ht
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rcases t with _ | t
      · simp
      · have h1 := ih i a (left_ne_zero_of_mul ha) t (by
          rw [Finset.mem_range] at ht ⊢
          omega)
        rw [hA a j (right_ne_zero_of_mul ha)] at h1
        rwa [show wm j + ((t + 1 : ℕ) : ℤ) * d = wm j + d + (t : ℤ) * d by push_cast; ring]
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, (A ^ r) i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext hall)
  have h1 := key r i j hij
  have h2 : (Finset.range (r + 1)).card ≤ (Finset.image wm Finset.univ).card :=
    Finset.card_le_card_of_injOn (fun t : ℕ => wm j + t * d) (fun t ht => h1 t (by simpa using ht))
      (fun a _ b _ hab => by
        have : (a : ℤ) * d = b * d := by linarith
        exact_mod_cast mul_right_cancel₀ hd this)
  have h3 : (Finset.image wm Finset.univ).card ≤ Fintype.card m := Finset.card_image_le
  rw [Finset.card_range] at h2
  omega

end WtShift

section Kronecker

variable {l m n p : Type*}

/-- Powers of a Kronecker product of square matrices. -/
theorem kronecker_pow [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (r : ℕ) : (A ⊗ₖ B) ^ r = (A ^ r) ⊗ₖ (B ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-- Swapping the factors of a Kronecker product. -/
theorem kronecker_submatrix_swap (A : Matrix l m k) (B : Matrix n p k) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_comm]

/-- The `q`-exponential of a scalar multiple of a Kronecker product, term by term. -/
theorem qExp_smul_kronecker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (v : kˣ)
    (N : ℕ) (c : k) (A : Matrix m m k) (B : Matrix n n k) :
    qExp v N (c • (A ⊗ₖ B)) =
      ∑ r ∈ Finset.range N, (qExpCoeff v r * c ^ r) • ((A ^ r) ⊗ₖ (B ^ r)) := by
  rw [qExp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_pow, kronecker_pow, smul_smul]

/-- Multiplying with a matrix whose rows are swapped: the swap may be moved to the columns of
the other factor. -/
theorem mul_submatrix_swap {a b : Type*} [Fintype a] [Fintype b] (N : Matrix l (b × a) k)
    (M : Matrix (a × b) n k) :
    N * M.submatrix Prod.swap id = N.submatrix id Prod.swap * M := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact (Equiv.sum_comp (Equiv.prodComm a b) fun l => N i l * M l.swap j).symm

/-- An intertwining relation `T z = z' T` passes to the truncated `q`-exponentials. -/
theorem mul_qExp_of_intertwine [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (v : kˣ)
    (T : Matrix m n k) (z : Matrix n n k) (z' : Matrix m m k) (h : T * z = z' * T) (N : ℕ) :
    T * qExp v N z = qExp v N z' * T := by
  have hpow : ∀ r : ℕ, T * z ^ r = z' ^ r * T := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
        ← pow_succ]
  rw [qExp, qExp, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, hpow, Matrix.smul_mul]

end Kronecker

namespace WeightModuleB

variable {s : kˣ}

/-- The scalar `q - q⁻¹`. -/
def lam (q : kˣ) : k :=
  (q : k) - ((q⁻¹ : kˣ) : k)

/-- The quasi-R-matrix as the `q`-exponential of `(q - q⁻¹) E ⊗ F`. -/
theorem theta_def {q : kˣ} (X Y : WeightModuleB q) :
    theta X Y = qExp q (Fintype.card X.ι) (lam q • (X.E ⊗ₖ Y.F)) :=
  rfl

/-- `E` raises weights by `2`. -/
theorem wtShift_E {q : kˣ} (X : WeightModuleB q) : WtShift X.wt X.wt 2 X.E :=
  X.E_wt

/-- `F` lowers weights by `2`. -/
theorem wtShift_F {q : kˣ} (X : WeightModuleB q) : WtShift X.wt X.wt (-2) X.F :=
  fun i j h => by rw [X.F_wt i j h, sub_eq_add_neg]

/-- `E ^ r = 0` once `r` is at least the dimension of the module. -/
theorem E_pow_eq_zero {q : kˣ} (X : WeightModuleB q) {r : ℕ} (hr : Fintype.card X.ι ≤ r) :
    X.E ^ r = 0 :=
  (wtShift_E X).pow_card_eq_zero (by norm_num) hr

/-- `F ^ r = 0` once `r` is at least the dimension of the module. -/
theorem F_pow_eq_zero {q : kˣ} (X : WeightModuleB q) {r : ℕ} (hr : Fintype.card X.ι ≤ r) :
    X.F ^ r = 0 :=
  (wtShift_F X).pow_card_eq_zero (by norm_num) hr

/-- `(s ^ 2) ^ 2 = s ^ 4` in the ground field. -/
theorem sq_val_sq (s : kˣ) : ((s ^ 2 : kˣ) : k) ^ 2 = ((s ^ (4 : ℤ) : kˣ) : k) := by
  rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  rfl

/-- `(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem lam_smul_comm {q : kˣ} (X : WeightModuleB q) :
    lam q • (X.E * X.F - X.F * X.E) = X.K - X.Kinv := by
  rw [X.comm, K, Kinv, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, lam]
  rw [QuantumGroup.sub_inv_mul_qInt]

/-- The quasi-R-matrix intertwines `Δ E = E ⊗ K + 1 ⊗ E` with `E ⊗ K⁻¹ + 1 ⊗ E`. -/
theorem theta_mul_E (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X) :
    theta X Y * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X.E ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) * theta X Y := by
  have hz : (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) ^ Fintype.card X.ι = 0 := by
    rw [smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker, smul_zero]
  rw [theta_def, ← qExp_eq_of_pow_eq_zero (Nat.le_succ _) hz,
    add_comm (X.E ⊗ₖ Y.K), add_comm (X.E ⊗ₖ Y.Kinv)]
  refine qExp_mul_add ?_ ?_ ?_ _ ?_
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kronecker_sub,
      ← Matrix.kronecker_smul, lam_smul_comm, kronecker_sub]
  · simp only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, F_mul_K_sq,
      Matrix.kronecker_smul, sq_val_sq]
    rw [smul_comm]
  · simp only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, Kinv_mul_F_sq,
      Matrix.kronecker_smul, sq_val_sq]
    rw [smul_comm]
  · intro n hn
    have hE : X.E ^ (n + 1) = 0 := by
      rcases hn with hn | hn
      · exact E_pow_eq_zero X (by omega)
      · exact (hX _ hn).1
    rw [smul_pow, kronecker_pow, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ', hE, Matrix.zero_kronecker,
      Matrix.zero_kronecker]

/-- The quasi-R-matrix intertwines `Δ F = F ⊗ 1 + K⁻¹ ⊗ F` with `F ⊗ 1 + K ⊗ F`. -/
theorem theta_mul_F (X Y : WeightModuleB (s ^ 2)) (hY : IsRestricted Y) :
    theta X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.F) * theta X Y := by
  have hz : (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) ^ Fintype.card X.ι = 0 := by
    rw [smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker, smul_zero]
  rw [theta_def, ← qExp_eq_of_pow_eq_zero (Nat.le_add_right _ (Fintype.card Y.ι)) hz]
  refine qExp_mul_add ?_ ?_ ?_ _ ?_
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← sub_kronecker,
      ← Matrix.smul_kronecker, ← neg_sub (X.E * X.F), smul_neg, lam_smul_comm, neg_sub,
      sub_kronecker]
  · simp only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, E_mul_Kinv_sq,
      Matrix.smul_kronecker, sq_val_sq]
    rw [smul_comm]
  · simp only [smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, K_mul_E_sq,
      Matrix.smul_kronecker, sq_val_sq]
    rw [smul_comm]
  · intro n hn
    have hF : Y.F ^ (n + 1) = 0 := by
      rcases hn with hn | hn
      · exact F_pow_eq_zero Y (by omega)
      · exact (hY _ hn).2
    rw [smul_pow, kronecker_pow, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ', hF, Matrix.kronecker_zero,
      Matrix.kronecker_zero]

/-- The entries of the Cartan part of the R-matrix. -/
theorem cartan_apply (X Y : WeightModuleB (s ^ 2)) (p p' : X.ι × Y.ι) :
    cartan X Y p p' = if p = p' then ((s ^ (X.wt p.1 * Y.wt p.2) : kˣ) : k) else 0 :=
  Matrix.diagonal_apply _ _ _

/-- The Cartan part conjugates `E ⊗ K⁻¹ + 1 ⊗ E` into the opposite coproduct `E ⊗ 1 + K ⊗ E`. -/
theorem cartan_mul_E (X Y : WeightModuleB (s ^ 2)) :
    cartan X Y * (X.E ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.E) * cartan X Y := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [cartan, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, mul_add, add_mul]
  congr 1
  · by_cases hy : y = y'
    · subst hy
      by_cases hE : X.E x x' = 0
      · simp [hE]
      · rw [Kinv_apply_sq, if_pos rfl, Matrix.one_apply_eq, X.E_wt x x' hE, mul_one]
        have : ((s ^ ((X.wt x' + 2) * Y.wt y) : kˣ) : k) * ((s ^ (-(2 * Y.wt y)) : kˣ) : k) =
            ((s ^ (X.wt x' * Y.wt y) : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination X.E x x' * this
    · simp [Kinv_apply_sq, hy, Matrix.one_apply_ne hy]
  · by_cases hx : x = x'
    · subst hx
      by_cases hE : Y.E y y' = 0
      · simp [hE]
      · rw [K_apply_sq, if_pos rfl, Matrix.one_apply_eq, Y.E_wt y y' hE, one_mul]
        have : ((s ^ (X.wt x * (Y.wt y' + 2)) : kˣ) : k) =
            ((s ^ (2 * X.wt x) : kˣ) : k) * ((s ^ (X.wt x * Y.wt y') : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination Y.E y y' * this
    · simp [K_apply_sq, hx, Matrix.one_apply_ne hx]

/-- The Cartan part conjugates `F ⊗ 1 + K ⊗ F` into the opposite coproduct `F ⊗ K⁻¹ + 1 ⊗ F`. -/
theorem cartan_mul_F (X Y : WeightModuleB (s ^ 2)) :
    cartan X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.F) =
      (X.F ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.F) * cartan X Y := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [cartan, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, mul_add, add_mul]
  congr 1
  · by_cases hy : y = y'
    · subst hy
      by_cases hF : X.F x x' = 0
      · simp [hF]
      · rw [Kinv_apply_sq, if_pos rfl, Matrix.one_apply_eq, X.F_wt x x' hF, mul_one]
        have : ((s ^ ((X.wt x' - 2) * Y.wt y) : kˣ) : k) =
            ((s ^ (-(2 * Y.wt y)) : kˣ) : k) * ((s ^ (X.wt x' * Y.wt y) : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination X.F x x' * this
    · simp [Kinv_apply_sq, hy, Matrix.one_apply_ne hy]
  · by_cases hx : x = x'
    · subst hx
      by_cases hF : Y.F y y' = 0
      · simp [hF]
      · rw [K_apply_sq, if_pos rfl, Matrix.one_apply_eq, Y.F_wt y y' hF, one_mul]
        have : ((s ^ (X.wt x * (Y.wt y' - 2)) : kˣ) : k) * ((s ^ (2 * X.wt x) : kˣ) : k) =
            ((s ^ (X.wt x * Y.wt y') : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination Y.F y y' * this
    · simp [K_apply_sq, hx, Matrix.one_apply_ne hx]

/-- The R-matrix intertwines the coproduct of `E` with the opposite coproduct. -/
theorem rMatrix_mul_E (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X) :
    rMatrix X Y * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.E) * rMatrix X Y := by
  rw [rMatrix, Matrix.mul_assoc, theta_mul_E X Y hX, ← Matrix.mul_assoc, cartan_mul_E,
    Matrix.mul_assoc]

/-- The R-matrix intertwines the coproduct of `F` with the opposite coproduct. -/
theorem rMatrix_mul_F (X Y : WeightModuleB (s ^ 2)) (hY : IsRestricted Y) :
    rMatrix X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (X.F ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.F) * rMatrix X Y := by
  rw [rMatrix, Matrix.mul_assoc, theta_mul_F X Y hY, ← Matrix.mul_assoc, cartan_mul_F,
    Matrix.mul_assoc]

/-- The matrix inverse of an invertible morphism of weight modules is a morphism. -/
theorem mem_homSubmodule_of_inverse {X Y : WeightModuleB (s ^ 2)} {f : Matrix Y.ι X.ι k}
    (hf : f ∈ homSubmodule X Y) {g : Matrix X.ι Y.ι k} (h1 : g * f = 1) (h2 : f * g = 1) :
    g ∈ homSubmodule Y X := by
  obtain ⟨hE, hF, hw⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · calc g * Y.E = g * Y.E * (f * g) := by rw [h2, Matrix.mul_one]
      _ = g * (Y.E * f) * g := by simp only [Matrix.mul_assoc]
      _ = g * f * X.E * g := by rw [← hE]; simp only [Matrix.mul_assoc]
      _ = X.E * g := by rw [h1, Matrix.one_mul]
  · calc g * Y.F = g * Y.F * (f * g) := by rw [h2, Matrix.mul_one]
      _ = g * (Y.F * f) * g := by simp only [Matrix.mul_assoc]
      _ = g * f * X.F * g := by rw [← hF]; simp only [Matrix.mul_assoc]
      _ = X.F * g := by rw [h1, Matrix.one_mul]
  · have hw' : WtShift Y.wt X.wt 0 f := fun i j h => by rw [hw i j h, add_zero]
    rw [wtShift_zero_iff] at hw'
    have hg : WtShift X.wt Y.wt 0 g := by
      rw [wtShift_zero_iff]
      intro φ
      calc g * Matrix.diagonal (fun j => φ (Y.wt j))
          = g * Matrix.diagonal (fun j => φ (Y.wt j)) * (f * g) := by rw [h2, Matrix.mul_one]
        _ = g * (Matrix.diagonal (fun j => φ (Y.wt j)) * f) * g := by simp only [Matrix.mul_assoc]
        _ = g * f * Matrix.diagonal (fun i => φ (X.wt i)) * g := by
            rw [← hw' φ]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => φ (X.wt i)) * g := by rw [h1, Matrix.one_mul]
    intro i j h
    rw [hg i j h, add_zero]

/-- The quasi-R-matrix preserves the total weight. -/
theorem wtShift_theta (X Y : WeightModuleB (s ^ 2)) :
    WtShift (tensorObj X Y).wt (tensorObj X Y).wt 0 (theta X Y) := by
  rw [theta_def, qExp_smul_kronecker]
  refine WtShift.sum _ fun r _ => WtShift.smul ?_ _
  exact (((wtShift_E X).pow r).kronecker ((wtShift_F Y).pow r)).congr (by ring)

/-- The R-matrix preserves the total weight. -/
theorem wtShift_rMatrix (X Y : WeightModuleB (s ^ 2)) :
    WtShift (tensorObj X Y).wt (tensorObj X Y).wt 0 (rMatrix X Y) :=
  ((WtShift.diagonal _).mul (wtShift_theta X Y)).congr (by ring)

/-- On restricted weight modules the R-matrix followed by the flip is a morphism
`X ⊗ Y → Y ⊗ X`. -/
theorem braidingMatrix_mem (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X)
    (hY : IsRestricted Y) :
    braidingMatrix X Y ∈ homSubmodule (tensorObj X Y) (tensorObj Y X) := by
  refine ⟨?_, ?_, ?_⟩
  · change braidingMatrix X Y * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (Y.E ⊗ₖ X.K + (1 : Matrix Y.ι Y.ι k) ⊗ₖ X.E) * braidingMatrix X Y
    have e : (Y.E ⊗ₖ X.K + (1 : Matrix Y.ι Y.ι k) ⊗ₖ X.E).submatrix id Prod.swap =
        (X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.E).submatrix Prod.swap id := by
      ext ⟨y, x⟩ ⟨x', y'⟩
      simp [mul_comm, add_comm]
    rw [braidingMatrix, mul_submatrix_swap, e]
    change (rMatrix X Y * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E)).submatrix Prod.swap id =
      ((X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.K ⊗ₖ Y.E) * rMatrix X Y).submatrix Prod.swap id
    rw [rMatrix_mul_E X Y hX]
  · change braidingMatrix X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (Y.F ⊗ₖ (1 : Matrix X.ι X.ι k) + Y.Kinv ⊗ₖ X.F) * braidingMatrix X Y
    have e : (Y.F ⊗ₖ (1 : Matrix X.ι X.ι k) + Y.Kinv ⊗ₖ X.F).submatrix id Prod.swap =
        (X.F ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.F).submatrix Prod.swap id := by
      ext ⟨y, x⟩ ⟨x', y'⟩
      simp [mul_comm, add_comm]
    rw [braidingMatrix, mul_submatrix_swap, e]
    change (rMatrix X Y * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F)).submatrix
        Prod.swap id =
      ((X.F ⊗ₖ Y.Kinv + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.F) * rMatrix X Y).submatrix Prod.swap id
    rw [rMatrix_mul_F X Y hY]
  · rintro ⟨y, x⟩ ⟨x', y'⟩ h
    have := wtShift_rMatrix X Y (x, y) (x', y') h
    change Y.wt y + X.wt x = X.wt x' + Y.wt y'
    change X.wt x + Y.wt y = X.wt x' + Y.wt y' + 0 at this
    linarith

end WeightModuleB

end QuantumSl2

namespace QuantumSl2

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

section Entries

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
  [DecidableEq p] (v : kˣ) (N : ℕ) (c : k) (A : Matrix m m k) (B : Matrix n n k)

/-- Entries of the `q`-exponential of `c • (A ⊗ (B ⊗ 1))`. -/
theorem qExp_kronecker_kronecker_one_apply (a a' : m) (b b' : n) (i i' : p) :
    qExp v N (c • (A ⊗ₖ (B ⊗ₖ (1 : Matrix p p k)))) (a, (b, i)) (a', (b', i')) =
      if i = i' then qExp v N (c • (A ⊗ₖ B)) (a, b) (a', b') else 0 := by
  rw [qExp_smul_kronecker, qExp_smul_kronecker]
  simp only [kronecker_pow, one_pow, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Entries of the `q`-exponential of `c • (A ⊗ (1 ⊗ B))`. -/
theorem qExp_kronecker_one_kronecker_apply (a a' : m) (b b' : n) (i i' : p) :
    qExp v N (c • (A ⊗ₖ ((1 : Matrix p p k) ⊗ₖ B))) (a, (i, b)) (a', (i', b')) =
      if i = i' then qExp v N (c • (A ⊗ₖ B)) (a, b) (a', b') else 0 := by
  rw [qExp_smul_kronecker, qExp_smul_kronecker]
  simp only [kronecker_pow, one_pow, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Entries of the `q`-exponential of `c • ((A ⊗ 1) ⊗ B)`. -/
theorem qExp_kronecker_one_kronecker_apply' (a a' : m) (b b' : n) (i i' : p) :
    qExp v N (c • ((A ⊗ₖ (1 : Matrix p p k)) ⊗ₖ B)) ((a, i), b) ((a', i'), b') =
      if i = i' then qExp v N (c • (A ⊗ₖ B)) (a, b) (a', b') else 0 := by
  rw [qExp_smul_kronecker, qExp_smul_kronecker]
  simp only [kronecker_pow, one_pow, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Entries of the `q`-exponential of `c • ((1 ⊗ A) ⊗ B)`. -/
theorem qExp_one_kronecker_kronecker_apply (a a' : m) (b b' : n) (i i' : p) :
    qExp v N (c • (((1 : Matrix p p k) ⊗ₖ A) ⊗ₖ B)) ((i, a), b) ((i', a'), b') =
      if i = i' then qExp v N (c • (A ⊗ₖ B)) (a, b) (a', b') else 0 := by
  rw [qExp_smul_kronecker, qExp_smul_kronecker]
  simp only [kronecker_pow, one_pow, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Entries

namespace WeightModuleB

variable {s : kˣ}

/-- The entries of the R-matrix: the Cartan scalar times the entry of the quasi-R-matrix. -/
theorem rMatrix_apply (X Y : WeightModuleB (s ^ 2)) (p p' : X.ι × Y.ι) :
    rMatrix X Y p p' = ((s ^ (X.wt p.1 * Y.wt p.2) : kˣ) : k) * theta X Y p p' := by
  rw [rMatrix, cartan, Matrix.diagonal_mul]

/-- **First hexagon identity** `(id ⊗ Δ) R = R₁₃ R₁₂` for the R-matrix, in matrix entries. -/
theorem rMatrix_tensor_right_apply (X Y Z : WeightModuleB (s ^ 2)) (hX : IsRestricted X)
    (x x' : X.ι) (y y' : Y.ι) (z z' : Z.ι) :
    rMatrix X (tensorObj Y Z) (x, (y, z)) (x', (y', z')) =
      ∑ x₁, rMatrix X Z (x, z) (x₁, z') * rMatrix X Y (x₁, y) (x', y') := by
  set N := Fintype.card X.ι with hN
  set x₀ : Matrix (X.ι × (Y.ι × Z.ι)) (X.ι × (Y.ι × Z.ι)) k :=
    lam (s ^ 2) • (X.E ⊗ₖ (Y.F ⊗ₖ (1 : Matrix Z.ι Z.ι k))) with hx₀
  set y₀ : Matrix (X.ι × (Y.ι × Z.ι)) (X.ι × (Y.ι × Z.ι)) k :=
    lam (s ^ 2) • (X.E ⊗ₖ (Y.Kinv ⊗ₖ Z.F)) with hy₀
  set y₁ : Matrix (X.ι × (Y.ι × Z.ι)) (X.ι × (Y.ι × Z.ι)) k :=
    lam (s ^ 2) • (X.E ⊗ₖ ((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.F)) with hy₁
  set D₁₂ : Matrix (X.ι × (Y.ι × Z.ι)) (X.ι × (Y.ι × Z.ι)) k :=
    Matrix.diagonal fun p => ((s ^ (X.wt p.1 * Y.wt p.2.1) : kˣ) : k) with hD₁₂
  set D₁₃ : Matrix (X.ι × (Y.ι × Z.ι)) (X.ι × (Y.ι × Z.ι)) k :=
    Matrix.diagonal fun p => ((s ^ (X.wt p.1 * Z.wt p.2.2) : kˣ) : k) with hD₁₃
  have h1 : theta X (tensorObj Y Z) = qExp (s ^ 2) N (x₀ + y₀) := by
    rw [theta_def, hx₀, hy₀, ← smul_add, ← Matrix.kronecker_add]
  have h2 : y₀ * x₀ = (((s ^ 2 : kˣ) : k) ^ 2) • (x₀ * y₀) := by
    simp only [hx₀, hy₀, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, Kinv_mul_F_sq,
      Matrix.kronecker_smul, Matrix.smul_kronecker, sq_val_sq, Matrix.mul_one, Matrix.one_mul]
    simp only [smul_smul]
    congr 1
    ring
  have h3 : ∀ a b, N ≤ a + b ∨ QuantumGroup.qFactorial (s ^ 2) (a + b) = 0 →
      x₀ ^ a * y₀ ^ b = 0 := by
    intro a b hab
    have hE : X.E ^ (a + b) = 0 := by
      rcases hab with hab | hab
      · exact E_pow_eq_zero X hab
      · exact (hX _ hab).1
    simp only [hx₀, hy₀, smul_pow, kronecker_pow, smul_mul_smul_comm,
      ← Matrix.mul_kronecker_mul, ← pow_add, hE, Matrix.zero_kronecker, smul_zero]
  have h4 := qExp_add h2 N h3
  have h5 : cartan X (tensorObj Y Z) = D₁₃ * D₁₂ := by
    rw [cartan, hD₁₃, hD₁₂, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    rw [← Units.val_mul, ← zpow_add, ← mul_add, add_comm]
  have h6 : D₁₂ * y₀ = y₁ * D₁₂ := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    rw [hD₁₂, Matrix.diagonal_mul, Matrix.mul_diagonal, hy₀, hy₁, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, smul_eq_mul, smul_eq_mul]
    by_cases hb : b = b'
    · subst hb
      by_cases hE : X.E a a' = 0
      · simp [hE]
      · rw [Kinv_apply_sq, if_pos rfl, Matrix.one_apply_eq, X.E_wt a a' hE]
        have : ((s ^ ((X.wt a' + 2) * Y.wt b) : kˣ) : k) * ((s ^ (-(2 * Y.wt b)) : kˣ) : k) =
            ((s ^ (X.wt a' * Y.wt b) : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination (lam (s ^ 2) * X.E a a' * Z.F c c') * this
    · simp [Kinv_apply_sq, hb, Matrix.one_apply_ne hb]
  have h7 := mul_qExp_of_intertwine (s ^ 2) D₁₂ y₀ y₁ h6 N
  have h8 : rMatrix X (tensorObj Y Z) =
      (D₁₃ * qExp (s ^ 2) N y₁) * (D₁₂ * qExp (s ^ 2) N x₀) := by
    rw [rMatrix, h5, h1, h4, Matrix.mul_assoc D₁₃, ← Matrix.mul_assoc D₁₂, h7]
    simp only [Matrix.mul_assoc]
  have e13 : ∀ (a : X.ι) (b : Y.ι) (c : Z.ι) (a' : X.ι) (b' : Y.ι) (c' : Z.ι),
      (D₁₃ * qExp (s ^ 2) N y₁) (a, (b, c)) (a', (b', c')) =
        if b = b' then rMatrix X Z (a, c) (a', c') else 0 := by
    intro a b c a' b' c'
    rw [hD₁₃, Matrix.diagonal_mul, hy₁, qExp_kronecker_one_kronecker_apply, rMatrix_apply,
      theta_def, mul_ite, mul_zero]
  have e12 : ∀ (a : X.ι) (b : Y.ι) (c : Z.ι) (a' : X.ι) (b' : Y.ι) (c' : Z.ι),
      (D₁₂ * qExp (s ^ 2) N x₀) (a, (b, c)) (a', (b', c')) =
        if c = c' then rMatrix X Y (a, b) (a', b') else 0 := by
    intro a b c a' b' c'
    rw [hD₁₂, Matrix.diagonal_mul, hx₀, qExp_kronecker_kronecker_one_apply, rMatrix_apply,
      theta_def, mul_ite, mul_zero]
  rw [h8, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [e13, e12]
  simp

/-- **Second hexagon identity** `(Δ ⊗ id) R = R₁₃ R₂₃` for the R-matrix, in matrix entries. -/
theorem rMatrix_tensor_left_apply (X Y Z : WeightModuleB (s ^ 2)) (hZ : IsRestricted Z)
    (x x' : X.ι) (y y' : Y.ι) (z z' : Z.ι) :
    rMatrix (tensorObj X Y) Z ((x, y), z) ((x', y'), z') =
      ∑ z₁, rMatrix X Z (x, z) (x', z₁) * rMatrix Y Z (y, z₁) (y', z') := by
  set N := Fintype.card (X.ι × Y.ι) with hN
  set M := N + Fintype.card Z.ι + Fintype.card X.ι + Fintype.card Y.ι with hM
  set u : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k :=
    lam (s ^ 2) • (((1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) ⊗ₖ Z.F) with hu
  set w : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k :=
    lam (s ^ 2) • ((X.E ⊗ₖ Y.K) ⊗ₖ Z.F) with hw
  set w₀ : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k :=
    lam (s ^ 2) • ((X.E ⊗ₖ (1 : Matrix Y.ι Y.ι k)) ⊗ₖ Z.F) with hw₀
  set D₁₃ : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k :=
    Matrix.diagonal fun p => ((s ^ (X.wt p.1.1 * Z.wt p.2) : kˣ) : k) with hD₁₃
  set D₂₃ : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k :=
    Matrix.diagonal fun p => ((s ^ (Y.wt p.1.2 * Z.wt p.2) : kˣ) : k) with hD₂₃
  have h0 : (u + w) ^ N = 0 := by
    have : u + w = lam (s ^ 2) • ((tensorObj X Y).E ⊗ₖ Z.F) := by
      rw [hu, hw, ← smul_add, ← Matrix.add_kronecker, add_comm]
    rw [this, smul_pow, kronecker_pow, E_pow_eq_zero (tensorObj X Y) le_rfl,
      Matrix.zero_kronecker, smul_zero]
  have h1 : theta (tensorObj X Y) Z = qExp (s ^ 2) M (u + w) := by
    rw [qExp_eq_of_pow_eq_zero (show N ≤ M by omega) h0, theta_def, hu, hw, ← smul_add,
      ← Matrix.add_kronecker, add_comm]
  have h2 : w * u = (((s ^ 2 : kˣ) : k) ^ 2) • (u * w) := by
    simp only [hu, hw, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_kronecker_mul, K_mul_E_sq,
      Matrix.kronecker_smul, Matrix.smul_kronecker, sq_val_sq, Matrix.mul_one, Matrix.one_mul]
    simp only [smul_smul]
    congr 1
    ring
  have h3 : ∀ a b, M ≤ a + b ∨ QuantumGroup.qFactorial (s ^ 2) (a + b) = 0 →
      u ^ a * w ^ b = 0 := by
    intro a b hab
    have hF : Z.F ^ (a + b) = 0 := by
      rcases hab with hab | hab
      · exact F_pow_eq_zero Z (by omega)
      · exact (hZ _ hab).2
    simp only [hu, hw, smul_pow, kronecker_pow, smul_mul_smul_comm,
      ← Matrix.mul_kronecker_mul, ← pow_add, hF, Matrix.kronecker_zero, smul_zero]
  have h4 := qExp_add h2 M h3
  have hwX : w ^ Fintype.card X.ι = 0 := by
    simp only [hw, smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker,
      smul_zero]
  have huY : u ^ Fintype.card Y.ι = 0 := by
    simp only [hu, smul_pow, kronecker_pow, E_pow_eq_zero Y le_rfl, Matrix.zero_kronecker,
      Matrix.kronecker_zero, smul_zero]
  have hXM : Fintype.card X.ι ≤ M := by omega
  have hYM : Fintype.card Y.ι ≤ M := by omega
  rw [qExp_eq_of_pow_eq_zero hXM hwX, qExp_eq_of_pow_eq_zero hYM huY] at h4
  have h5 : cartan (tensorObj X Y) Z = D₁₃ * D₂₃ := by
    rw [cartan, hD₁₃, hD₂₃, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    rw [← Units.val_mul, ← zpow_add, ← add_mul]
  have h6 : D₂₃ * w = w₀ * D₂₃ := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    rw [hD₂₃, Matrix.diagonal_mul, Matrix.mul_diagonal, hw, hw₀, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, smul_eq_mul, smul_eq_mul]
    by_cases hb : b = b'
    · subst hb
      by_cases hF : Z.F c c' = 0
      · simp [hF]
      · rw [K_apply_sq, if_pos rfl, Matrix.one_apply_eq, Z.F_wt c c' hF]
        have : ((s ^ (Y.wt b * (Z.wt c' - 2)) : kˣ) : k) * ((s ^ (2 * Y.wt b) : kˣ) : k) =
            ((s ^ (Y.wt b * Z.wt c') : kˣ) : k) := by
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          ring
        linear_combination (lam (s ^ 2) * X.E a a' * Z.F c c') * this
    · simp [K_apply_sq, hb, Matrix.one_apply_ne hb]
  have h7 := mul_qExp_of_intertwine (s ^ 2) D₂₃ w w₀ h6 (Fintype.card X.ι)
  have h8 : rMatrix (tensorObj X Y) Z =
      (D₁₃ * qExp (s ^ 2) (Fintype.card X.ι) w₀) * (D₂₃ * qExp (s ^ 2) (Fintype.card Y.ι) u) := by
    rw [rMatrix, h5, h1, h4, Matrix.mul_assoc D₁₃, ← Matrix.mul_assoc D₂₃, h7]
    simp only [Matrix.mul_assoc]
  have e13 : ∀ (a : X.ι) (b : Y.ι) (c : Z.ι) (a' : X.ι) (b' : Y.ι) (c' : Z.ι),
      (D₁₃ * qExp (s ^ 2) (Fintype.card X.ι) w₀) ((a, b), c) ((a', b'), c') =
        if b = b' then rMatrix X Z (a, c) (a', c') else 0 := by
    intro a b c a' b' c'
    rw [hD₁₃, Matrix.diagonal_mul, hw₀, qExp_kronecker_one_kronecker_apply', rMatrix_apply,
      theta_def, mul_ite, mul_zero]
  have e23 : ∀ (a : X.ι) (b : Y.ι) (c : Z.ι) (a' : X.ι) (b' : Y.ι) (c' : Z.ι),
      (D₂₃ * qExp (s ^ 2) (Fintype.card Y.ι) u) ((a, b), c) ((a', b'), c') =
        if a = a' then rMatrix Y Z (b, c) (b', c') else 0 := by
    intro a b c a' b' c'
    rw [hD₂₃, Matrix.diagonal_mul, hu, qExp_one_kronecker_kronecker_apply, rMatrix_apply,
      theta_def, mul_ite, mul_zero]
  rw [h8, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [e13, e23]
  simp

/-- The Cartan part of the R-matrix is invertible. -/
theorem isUnit_cartan (X Y : WeightModuleB (s ^ 2)) : IsUnit (cartan X Y) := by
  refine ⟨⟨cartan X Y, Matrix.diagonal fun p => ((s ^ (-(X.wt p.1 * Y.wt p.2)) : kˣ) : k),
    ?_, ?_⟩, rfl⟩
  · rw [cartan, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  · rw [cartan, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]

/-- The quasi-R-matrix is invertible: it is unipotent. -/
theorem isUnit_theta (X Y : WeightModuleB (s ^ 2)) : IsUnit (theta X Y) := by
  refine isUnit_qExp ?_
  rw [smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker, smul_zero]

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix (X Y : WeightModuleB (s ^ 2)) : IsUnit (rMatrix X Y) :=
  (isUnit_cartan X Y).mul (isUnit_theta X Y)

/-- The inverse braiding matrix is a left inverse of the braiding matrix. -/
theorem braidingInvMatrix_mul_braidingMatrix (X Y : WeightModuleB (s ^ 2)) :
    braidingInvMatrix X Y * braidingMatrix X Y = 1 := by
  have h := Matrix.nonsing_inv_mul (rMatrix X Y)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rMatrix X Y))
  rw [braidingInvMatrix, braidingMatrix, ← h]
  exact Matrix.submatrix_mul_equiv _ _ id (Equiv.prodComm Y.ι X.ι) id

/-- The inverse braiding matrix is a right inverse of the braiding matrix. -/
theorem braidingMatrix_mul_braidingInvMatrix (X Y : WeightModuleB (s ^ 2)) :
    braidingMatrix X Y * braidingInvMatrix X Y = 1 := by
  have h := Matrix.mul_nonsing_inv (rMatrix X Y)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rMatrix X Y))
  have e : braidingMatrix X Y * braidingInvMatrix X Y =
      (rMatrix X Y * (rMatrix X Y)⁻¹).submatrix Prod.swap Prod.swap := rfl
  rw [e, h]
  ext ⟨y, x⟩ ⟨y', x'⟩
  simp [Matrix.one_apply, Prod.ext_iff, and_comm]

/-- On restricted weight modules the inverse braiding matrix is a morphism `Y ⊗ X → X ⊗ Y`. -/
theorem braidingInvMatrix_mem (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X)
    (hY : IsRestricted Y) :
    braidingInvMatrix X Y ∈ homSubmodule (tensorObj Y X) (tensorObj X Y) :=
  mem_homSubmodule_of_inverse (braidingMatrix_mem X Y hX hY)
    (braidingInvMatrix_mul_braidingMatrix X Y) (braidingMatrix_mul_braidingInvMatrix X Y)

/-- Tensor products of morphisms commute with the Cartan part of the R-matrix. -/
theorem hom_kronecker_mul_cartan {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.1 ⊗ₖ g.1) * cartan X Y = cartan X' Y' * (f.1 ⊗ₖ g.1) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [cartan, cartan, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.kroneckerMap_apply]
  by_cases h : f.1 a a' * g.1 b b' = 0
  · rw [h, zero_mul, mul_zero]
  · rw [hom_wt f (left_ne_zero_of_mul h), hom_wt g (right_ne_zero_of_mul h), mul_comm]

/-- Tensor products of morphisms commute with the quasi-R-matrix. -/
theorem hom_kronecker_mul_theta {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.1 ⊗ₖ g.1) * theta X Y = theta X' Y' * (f.1 ⊗ₖ g.1) := by
  have hz : (lam (s ^ 2) • (X.E ⊗ₖ Y.F)) ^ Fintype.card X.ι = 0 := by
    rw [smul_pow, kronecker_pow, E_pow_eq_zero X le_rfl, Matrix.zero_kronecker, smul_zero]
  have hz' : (lam (s ^ 2) • (X'.E ⊗ₖ Y'.F)) ^ Fintype.card X'.ι = 0 := by
    rw [smul_pow, kronecker_pow, E_pow_eq_zero X' le_rfl, Matrix.zero_kronecker, smul_zero]
  rw [theta_def, theta_def,
    ← qExp_eq_of_pow_eq_zero (Nat.le_add_right _ (Fintype.card X'.ι)) hz,
    ← qExp_eq_of_pow_eq_zero (Nat.le_add_left _ (Fintype.card X.ι)) hz']
  refine mul_qExp_of_intertwine _ _ _ _ ?_ _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hom_mul_E, hom_mul_F]

/-- Tensor products of morphisms commute with the R-matrix. -/
theorem hom_kronecker_mul_rMatrix {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f.1 ⊗ₖ g.1) * rMatrix X Y = rMatrix X' Y' * (f.1 ⊗ₖ g.1) := by
  rw [rMatrix, rMatrix, ← Matrix.mul_assoc, hom_kronecker_mul_cartan, Matrix.mul_assoc,
    hom_kronecker_mul_theta, Matrix.mul_assoc]

/-- Naturality of the braiding matrices. -/
theorem braidingMatrix_natural {X X' Y Y' : WeightModuleB (s ^ 2)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (g.1 ⊗ₖ f.1) * braidingMatrix X Y = braidingMatrix X' Y' * (f.1 ⊗ₖ g.1) := by
  have e : (g.1 ⊗ₖ f.1).submatrix id Prod.swap = (f.1 ⊗ₖ g.1).submatrix Prod.swap id := by
    ext ⟨y, x⟩ ⟨x', y'⟩
    simp [mul_comm]
  rw [braidingMatrix, mul_submatrix_swap, e]
  change ((f.1 ⊗ₖ g.1) * rMatrix X Y).submatrix Prod.swap id = _
  rw [hom_kronecker_mul_rMatrix]
  rfl

end WeightModuleB

end QuantumSl2

namespace QuantumSl2

open CategoryTheory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {s : kˣ}

namespace WeightModuleB

/-- The entries of the braiding matrix are those of the R-matrix. -/
theorem braidingMatrix_apply (X Y : WeightModuleB (s ^ 2)) (x x' : X.ι) (y y' : Y.ι) :
    braidingMatrix X Y (y, x) (x', y') = rMatrix X Y (x, y) (x', y') :=
  rfl

/-- The matrix of the inverse of the associativity constraint. -/
theorem associator_inv_val (X Y Z : WeightModuleB (s ^ 2)) :
    (associator X Y Z).inv.1 =
      (1 : Matrix ((X.ι × Y.ι) × Z.ι) ((X.ι × Y.ι) × Z.ι) k).submatrix id
        (Equiv.prodAssoc X.ι Y.ι Z.ι).symm :=
  rfl

/-- The first hexagon identity for the braiding matrices. -/
theorem braidingMatrix_hexagon_forward (X Y Z : WeightModuleB (s ^ 2)) (hX : IsRestricted X) :
    (associator Y Z X).hom.1 * braidingMatrix X (tensorObj Y Z) * (associator X Y Z).hom.1 =
      ((1 : Matrix Y.ι Y.ι k) ⊗ₖ braidingMatrix X Z * (associator Y X Z).hom.1) *
        braidingMatrix X Y ⊗ₖ (1 : Matrix Z.ι Z.ι k) := by
  rw [associator_hom_val, associator_hom_val, associator_hom_val, submatrix_one_mul,
    mul_submatrix_one, mul_submatrix_one]
  ext ⟨y, z, x⟩ ⟨⟨x', y'⟩, z'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Matrix.kroneckerMap_apply, braidingMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact rMatrix_tensor_right_apply X Y Z hX x x' y y' z z'

/-- The second hexagon identity for the braiding matrices. -/
theorem braidingMatrix_hexagon_reverse (X Y Z : WeightModuleB (s ^ 2)) (hZ : IsRestricted Z) :
    ((associator Z X Y).inv.1 * braidingMatrix (tensorObj X Y) Z) * (associator X Y Z).inv.1 =
      (braidingMatrix X Z ⊗ₖ (1 : Matrix Y.ι Y.ι k) * (associator X Z Y).inv.1) *
        (1 : Matrix X.ι X.ι k) ⊗ₖ braidingMatrix Y Z := by
  rw [associator_inv_val, associator_inv_val, associator_inv_val, submatrix_one_mul,
    mul_submatrix_one, mul_submatrix_one]
  ext ⟨⟨z, x⟩, y⟩ ⟨x', y', z'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.symm_symm,
    Matrix.kroneckerMap_apply, braidingMatrix_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact rMatrix_tensor_left_apply X Y Z hZ x x' y y' z z'

end WeightModuleB

end QuantumSl2

namespace QuantumSl2

open CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The isomorphism `X^{⊗a} ⊗ X^{⊗b} ≅ X^{⊗(b + a)}` between tensor powers. -/
def tensorPowAdd {C : Type*} [Category C] [MonoidalCategory C] (X : C) :
    ∀ a b : ℕ, BraidRep.tensorPow X a ⊗ BraidRep.tensorPow X b ≅ BraidRep.tensorPow X (b + a)
  | 0, _ => λ_ _
  | a + 1, b => α_ X (BraidRep.tensorPow X a) (BraidRep.tensorPow X b) ≪≫
      whiskerLeftIso X (tensorPowAdd X a b)

/-- The unit weight module is a summand of tensor powers of the fundamental module. -/
theorem isFundamentalSummand_unit : IsFundamentalSummand q (𝟙_ (WeightModuleB q)) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => 𝟙 _, fun _ => 𝟙 _, by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact Category.id_comp _⟩

/-- The fundamental module is a summand of its tensor powers. -/
theorem isFundamentalSummand_stdModule : IsFundamentalSummand q (stdModule q) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => (ρ_ _).inv, fun _ => (ρ_ _).hom, by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact (ρ_ _).inv_hom_id⟩

/-- The summands of tensor powers of the fundamental module are closed under tensor products. -/
theorem IsFundamentalSummand.tensor {X Y : WeightModuleB q} (hX : IsFundamentalSummand q X)
    (hY : IsFundamentalSummand q Y) :
    IsFundamentalSummand q (X ⊗ Y) := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  obtain ⟨J', _, a', i', p', h'⟩ := hY
  refine ⟨J × J', inferInstance, fun j => a' j.2 + a j.1,
    fun j => (i j.1 ⊗ₘ i' j.2) ≫ (tensorPowAdd (stdModule q) (a j.1) (a' j.2)).hom,
    fun j => (tensorPowAdd (stdModule q) (a j.1) (a' j.2)).inv ≫ (p j.1 ⊗ₘ p' j.2), ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  rw [Fintype.sum_prod_type]
  simp only [← tensor_sum, ← sum_tensor, h, h']
  exact id_tensorHom_id X Y

/-- The summands of tensor powers of the fundamental module contain the unit and are closed under
tensor products. -/
instance isMonoidal_isFundamentalSummand : (IsFundamentalSummand q).IsMonoidal where
  prop_unit := isFundamentalSummand_unit
  prop_tensor _ _ h₁ h₂ := h₁.tensor h₂

namespace WeightModuleB

/-- The quantum factorial of `0` does not vanish. -/
theorem qFactorial_zero_ne (v : kˣ) : QuantumGroup.qFactorial v 0 ≠ 0 := by
  rw [QuantumGroup.qFactorial_zero]
  exact one_ne_zero

/-- The quantum factorial of `1` does not vanish. -/
theorem qFactorial_one_ne (v : kˣ) : QuantumGroup.qFactorial v 1 ≠ 0 := by
  rw [QuantumGroup.qFactorial_one]
  exact one_ne_zero

/-- The value of `q ^ 2`, as an integer power of a unit, is the square of the value of `q`. -/
theorem val_zpow_two (q : kˣ) : ((q ^ (2 : ℤ) : kˣ) : k) = (q : k) ^ 2 := by
  rw [zpow_ofNat, Units.val_pow_eq_pow_val]

/-- The unit weight module is restricted. -/
theorem isRestricted_unit : IsRestricted (𝟙_ (WeightModuleB q)) := by
  intro n hn
  have hn0 : n ≠ 0 := fun h => qFactorial_zero_ne q (h ▸ hn)
  exact ⟨zero_pow hn0, zero_pow hn0⟩

/-- On the fundamental module `E ^ 2 = 0`. -/
theorem stdModule_E_mul_E (q : kˣ) : (stdModule q).E * (stdModule q).E = 0 := by
  have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 0, 0] = 0 := by
    rw [Matrix.mul_fin_two]
    simp [← Matrix.ext_iff, Fin.forall_fin_two]
  exact h

/-- On the fundamental module `F ^ 2 = 0`. -/
theorem stdModule_F_mul_F (q : kˣ) : (stdModule q).F * (stdModule q).F = 0 := by
  have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 0; 1, 0] = 0 := by
    rw [Matrix.mul_fin_two]
    simp [← Matrix.ext_iff, Fin.forall_fin_two]
  exact h

/-- The fundamental module is restricted. -/
theorem isRestricted_stdModule : IsRestricted (stdModule q) := by
  intro n hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact qFactorial_zero_ne _ hn
    · exact qFactorial_one_ne _ hn
  have hE : (stdModule q).E ^ 2 = 0 := by
    rw [pow_two]
    exact stdModule_E_mul_E q
  have hF : (stdModule q).F ^ 2 = 0 := by
    rw [pow_two]
    exact stdModule_F_mul_F q
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
  exact ⟨by rw [pow_add, hE, zero_mul], by rw [pow_add, hF, zero_mul]⟩

/-- The tensor product of two restricted weight modules is restricted. -/
theorem IsRestricted.tensor {X Y : WeightModuleB q} (hX : IsRestricted X) (hY : IsRestricted Y) :
    IsRestricted (X ⊗ Y) := by
  intro n hn
  have hbin : ∀ j ∈ Finset.range (n + 1), QuantumGroup.qFactorial q j ≠ 0 →
      QuantumGroup.qFactorial q (n - j) ≠ 0 → QuantumGroup.qBinomial q n j = 0 := by
    intro j hj h1 h2
    rw [Finset.mem_range] at hj
    have hf := QuantumGroup.qBinomial_mul_qFactorial q (show j ≤ n by omega)
    rw [hn] at hf
    exact (mul_eq_zero.mp hf).resolve_right (mul_ne_zero h1 h2)
  constructor
  · change (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) ^ n = 0
    have hq : X.E ⊗ₖ Y.K * (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E =
        ((q : k) ^ 2) • ((1 : Matrix X.ι X.ι k) ⊗ₖ Y.E * X.E ⊗ₖ Y.K) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, K_mul_E, Matrix.kronecker_smul,
        val_zpow_two, Matrix.mul_one, Matrix.one_mul]
    rw [add_comm, QuantumGroup.add_pow_of_qcomm q hq n]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [kronecker_pow, kronecker_pow, ← Matrix.mul_kronecker_mul, one_pow, Matrix.one_mul]
    by_cases h1 : QuantumGroup.qFactorial q j = 0
    · rw [(hY j h1).1, Matrix.zero_mul, Matrix.kronecker_zero, smul_zero]
    · by_cases h2 : QuantumGroup.qFactorial q (n - j) = 0
      · rw [(hX _ h2).1, Matrix.zero_kronecker, smul_zero]
      · rw [hbin j hj h1 h2, mul_zero, zero_smul]
  · change (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) ^ n = 0
    have hq : X.Kinv ⊗ₖ Y.F * X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) =
        ((q : k) ^ 2) • (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) * X.Kinv ⊗ₖ Y.F) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Kinv_mul_F, Matrix.smul_kronecker,
        val_zpow_two, Matrix.mul_one, Matrix.one_mul]
    rw [QuantumGroup.add_pow_of_qcomm q hq n]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [kronecker_pow, kronecker_pow, ← Matrix.mul_kronecker_mul, one_pow, Matrix.one_mul]
    by_cases h1 : QuantumGroup.qFactorial q j = 0
    · rw [(hX j h1).2, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero]
    · by_cases h2 : QuantumGroup.qFactorial q (n - j) = 0
      · rw [(hY _ h2).2, Matrix.kronecker_zero, smul_zero]
      · rw [hbin j hj h1 h2, mul_zero, zero_smul]

/-- Tensor powers of the fundamental module are restricted. -/
theorem isRestricted_tensorPow (n : ℕ) : IsRestricted (BraidRep.tensorPow (stdModule q) n) := by
  induction n with
  | zero => exact isRestricted_unit
  | succ n ih => exact isRestricted_stdModule.tensor ih

/-- Morphisms of weight modules commute with the powers of `E`. -/
theorem hom_mul_E_pow {X Y : WeightModuleB q} (f : X ⟶ Y) (n : ℕ) :
    f.1 * X.E ^ n = Y.E ^ n * f.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hom_mul_E,
      ← Matrix.mul_assoc, ← pow_succ]

/-- Morphisms of weight modules commute with the powers of `F`. -/
theorem hom_mul_F_pow {X Y : WeightModuleB q} (f : X ⟶ Y) (n : ℕ) :
    f.1 * X.F ^ n = Y.F ^ n * f.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hom_mul_F,
      ← Matrix.mul_assoc, ← pow_succ]

end WeightModuleB

open WeightModuleB in
/-- Summands of tensor powers of the fundamental module are restricted: `E ^ n = F ^ n = 0` on
them whenever `[n]_q! = 0`. -/
theorem IsFundamentalSummand.isRestricted {X : WeightModuleB q} (hX : IsFundamentalSummand q X) :
    IsRestricted X := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  have h1 : ∑ j, (p j).1 * (i j).1 = (1 : Matrix X.ι X.ι k) := by
    have := congrArg Subtype.val h
    rw [id_val] at this
    rw [← this]
    change _ = ((∑ j, i j ≫ p j : X ⟶ X) : homSubmodule X X).1
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  intro n hn
  have hr := fun j => isRestricted_tensorPow (q := q) (a j) n hn
  constructor
  · calc X.E ^ n = X.E ^ n * ∑ j, (p j).1 * (i j).1 := by rw [h1, Matrix.mul_one]
      _ = ∑ j, (X.E ^ n * (p j).1) * (i j).1 := by
          rw [Matrix.mul_sum]
          simp only [Matrix.mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun j _ => by
          rw [← hom_mul_E_pow, (hr j).1, Matrix.mul_zero, Matrix.zero_mul]
  · calc X.F ^ n = X.F ^ n * ∑ j, (p j).1 * (i j).1 := by rw [h1, Matrix.mul_one]
      _ = ∑ j, (X.F ^ n * (p j).1) * (i j).1 := by
          rw [Matrix.mul_sum]
          simp only [Matrix.mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun j _ => by
          rw [← hom_mul_F_pow, (hr j).2, Matrix.mul_zero, Matrix.zero_mul]

end QuantumSl2

namespace QuantumSl2

open CategoryTheory MonoidalCategory

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

section PartialTrace

variable {l m n p : Type*}

/-- The partial trace over the second tensor factor of a matrix on a product of index sets. -/
def partialTrace [Fintype p] (M : Matrix (m × p) (n × p) k) : Matrix m n k :=
  fun i j => ∑ z, M (i, z) (j, z)

/-- The partial trace is additive. -/
theorem partialTrace_add [Fintype p] (M N : Matrix (m × p) (n × p) k) :
    partialTrace (M + N) = partialTrace M + partialTrace N := by
  ext i j
  simp [partialTrace, Finset.sum_add_distrib]

/-- The partial trace is homogeneous. -/
theorem partialTrace_smul [Fintype p] (c : k) (M : Matrix (m × p) (n × p) k) :
    partialTrace (c • M) = c • partialTrace M := by
  ext i j
  simp [partialTrace, Finset.mul_sum]

/-- A Kronecker factor on the left comes out of the partial trace through its first component. -/
theorem partialTrace_kronecker_mul [Fintype l] [Fintype p] [DecidableEq l] (A : Matrix m l k)
    (B : Matrix p p k) (M : Matrix (l × p) (n × p) k) :
    partialTrace ((A ⊗ₖ B) * M) = A * partialTrace (((1 : Matrix l l k) ⊗ₖ B) * M) := by
  ext i j
  simp only [partialTrace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- A Kronecker factor on the right comes out of the partial trace through its first
component. -/
theorem partialTrace_mul_kronecker [Fintype l] [Fintype p] [DecidableEq l]
    (M : Matrix (m × p) (l × p) k) (A : Matrix l n k) (B : Matrix p p k) :
    partialTrace (M * (A ⊗ₖ B)) = partialTrace (M * ((1 : Matrix l l k) ⊗ₖ B)) * A := by
  ext i j
  simp only [partialTrace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- The partial trace is cyclic for matrices acting on the traced factor. -/
theorem partialTrace_one_kronecker_mul [Fintype m] [Fintype n] [Fintype p] [DecidableEq m]
    [DecidableEq n] (B : Matrix p p k) (M : Matrix (m × p) (n × p) k) :
    partialTrace (((1 : Matrix m m k) ⊗ₖ B) * M) =
      partialTrace (M * ((1 : Matrix n n k) ⊗ₖ B)) := by
  ext i j
  simp only [partialTrace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- The trace of the partial trace is the trace. -/
theorem trace_partialTrace [Fintype m] [Fintype p] (M : Matrix (m × p) (m × p) k) :
    Matrix.trace (partialTrace M) = Matrix.trace M := by
  simp [Matrix.trace, partialTrace, Fintype.sum_prod_type]

/-- The partial trace of a matrix shifting the total weights by `d` shifts the weights by `d`. -/
theorem WtShift.partialTrace [Fintype p] {wm : m → ℤ} {wn : n → ℤ} {wp : p → ℤ} {d : ℤ}
    {M : Matrix (m × p) (n × p) k}
    (hM : WtShift (fun i : m × p => wm i.1 + wp i.2) (fun j : n × p => wn j.1 + wp j.2) d M) :
    WtShift wm wn d (partialTrace M) := by
  intro i j h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := hM (i, z) (j, z) hz
  change wm i + wp z = wn j + wp z + d at this
  linarith

end PartialTrace

namespace WeightModuleB

variable {q : kˣ}

/-- The matrix of a morphism preserves weights. -/
theorem wtShift_hom {X Y : WeightModuleB q} (f : X ⟶ Y) : WtShift Y.wt X.wt 0 f.1 :=
  fun i j h => by rw [hom_wt f h, add_zero]

/-- The matrix of `K` preserves weights. -/
theorem wtShift_K (X : WeightModuleB q) : WtShift X.wt X.wt 0 X.K :=
  WtShift.diagonal _

/-- The partial trace, weighted by `K`, over the second tensor factor of a matrix intertwining
the actions on `X ⊗ Z` and `Y ⊗ Z` is a morphism `X ⟶ Y`. -/
theorem partialTrace_mem_of_intertwine {X Y Z : WeightModuleB q}
    (H : Matrix (Y.ι × Z.ι) (X.ι × Z.ι) k)
    (hE : H * (X.E ⊗ₖ Z.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Z.E) =
      (Y.E ⊗ₖ Z.K + (1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.E) * H)
    (hF : H * (X.F ⊗ₖ (1 : Matrix Z.ι Z.ι k) + X.Kinv ⊗ₖ Z.F) =
      (Y.F ⊗ₖ (1 : Matrix Z.ι Z.ι k) + Y.Kinv ⊗ₖ Z.F) * H)
    (hw : WtShift (fun i : Y.ι × Z.ι => Y.wt i.1 + Z.wt i.2)
      (fun j : X.ι × Z.ι => X.wt j.1 + Z.wt j.2) 0 H) :
    partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * H) ∈ homSubmodule X Y := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg partialTrace hE
    rw [Matrix.mul_add, Matrix.add_mul, partialTrace_add, partialTrace_add,
      partialTrace_mul_kronecker, partialTrace_kronecker_mul,
      ← partialTrace_one_kronecker_mul, ← partialTrace_one_kronecker_mul] at h1
    exact add_right_cancel h1
  · have hA : partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) *
        (H * (X.F ⊗ₖ (1 : Matrix Z.ι Z.ι k)))) =
        partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * H) * X.F := by
      rw [← Matrix.mul_assoc, partialTrace_mul_kronecker, Matrix.one_kronecker_one,
        Matrix.mul_one]
    have hB : partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * (H * (X.Kinv ⊗ₖ Z.F))) =
        ((q ^ (2 : ℤ) : kˣ) : k) •
          (partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ (Z.K * Z.F)) * H) * X.Kinv) := by
      rw [← Matrix.mul_assoc, partialTrace_mul_kronecker, ← partialTrace_one_kronecker_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, F_mul_K,
        Matrix.kronecker_smul, Matrix.smul_mul, partialTrace_smul, Matrix.smul_mul]
    have hC : partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) *
        ((Y.F ⊗ₖ (1 : Matrix Z.ι Z.ι k)) * H)) =
        Y.F * partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * H) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        partialTrace_kronecker_mul]
    have hD : partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * ((Y.Kinv ⊗ₖ Z.F) * H)) =
        Y.Kinv * partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ (Z.K * Z.F)) * H) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        partialTrace_kronecker_mul]
    have hT : WtShift Y.wt X.wt (-2)
        (partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ (Z.K * Z.F)) * H)) := by
      refine WtShift.partialTrace (wp := Z.wt) ?_
      have := ((WtShift.one (k := k) (wm := Y.wt)).kronecker
        ((wtShift_K Z).mul (wtShift_F Z))).mul hw
      exact this.congr (by norm_num)
    have hK := Kinv_mul_of_wt _ (-2) hT
    have h1 := congrArg (fun M => partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * M)) hF
    simp only [Matrix.mul_add, Matrix.add_mul, partialTrace_add] at h1
    rw [hA, hB, hC, hD, hK] at h1
    simp only [neg_neg] at h1
    exact add_right_cancel h1
  · have hP : WtShift Y.wt X.wt 0
        (partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * H)) := by
      refine WtShift.partialTrace (wp := Z.wt) ?_
      have := ((WtShift.one (k := k) (wm := Y.wt)).kronecker (wtShift_K Z)).mul hw
      exact this.congr (by norm_num)
    intro i j hij
    rw [hP i j hij, add_zero]

/-- The partial quantum trace over the second tensor factor of a morphism `X ⊗ Z ⟶ Y ⊗ Z` is a
morphism `X ⟶ Y`. -/
theorem partialTrace_mem {X Y Z : WeightModuleB q} (h : X ⊗ Z ⟶ Y ⊗ Z) :
    partialTrace (((1 : Matrix Y.ι Y.ι k) ⊗ₖ Z.K) * h.1) ∈ homSubmodule X Y :=
  partialTrace_mem_of_intertwine h.1 (hom_mul_E h) (hom_mul_F h) (wtShift_hom h)

/-- The quantum trace of a composite does not depend on the order of the two factors. -/
theorem qTrace_comp_comm {X Y : WeightModuleB q} (f : X ⟶ Y) (g : Y ⟶ X) :
    qTrace (f ≫ g) = qTrace (g ≫ f) := by
  rw [qTrace, qTrace, comp_val, comp_val, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← hom_mul_K g, Matrix.mul_assoc]

/-- The quantum trace is additive. -/
theorem qTrace_add {X : WeightModuleB q} (f g : X ⟶ X) : qTrace (f + g) = qTrace f + qTrace g := by
  rw [qTrace, qTrace, qTrace, add_val, Matrix.add_mul, Matrix.trace_add]

/-- The quantum trace is homogeneous. -/
theorem qTrace_smul {X : WeightModuleB q} (c : k) (f : X ⟶ X) : qTrace (c • f) = c * qTrace f := by
  rw [qTrace, qTrace, smul_val, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The quantum trace of the zero morphism vanishes. -/
theorem qTrace_zero {X : WeightModuleB q} : qTrace (0 : X ⟶ X) = 0 := by
  rw [qTrace, zero_val, Matrix.zero_mul, Matrix.trace_zero]

/-- The zero morphism is negligible. -/
theorem isNegligible_zero {X Y : WeightModuleB q} : IsNegligible (0 : X ⟶ Y) := fun g => by
  rw [Limits.zero_comp, qTrace_zero]

/-- The sum of two negligible morphisms is negligible. -/
theorem IsNegligible.add {X Y : WeightModuleB q} {f g : X ⟶ Y} (hf : IsNegligible f)
    (hg : IsNegligible g) : IsNegligible (f + g) := fun h => by
  rw [Preadditive.add_comp, qTrace_add, hf h, hg h, add_zero]

/-- A scalar multiple of a negligible morphism is negligible. -/
theorem IsNegligible.smul {X Y : WeightModuleB q} {f : X ⟶ Y} (hf : IsNegligible f) (c : k) :
    IsNegligible (c • f) := fun h => by
  rw [Linear.smul_comp, qTrace_smul, hf h, mul_zero]

/-- A negligible morphism followed by any morphism is negligible. -/
theorem IsNegligible.comp_right {X Y Z : WeightModuleB q} {f : X ⟶ Y} (hf : IsNegligible f)
    (g : Y ⟶ Z) : IsNegligible (f ≫ g) := fun h => by
  rw [Category.assoc, hf (g ≫ h)]

/-- A negligible morphism preceded by any morphism is negligible. -/
theorem IsNegligible.comp_left {X Y Z : WeightModuleB q} (g : Z ⟶ X) {f : X ⟶ Y}
    (hf : IsNegligible f) : IsNegligible (g ≫ f) := fun h => by
  rw [Category.assoc, qTrace_comp_comm, Category.assoc, hf (h ≫ g)]

/-- The tensor product of a negligible morphism with an identity on the right is negligible. -/
theorem IsNegligible.whiskerRight {X Y : WeightModuleB q} {f : X ⟶ Y} (hf : IsNegligible f)
    (Z : WeightModuleB q) : IsNegligible (f ▷ Z) := fun h => by
  have key : qTrace (f ▷ Z ≫ h) = qTrace (f ≫ (⟨_, partialTrace_mem h⟩ : Y ⟶ X)) := by
    have e1 : (f ▷ Z ≫ h).1 * (X ⊗ Z).K = h.1 * ((f.1 * X.K) ⊗ₖ Z.K) := by
      change h.1 * (f.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k)) * (tensorObj X Z).K = _
      rw [tensorObj_K, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [qTrace, qTrace, e1, ← trace_partialTrace, partialTrace_mul_kronecker,
      ← partialTrace_one_kronecker_mul, comp_val, Matrix.mul_assoc]
  rw [key, hf]

/-- The tensor product of a negligible morphism with any morphism on the right is negligible. -/
theorem IsNegligible.tensorHom_left {X Y Z T : WeightModuleB q} {f : X ⟶ Y} (hf : IsNegligible f)
    (g : Z ⟶ T) : IsNegligible (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (hf.whiskerRight Z).comp_right _

/-- On restricted modules, the tensor product of a negligible morphism with an identity on the
left is negligible: it is conjugate by the braiding to the tensor product with the identity on
the right. -/
theorem IsNegligible.whiskerLeft {s : kˣ} {X Y : WeightModuleB (s ^ 2)} {f : X ⟶ Y}
    (hf : IsNegligible f)
    (Z : WeightModuleB (s ^ 2)) (hX : IsRestricted X) (hY : IsRestricted Y) (hZ : IsRestricted Z) :
    IsNegligible (Z ◁ f) := by
  have e : Z ◁ f = (⟨braidingInvMatrix X Z, braidingInvMatrix_mem X Z hX hZ⟩ : Z ⊗ X ⟶ X ⊗ Z) ≫
      f ▷ Z ≫ (⟨braidingMatrix Y Z, braidingMatrix_mem Y Z hY hZ⟩ : Y ⊗ Z ⟶ Z ⊗ Y) := by
    apply hom_ext
    have h := braidingMatrix_natural f (𝟙 Z)
    rw [id_val] at h
    change (1 : Matrix Z.ι Z.ι k) ⊗ₖ f.1 =
      (braidingMatrix Y Z * (f.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k))) * braidingInvMatrix X Z
    rw [← h, Matrix.mul_assoc, braidingMatrix_mul_braidingInvMatrix, Matrix.mul_one]
  rw [e]
  exact ((hf.whiskerRight Z).comp_right _).comp_left _

/-- On restricted modules, the tensor product of any morphism with a negligible morphism on the
right is negligible. -/
theorem IsNegligible.tensorHom_right {s : kˣ} {X Y Z T : WeightModuleB (s ^ 2)} (g : Z ⟶ T)
    {f : X ⟶ Y}
    (hf : IsNegligible f) (hX : IsRestricted X) (hY : IsRestricted Y) (hT : IsRestricted T) :
    IsNegligible (g ⊗ₘ f) := by
  rw [tensorHom_def]
  exact (hf.whiskerLeft T hX hY hT).comp_left _

end WeightModuleB

end QuantumSl2
