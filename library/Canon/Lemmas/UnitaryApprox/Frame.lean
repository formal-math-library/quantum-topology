import Canon.Lemmas.UnitaryApprox.Frobenius
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A frame of the Lie algebra of the special unitary group

The skew-Hermitian traceless matrices of size `n` are spanned over the reals by the matrices
`X_pq = E_pq - E_qp`, `Y_pq = i (E_pq + E_qp)` and `Z_pq = i (E_pp - E_qq)`, where `E_pq` has the
entry one at `(p, q)` and zeros elsewhere.  This file collects these matrices and their negatives
into a family `UnitaryApprox.frame`, indexed by `UnitaryApprox.FrameIndex n`, and proves what the
approximation of special unitary matrices by words in a dense set of generators uses.

## Main definitions

* `UnitaryApprox.FrameIndex n`: an ordered pair of distinct indices, a kind among three, and a
  sign.
* `UnitaryApprox.frame c`: the direction with index `c`.
* `UnitaryApprox.FrameIndex.left`, `UnitaryApprox.FrameIndex.right`: two directions whose
  commutator is twice the given one.
* `UnitaryApprox.rot c t`: the rotation `1 + (cos θ - 1) (E_pp + E_qq) + sin θ • frame c` with
  `cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2t / (1 + t²)`; its entries are rational functions
  of `t` with coefficients among `0`, `±1`, `±i`.

## Main results

* `UnitaryApprox.frame_conjTranspose`, `UnitaryApprox.trace_frame`,
  `UnitaryApprox.sum_normSq_frame`: each direction is skew-Hermitian, traceless, and the sum of
  the squared absolute values of its entries is two.
* `UnitaryApprox.frame_left_mul_right_sub`: the commutator of `frame c.left` and
  `frame c.right` is `2 • frame c`.
* `UnitaryApprox.rot_mem_specialUnitaryGroup`, `UnitaryApprox.sqrt_sum_normSq_rot_sub_le`: the
  rotation is special unitary and differs from `1 + 2t • frame c` by at most `4t²`.
* `UnitaryApprox.exists_inv_card_mul_sqrt_le_re_trace`: for every skew-Hermitian traceless `S`
  some direction `c` has real inner product with `S` at least the Frobenius norm of `S` over `n`.
-/

open Matrix

namespace UnitaryApprox

/-- The index of a direction of the frame: an ordered pair `(p, q)` of distinct indices, a kind
(`0` for `E_pq - E_qp`, `1` for `i (E_pq + E_qp)`, `2` for `i (E_pp - E_qq)`), and a sign, `true`
for the negative of the matrix. -/
abbrev FrameIndex (n : Type*) : Type _ := {pq : n × n // pq.1 ≠ pq.2} × Fin 3 × Bool

/-- The three skew-Hermitian traceless matrices of size two that the frame copies to each pair of
indices: `i` times the Pauli matrices, in the order `σ_y`, `σ_x`, `σ_z`. -/
def skewPauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0], !![Complex.I, 0; 0, -Complex.I]]

/-- The square of each of the three matrices is minus the identity. -/
theorem skewPauli_mul_self (k : Fin 3) : skewPauli k * skewPauli k = -1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [skewPauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Each of the three matrices is skew-Hermitian. -/
theorem skewPauli_conjTranspose (k : Fin 3) : (skewPauli k)ᴴ = -skewPauli k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [skewPauli, Matrix.conjTranspose_apply]

/-- Each of the three matrices has trace zero. -/
theorem trace_skewPauli (k : Fin 3) : (skewPauli k).trace = 0 := by
  fin_cases k <;> simp [skewPauli, Matrix.trace, Fin.sum_univ_two]

/-- The commutator of the two matrices that follow a given one in cyclic order is twice that
one. -/
theorem skewPauli_bracket (k : Fin 3) :
    skewPauli (k + 1) * skewPauli (k + 2) - skewPauli (k + 2) * skewPauli (k + 1) =
      (2 : ℂ) • skewPauli k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [skewPauli] <;> ring

variable {n : Type*}

/-- The sign of a direction as a complex number: `-1` if its sign bit is `true`, else `1`. -/
def FrameIndex.sign (c : FrameIndex n) : ℂ := if c.2.2 then -1 else 1

/-- The sign of a direction squares to one. -/
theorem FrameIndex.sign_mul_sign (c : FrameIndex n) : c.sign * c.sign = 1 := by
  unfold FrameIndex.sign
  split_ifs <;> norm_num

/-- The sign of a direction is real. -/
theorem FrameIndex.star_sign (c : FrameIndex n) : star c.sign = c.sign := by
  unfold FrameIndex.sign
  split_ifs <;> simp

/-- The matrix of size two of a direction: the matrix of its kind with its sign. -/
def FrameIndex.model (c : FrameIndex n) : Matrix (Fin 2) (Fin 2) ℂ := c.sign • skewPauli c.2.1

/-- The matrix of size two of a direction squares to minus the identity. -/
theorem FrameIndex.model_mul_model (c : FrameIndex n) : c.model * c.model = -1 := by
  simp only [FrameIndex.model, Matrix.smul_mul, Matrix.mul_smul, smul_smul, c.sign_mul_sign,
    one_smul, skewPauli_mul_self]

/-- The matrix of size two of a direction is skew-Hermitian. -/
theorem FrameIndex.conjTranspose_model (c : FrameIndex n) : c.modelᴴ = -c.model := by
  rw [FrameIndex.model, Matrix.conjTranspose_smul, c.star_sign, skewPauli_conjTranspose, smul_neg]

/-- The matrix of size two of a direction has trace zero. -/
theorem FrameIndex.trace_model (c : FrameIndex n) : c.model.trace = 0 := by
  rw [FrameIndex.model, Matrix.trace_smul, trace_skewPauli, smul_zero]

/-- A real combination `a + b M` of the identity and the matrix `M` of a direction, times its
conjugate transpose on the left, is `a² + b²` times the identity. -/
theorem FrameIndex.conjTranspose_combo_mul (c : FrameIndex n) (a b : ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • c.model)ᴴ *
        ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • c.model) =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, c.conjTranspose_model]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    c.model_mul_model, smul_neg, neg_neg]
  push_cast
  module

/-- The determinant of a real combination `a + b M` of the identity and the matrix `M` of a
direction is `a² + b²`. -/
theorem FrameIndex.det_combo (c : FrameIndex n) (a b : ℝ) :
    ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • c.model).det =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  obtain ⟨pq, k, s⟩ := c
  rw [Matrix.det_fin_two]
  fin_cases k <;> cases s <;>
    simp [FrameIndex.model, FrameIndex.sign, skewPauli] <;> ring_nf <;> simp

/-- The direction that comes first in the commutator giving the direction `c`: same pair and
sign, next kind in cyclic order. -/
def FrameIndex.left (c : FrameIndex n) : FrameIndex n := (c.1, c.2.1 + 1, c.2.2)

/-- The direction that comes second in the commutator giving the direction `c`: same pair, the
kind before it in cyclic order, positive sign. -/
def FrameIndex.right (c : FrameIndex n) : FrameIndex n := (c.1, c.2.1 + 2, false)

/-- In size two, the commutator of the matrices of `c.left` and `c.right` is twice the matrix of
`c`. -/
theorem FrameIndex.left_model_mul_right_model_sub (c : FrameIndex n) :
    c.left.model * c.right.model - c.right.model * c.left.model = (2 : ℂ) • c.model := by
  have hl : c.left.model = c.sign • skewPauli (c.2.1 + 1) := rfl
  have hr : c.right.model = skewPauli (c.2.1 + 2) := by
    simp [FrameIndex.model, FrameIndex.right, FrameIndex.sign]
  rw [hl, hr, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, skewPauli_bracket, FrameIndex.model,
    smul_comm]

/-- The two indices of a direction are distinct, so the map listing them is injective. -/
theorem FrameIndex.injective_pair (c : FrameIndex n) :
    Function.Injective ![c.1.1.1, c.1.1.2] := by
  have hne : c.1.1.1 ≠ c.1.1.2 := c.1.2
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

variable [DecidableEq n]

/-- The matrix with two columns that are the basis vectors at the two indices of a direction. -/
def FrameIndex.incl (c : FrameIndex n) : Matrix n (Fin 2) ℂ :=
  (1 : Matrix n n ℂ).submatrix id ![c.1.1.1, c.1.1.2]

/-- The matrix of the two basis vectors has real entries. -/
theorem FrameIndex.conjTranspose_incl (c : FrameIndex n) : c.inclᴴ = c.inclᵀ := by
  ext a i
  have h : c.incl i a = if i = ![c.1.1.1, c.1.1.2] a then 1 else 0 := rfl
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, h]
  split_ifs <;> simp

/-- Copying a matrix of size two to the rows and columns of a pair of indices commutes with the
conjugate transpose. -/
theorem FrameIndex.conjTranspose_incl_mul (c : FrameIndex n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (c.incl * M * c.inclᵀ)ᴴ = c.incl * Mᴴ * c.inclᵀ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← c.conjTranspose_incl,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [Fintype n]

/-- The two basis vectors of a direction are orthonormal. -/
theorem FrameIndex.transpose_incl_mul_incl (c : FrameIndex n) : c.inclᵀ * c.incl = 1 := by
  have h : c.inclᵀ * c.incl =
      ((1 : Matrix n n ℂ)ᵀ * 1).submatrix ![c.1.1.1, c.1.1.2] ![c.1.1.1, c.1.1.2] := rfl
  rw [h, Matrix.transpose_one, Matrix.mul_one, Matrix.submatrix_one _ c.injective_pair]

/-- Copying matrices of size two to the rows and columns of a pair of indices is
multiplicative. -/
theorem FrameIndex.incl_mul_mul_incl (c : FrameIndex n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    c.incl * M * c.inclᵀ * (c.incl * N * c.inclᵀ) = c.incl * (M * N) * c.inclᵀ := by
  calc c.incl * M * c.inclᵀ * (c.incl * N * c.inclᵀ)
      = c.incl * M * (c.inclᵀ * c.incl) * N * c.inclᵀ := by simp only [Matrix.mul_assoc]
    _ = c.incl * (M * N) * c.inclᵀ := by
      rw [c.transpose_incl_mul_incl, Matrix.mul_one, Matrix.mul_assoc c.incl M N]

/-- Copying a matrix of size two to the rows and columns of a pair of indices keeps the
trace. -/
theorem FrameIndex.trace_incl_mul (c : FrameIndex n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (c.incl * M * c.inclᵀ).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, c.transpose_incl_mul_incl, Matrix.one_mul]

/-- Copying a matrix of size two to the rows and columns of a pair of indices keeps the sum of
the squared absolute values of the entries. -/
theorem FrameIndex.sum_normSq_incl_mul (c : FrameIndex n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, ∑ j, Complex.normSq ((c.incl * M * c.inclᵀ) i j) = ∑ a, ∑ b, Complex.normSq (M a b) := by
  apply Complex.ofReal_injective
  rw [coe_sum_normSq_eq_trace, coe_sum_normSq_eq_trace, c.conjTranspose_incl_mul,
    c.incl_mul_mul_incl, c.trace_incl_mul]

/-- The direction with index `c = ((p, q), k, s)`: the matrix that is `E_pq - E_qp` for `k = 0`,
`i (E_pq + E_qp)` for `k = 1` and `i (E_pp - E_qq)` for `k = 2`, with a minus sign if `s` is
`true`.  It is the matrix of size two of `c` on the rows and columns `p`, `q`, and zero
elsewhere. -/
def frame (c : FrameIndex n) : Matrix n n ℂ := c.incl * c.model * c.inclᵀ

omit [Fintype n] in
/-- Each direction of the frame is skew-Hermitian. -/
theorem frame_conjTranspose (c : FrameIndex n) : (frame c)ᴴ = -frame c := by
  rw [frame, c.conjTranspose_incl_mul, c.conjTranspose_model, Matrix.mul_neg, Matrix.neg_mul]

/-- Each direction of the frame has trace zero. -/
theorem trace_frame (c : FrameIndex n) : (frame c).trace = 0 := by
  rw [frame, c.trace_incl_mul, c.trace_model]

/-- The squared Frobenius norm of each direction of the frame is two. -/
theorem sum_normSq_frame (c : FrameIndex n) :
    ∑ i, ∑ j, Complex.normSq (frame c i j) = 2 := by
  apply Complex.ofReal_injective
  rw [frame, c.sum_normSq_incl_mul, coe_sum_normSq_eq_trace, c.conjTranspose_model,
    Matrix.neg_mul, c.model_mul_model, neg_neg]
  simp [Matrix.trace]

/-- Each direction of the frame is half the commutator of two directions of the frame. -/
theorem frame_left_mul_right_sub (c : FrameIndex n) :
    frame c.left * frame c.right - frame c.right * frame c.left = (2 : ℂ) • frame c := by
  have hl : c.left.incl = c.incl := rfl
  have hr : c.right.incl = c.incl := rfl
  simp only [frame, hl, hr, c.incl_mul_mul_incl]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, c.left_model_mul_right_model_sub, Matrix.mul_smul,
    Matrix.smul_mul]

/-! ### Rotations with rational entries -/

/-- The rational parametrisation of the circle: the squares of `(1 - t²) / (1 + t²)` and of
`2t / (1 + t²)` add up to one. -/
theorem sq_add_sq_rationalCircle (t : ℝ) :
    ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- The rotation along the direction `c` with parameter `t`: the identity outside the rows and
columns `p`, `q` of `c`, and `cos θ + sin θ • M` on them, where `M` is the matrix of size two of
`c`, `cos θ = (1 - t²) / (1 + t²)` and `sin θ = 2t / (1 + t²)`. -/
noncomputable def rot (c : FrameIndex n) (t : ℝ) : Matrix n n ℂ :=
  1 + c.incl * ((((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) • c.model - 1) * c.inclᵀ

/-- The rotations are special unitary. -/
theorem rot_mem_specialUnitaryGroup (c : FrameIndex n) (t : ℝ) :
    rot c t ∈ Matrix.specialUnitaryGroup n ℂ := by
  set R : Matrix (Fin 2) (Fin 2) ℂ :=
    (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) • c.model with hR
  have hRR : Rᴴ * R = 1 := by
    rw [hR, c.conjTranspose_combo_mul, sq_add_sq_rationalCircle, Complex.ofReal_one, one_smul]
  have hdet : R.det = 1 := by
    rw [hR, c.det_combo, sq_add_sq_rationalCircle, Complex.ofReal_one]
  have hrot : rot c t = 1 + c.incl * (R - 1) * c.inclᵀ := rfl
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · have h2 : (Rᴴ - 1) * (R - 1) = -(Rᴴ - 1) - (R - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hRR, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one]
      abel
    have hAB : c.incl * (Rᴴ - 1) * c.inclᵀ * (c.incl * (R - 1) * c.inclᵀ) =
        -(c.incl * (Rᴴ - 1) * c.inclᵀ) - c.incl * (R - 1) * c.inclᵀ := by
      rw [c.incl_mul_mul_incl, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hrot,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, c.conjTranspose_incl_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hAB]
    abel
  · rw [hrot, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc,
      c.transpose_incl_mul_incl, Matrix.mul_one, add_sub_cancel, hdet]

/-- The squared Frobenius distance of the rotation with parameter `t` from its linear
approximation `1 + 2t • frame c` is `8t⁴ / (1 + t²)`. -/
theorem sum_normSq_rot_sub (c : FrameIndex n) (t : ℝ) :
    ∑ i, ∑ j, Complex.normSq ((rot c t - 1 - ((2 * t : ℝ) : ℂ) • frame c) i j) =
      8 * t ^ 4 / (1 + t ^ 2) := by
  have h : rot c t - 1 - ((2 * t : ℝ) : ℂ) • frame c =
      c.incl * ((((1 - t ^ 2) / (1 + t ^ 2) - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((2 * t / (1 + t ^ 2) - 2 * t : ℝ) : ℂ) • c.model) * c.inclᵀ := by
    rw [rot, frame]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Complex.ofReal_sub, Complex.ofReal_one]
    module
  have hreal : (((1 - t ^ 2) / (1 + t ^ 2) - 1) ^ 2 + (2 * t / (1 + t ^ 2) - 2 * t) ^ 2) * 2 =
      8 * t ^ 4 / (1 + t ^ 2) := by
    have h1 : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  apply Complex.ofReal_injective
  rw [h, c.sum_normSq_incl_mul, coe_sum_normSq_eq_trace, c.conjTranspose_combo_mul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← hreal]
  push_cast
  ring

/-- The Frobenius distance of the rotation with parameter `t` from its linear approximation
`1 + 2t • frame c` is at most `4t²`. -/
theorem sqrt_sum_normSq_rot_sub_le (c : FrameIndex n) (t : ℝ) :
    Real.sqrt (∑ i, ∑ j, Complex.normSq ((rot c t - 1 - ((2 * t : ℝ) : ℂ) • frame c) i j)) ≤
      4 * t ^ 2 := by
  rw [sum_normSq_rot_sub]
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : 8 * t ^ 4 / (1 + t ^ 2) ≤ (4 * t ^ 2) ^ 2 := by
    rw [div_le_iff₀ h1]
    nlinarith [sq_nonneg (t ^ 2), sq_nonneg (t ^ 3), sq_nonneg t]
  calc Real.sqrt (8 * t ^ 4 / (1 + t ^ 2)) ≤ Real.sqrt ((4 * t ^ 2) ^ 2) := Real.sqrt_le_sqrt h2
    _ = 4 * t ^ 2 := Real.sqrt_sq (by positivity)

/-! ### The frame inequality -/

/-- The real inner product of a skew-Hermitian matrix `S` with a direction of the frame, written
with the four entries of `S` at the pair of indices of the direction. -/
theorem FrameIndex.re_trace_conjTranspose_mul_frame (c : FrameIndex n) {S : Matrix n n ℂ}
    (hS : Sᴴ = -S) :
    ((Sᴴ * frame c).trace).re =
      -(S c.1.1.1 c.1.1.1 * c.model 0 0 + S c.1.1.1 c.1.1.2 * c.model 1 0 +
        (S c.1.1.2 c.1.1.1 * c.model 0 1 + S c.1.1.2 c.1.1.2 * c.model 1 1)).re := by
  have h : c.inclᵀ * S * c.incl =
      ((1 : Matrix n n ℂ)ᵀ * S * 1).submatrix ![c.1.1.1, c.1.1.2] ![c.1.1.1, c.1.1.2] := rfl
  rw [hS, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, frame, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The frame inequality: for every skew-Hermitian traceless matrix `S` of size `n ≥ 2`, some
direction `c` of the frame has real inner product `Re tr (Sᴴ * frame c)` with `S` at least the
Frobenius norm of `S` divided by `n`. -/
theorem exists_inv_card_mul_sqrt_le_re_trace [Nontrivial n] (S : Matrix n n ℂ)
    (hS : Sᴴ = -S) (htr : S.trace = 0) :
    ∃ c : FrameIndex n, (Fintype.card n : ℝ)⁻¹ * Real.sqrt (∑ i, ∑ j, Complex.normSq (S i j)) ≤
      ((Sᴴ * frame c).trace).re := by
  obtain ⟨p₀, q₀, h₀⟩ := exists_pair_ne n
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : FrameIndex n => ((Sᴴ * frame c).trace).re)
    ⟨(⟨(p₀, q₀), h₀⟩, 0, false), Finset.mem_univ _⟩
  refine ⟨c₀, ?_⟩
  set m : ℝ := ((Sᴴ * frame c₀).trace).re with hm
  have hle : ∀ c : FrameIndex n,
      -(S c.1.1.1 c.1.1.1 * c.model 0 0 + S c.1.1.1 c.1.1.2 * c.model 1 0 +
        (S c.1.1.2 c.1.1.1 * c.model 0 1 + S c.1.1.2 c.1.1.2 * c.model 1 1)).re ≤ m :=
    fun c => by
      rw [← c.re_trace_conjTranspose_mul_frame hS]
      exact hmax c (Finset.mem_univ c)
  have hskew : ∀ i j, S j i = -(starRingEnd ℂ) (S i j) := by
    intro i j
    have h := congrFun (congrFun hS i) j
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    simpa using congrArg star h
  have hre : ∀ i j, (S j i).re = -(S i j).re := fun i j => by rw [hskew i j]; simp
  have him : ∀ i j, (S j i).im = (S i j).im := fun i j => by rw [hskew i j]; simp
  have hoff_re : ∀ p q, p ≠ q → |(S p q).re| ≤ m / 2 := by
    intro p q h
    have h1 := hle (⟨(p, q), h⟩, 0, false)
    have h2 := hle (⟨(p, q), h⟩, 0, true)
    simp [FrameIndex.model, FrameIndex.sign, skewPauli, hre p q] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hoff_im : ∀ p q, p ≠ q → |(S p q).im| ≤ m / 2 := by
    intro p q h
    have h1 := hle (⟨(p, q), h⟩, 1, false)
    have h2 := hle (⟨(p, q), h⟩, 1, true)
    simp [FrameIndex.model, FrameIndex.sign, skewPauli, him p q] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have h0 : 0 ≤ m := by
    have := hoff_re p₀ q₀ h₀
    linarith [abs_nonneg (S p₀ q₀).re]
  have hdiag : ∀ p q, |(S p p).im - (S q q).im| ≤ m := by
    intro p q
    rcases eq_or_ne p q with rfl | h
    · simpa using h0
    have h1 := hle (⟨(p, q), h⟩, 2, false)
    have h2 := hle (⟨(p, q), h⟩, 2, true)
    simp [FrameIndex.model, FrameIndex.sign, skewPauli] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ j, (S j j).im = 0 := by
    have := congrArg Complex.im htr
    simpa [Matrix.trace, Complex.im_sum] using this
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : ∀ p, |(S p p).im| ≤ m := by
    intro p
    have hc : (Fintype.card n : ℝ) * (S p p).im = ∑ j, ((S p p).im - (S j j).im) := by
      rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hb : |(Fintype.card n : ℝ) * (S p p).im| ≤ Fintype.card n * m := by
      rw [hc]
      calc |∑ j, ((S p p).im - (S j j).im)| ≤ ∑ j, |(S p p).im - (S j j).im| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : n, m := Finset.sum_le_sum fun j _ => hdiag p j
        _ = Fintype.card n * m := by simp
    rw [abs_mul, abs_of_nonneg hcard.le] at hb
    exact le_of_mul_le_mul_left hb hcard
  have hent : ∀ i j, Complex.normSq (S i j) ≤ m ^ 2 := by
    intro i j
    rw [Complex.normSq_apply]
    rcases eq_or_ne i j with rfl | hij
    · have hre0 : (S i i).re = 0 := by
        have := hre i i
        linarith
      have := abs_le.mp (hd i)
      rw [hre0]
      nlinarith
    · have h1 := abs_le.mp (hoff_re i j hij)
      have h2 := abs_le.mp (hoff_im i j hij)
      nlinarith
  have htot : ∑ i, ∑ j, Complex.normSq (S i j) ≤ (Fintype.card n * m) ^ 2 := by
    calc ∑ i, ∑ j, Complex.normSq (S i j) ≤ ∑ _i : n, ∑ _j : n, m ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (Fintype.card n * m) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hsqrt : Real.sqrt (∑ i, ∑ j, Complex.normSq (S i j)) ≤ Fintype.card n * m :=
    calc Real.sqrt (∑ i, ∑ j, Complex.normSq (S i j))
        ≤ Real.sqrt ((Fintype.card n * m) ^ 2) := Real.sqrt_le_sqrt htot
      _ = Fintype.card n * m := Real.sqrt_sq (by positivity)
  rw [inv_mul_le_iff₀ hcard]
  exact hsqrt

end UnitaryApprox
