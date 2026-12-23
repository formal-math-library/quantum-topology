import Canon.LieSuper.SuperMatrix
import Canon.Lemmas.LieSuper.SuperMatrix
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for matrices over a super vector space

For a basis indexed by `m ⊕ n`, with the vectors indexed by `m` even and those indexed by `n`
odd, the even matrices are the block diagonal ones, the odd matrices are the block antidiagonal
ones, and the supertrace of a block matrix is the trace of its upper left block minus the trace of
its lower right block.  The supertrace differs from the trace, vanishes on supercommutators of
homogeneous matrices, and reduces to the trace when all basis vectors are even.
-/

namespace Matrix.SuperSanity

open Matrix

variable {R : Type*} [CommRing R] {m n : Type*}

/-- The degrees for a basis indexed by `m ⊕ n`: even on `m`, odd on `n`. -/
def deg (m n : Type*) : m ⊕ n → ZMod 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-! ### Even and odd matrices -/

/-- A block matrix is even exactly when its off-diagonal blocks vanish. -/
theorem fromBlocks_mem_parityPart_zero_iff (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    fromBlocks A B C D ∈ parityPart (deg m n) 0 ↔ B = 0 ∧ C = 0 := by
  rw [mem_parityPart]
  constructor
  · intro h
    constructor
    · ext a b
      exact h (Sum.inl a) (Sum.inr b) (by simp [deg])
    · ext a b
      exact h (Sum.inr a) (Sum.inl b) (by simp [deg])
  · rintro ⟨rfl, rfl⟩ (a | a) (b | b) hab
    · simp [deg] at hab
    · rfl
    · rfl
    · exact absurd (by simp [deg]; decide) hab

/-- A block matrix is odd exactly when its diagonal blocks vanish. -/
theorem fromBlocks_mem_parityPart_one_iff (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    fromBlocks A B C D ∈ parityPart (deg m n) 1 ↔ A = 0 ∧ D = 0 := by
  rw [mem_parityPart]
  constructor
  · intro h
    constructor
    · ext a b
      exact h (Sum.inl a) (Sum.inl b) (by simp [deg])
    · ext a b
      exact h (Sum.inr a) (Sum.inr b) (by simp [deg])
  · rintro ⟨rfl, rfl⟩ (a | a) (b | b) hab
    · rfl
    · simp [deg] at hab
    · simp [deg] at hab
    · rfl

/-- The matrix unit at `(a, b)` has degree `ε a + ε b`. -/
theorem single_mem_parityPart {ι : Type*} [DecidableEq ι] (ε : ι → ZMod 2) (a b : ι) (c : R) :
    Matrix.single a b c ∈ parityPart ε (ε a + ε b) := by
  intro a' b' hab
  by_cases h : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    exact absurd rfl hab
  · simp [h]

/-- Every matrix is the sum of an even and an odd matrix, in a unique way. -/
theorem isCompl_parityPart_zero_one {ι : Type*} (ε : ι → ZMod 2) :
    IsCompl (parityPart (R := R) ε 0) (parityPart ε 1) :=
  isCompl_parityPart ε

/-- The identity matrix is even and not odd. -/
theorem one_mem_parityPart_zero_not_one :
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) ∈ parityPart (deg (Fin 1) (Fin 1)) 0 ∧
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) ∉ parityPart (deg (Fin 1) (Fin 1)) 1 := by
  refine ⟨one_mem_parityPart _, fun h => ?_⟩
  have := h (Sum.inl 0) (Sum.inl 0) (by simp [deg])
  simp at this

/-- The product of matrices of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_parityPart_add {ι : Type*} [Fintype ι] (ε : ι → ZMod 2) (i j : ZMod 2)
    (M N : Matrix ι ι R) (hM : M ∈ parityPart ε i) (hN : N ∈ parityPart ε j) :
    M * N ∈ parityPart ε (i + j) :=
  mul_mem_parityPart ε i j M N hM hN

/-! ### The supertrace -/

/-- The supertrace of a block matrix is the trace of the even-even block minus the trace of the
odd-odd block. -/
theorem supertrace_fromBlocks [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    supertrace (deg m n) (fromBlocks A B C D) = Matrix.trace A - Matrix.trace D := by
  simp [supertrace_apply, deg, Matrix.trace, ZMod.val_one, sub_eq_add_neg]

/-- The supertrace of the identity matrix of a super vector space of dimension `p|q` is
`p - q`. -/
theorem supertrace_one (p q : ℕ) :
    supertrace (deg (Fin p) (Fin q)) (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℚ) =
      (p : ℚ) - q := by
  rw [← Matrix.fromBlocks_one, supertrace_fromBlocks]
  simp

/-- The supertrace is not the trace: on the super vector space of dimension `1|1` the identity has
supertrace `0` and trace `2`. -/
theorem supertrace_ne_trace :
    supertrace (deg (Fin 1) (Fin 1)) (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) ≠
      Matrix.trace (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) := by
  have h := supertrace_one 1 1
  rw [h]
  simp

/-- When all basis vectors are even the supertrace is the trace. -/
theorem supertrace_of_even {ι : Type*} [Fintype ι] (M : Matrix ι ι R) :
    supertrace (fun _ => 0) M = Matrix.trace M := by
  simp [supertrace_apply, Matrix.trace]

/-- When all basis vectors are odd the supertrace is minus the trace. -/
theorem supertrace_of_odd {ι : Type*} [Fintype ι] (M : Matrix ι ι R) :
    supertrace (fun _ => 1) M = -Matrix.trace M := by
  simp [supertrace_apply, Matrix.trace, ZMod.val_one]

/-- The supertrace vanishes on the supercommutator `M N - (-1)^(i j) N M` of homogeneous matrices
of degrees `i` and `j`. -/
theorem supertrace_supercommutator {ι : Type*} [Fintype ι] (ε : ι → ZMod 2) (i j : ZMod 2)
    (M N : Matrix ι ι R) (hM : M ∈ parityPart ε i) (hN : N ∈ parityPart ε j) :
    supertrace ε (M * N - (-1 : R) ^ (i.val * j.val) • (N * M)) = 0 := by
  rw [map_sub, map_smul, supertrace_mul_comm ε hM hN, smul_eq_mul, sub_self]

/-- The supertrace of an odd matrix is zero. -/
theorem supertrace_of_mem_odd {ι : Type*} [Fintype ι] (ε : ι → ZMod 2) (M : Matrix ι ι R)
    (hM : M ∈ parityPart ε 1) : supertrace ε M = 0 := by
  rw [supertrace_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ε a + ε a ≠ 1 := by
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> rw [h] <;> decide
  rw [hM a a h, mul_zero]

/-- The ordinary trace does not vanish on supercommutators: for the odd matrix `Q` of the super
vector space of dimension `1|1` with both off-diagonal entries `1`, the supercommutator
`Q Q + Q Q` is twice the identity, with trace `4` and supertrace `0`. -/
theorem trace_supercommutator_ne_zero :
    Matrix.trace ((fromBlocks 0 1 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) * fromBlocks 0 1 1 0 +
      fromBlocks 0 1 1 0 * fromBlocks 0 1 1 0) = 4 ∧
    supertrace (deg (Fin 1) (Fin 1))
      ((fromBlocks 0 1 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) * fromBlocks 0 1 1 0 +
        fromBlocks 0 1 1 0 * fromBlocks 0 1 1 0) = 0 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, supertrace_fromBlocks]
  simp [Matrix.trace]
  norm_num

/-! ### The supertrace form -/

/-- The supertrace form `(M, N) ↦ sTr (M N)` is non-degenerate: a matrix `M` with `sTr (M N) = 0`
for all `N` is zero. -/
theorem eq_zero_of_supertrace_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (M : Matrix ι ι R) (h : ∀ N : Matrix ι ι R, supertrace ε (M * N) = 0) : M = 0 := by
  ext a b
  have h1 := h (Matrix.single b a 1)
  rw [supertrace_apply] at h1
  have h2 : ∀ c : ι, (-1 : R) ^ (ε c).val * (M * Matrix.single b a (1 : R) : Matrix ι ι R) c c =
      if c = a then (-1 : R) ^ (ε a).val * M a b else 0 := by
    intro c
    by_cases hc : c = a
    · subst hc
      simp
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_ite_eq' Finset.univ a] at h1
  simp only [Finset.mem_univ, if_true] at h1
  rcases neg_one_pow_eq_or R (ε a).val with h3 | h3 <;> rw [h3] at h1 <;> simpa using h1

/-- The supertrace form is invariant: `sTr ([X, Z] Y) = sTr (X [Z, Y])` for homogeneous matrices
`X`, `Z`, `Y` of degrees `i`, `j`, `k`, where `[M, N] = M N - (-1)^(|M| |N|) N M` is the
supercommutator. -/
theorem supertrace_supercommutator_mul {ι : Type*} [Fintype ι] (ε : ι → ZMod 2) (i j k : ZMod 2)
    (X Z Y : Matrix ι ι R) (hX : X ∈ parityPart ε i) (hZ : Z ∈ parityPart ε j)
    (hY : Y ∈ parityPart ε k) :
    supertrace ε ((X * Z - (-1 : R) ^ (i.val * j.val) • (Z * X)) * Y) =
      supertrace ε (X * (Z * Y - (-1 : R) ^ (j.val * k.val) • (Y * Z))) := by
  have h := supertrace_mul_comm ε hZ (mul_mem_parityPart ε i k X Y hX hY)
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, map_sub, map_smul, smul_eq_mul,
    Matrix.mul_assoc, h]
  have hs : (-1 : R) ^ (i.val * j.val) * (-1 : R) ^ (j.val * (i + k).val) =
      (-1 : R) ^ (j.val * k.val) := by
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
      simp [ZMod.val_one, show ((1 : ZMod 2) + 1) = 0 from by decide]
  rw [← hs, mul_assoc]

end Matrix.SuperSanity
