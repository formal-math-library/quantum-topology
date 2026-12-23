import Mathlib.Algebra.Algebra.Field
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Weight modules in matrices

Finite modules over the quantum `sl₂` of the bracket variable `A`, given by weights of a basis and
matrices of the raising and lowering operators. The coproduct is
`ΔE = E ⊗ 1 + A^(-2 wt) ⊗ E` and `ΔF = F ⊗ A^(2 wt) + 1 ⊗ F`, the left parallel being the left
factor. Only the weight relations are asked for: they are all that the braiding needs.
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity

/-- A module on the basis `ι`: a weight for each basis vector, an operator that raises it by two
and one that lowers it by two, as matrices acting on columns. -/
@[ext]
structure WeightModule (K ι : Type*) [Zero K] where
  /-- The weight of a basis vector. -/
  wt : ι → ℤ
  /-- The raising operator. -/
  raise : Matrix ι ι K
  /-- The lowering operator. -/
  lower : Matrix ι ι K
  wt_raise : ∀ i j, raise i j ≠ 0 → wt i = wt j + 2
  wt_lower : ∀ i j, lower i j ≠ 0 → wt i = wt j - 2

namespace WeightModule

variable {K : Type*} [Field K] {ι κ : Type*}

/-- The diagonal matrix `A ^ (k * wt)`. -/
def weightPow [DecidableEq ι] (A : Kˣ) (M : WeightModule K ι) (k : ℤ) : Matrix ι ι K :=
  diagonal fun i => ((A ^ (k * M.wt i) : Kˣ) : K)

/-- The tensor product, the first factor on the left. -/
def tensor [DecidableEq ι] [DecidableEq κ] (A : Kˣ) (M : WeightModule K ι)
    (N : WeightModule K κ) : WeightModule K (ι × κ) where
  wt x := M.wt x.1 + N.wt x.2
  raise := M.raise ⊗ₖ 1 + M.weightPow A (-2) ⊗ₖ N.raise
  lower := M.lower ⊗ₖ N.weightPow A 2 + 1 ⊗ₖ N.lower
  wt_raise := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    by_cases hac : a = c <;> by_cases hbd : b = d
    · subst hac hbd
      simp only [weightPow, Matrix.add_apply, kroneckerMap_apply, one_apply_eq, mul_one,
        diagonal_apply_eq] at h
      by_cases h' : M.raise a a = 0
      · rw [h', zero_add] at h
        have := N.wt_raise _ _ (right_ne_zero_of_mul h); omega
      · have := M.wt_raise _ _ h'; omega
    · subst hac
      simp [weightPow, hbd] at h
      have := N.wt_raise _ _ h.2
      simp only; omega
    · subst hbd
      simp [weightPow, hac] at h
      have := M.wt_raise _ _ h
      simp only; omega
    · simp [weightPow, hac, hbd] at h
  wt_lower := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    by_cases hac : a = c <;> by_cases hbd : b = d
    · subst hac hbd
      simp only [weightPow, Matrix.add_apply, kroneckerMap_apply, one_apply_eq, one_mul,
        diagonal_apply_eq] at h
      by_cases h' : N.lower b b = 0
      · rw [h', add_zero] at h
        have := M.wt_lower _ _ (left_ne_zero_of_mul h); omega
      · have := N.wt_lower _ _ h'; omega
    · subst hac
      simp [weightPow, hbd] at h
      have := N.wt_lower _ _ h
      simp only; omega
    · subst hbd
      simp [weightPow, hac] at h
      have := M.wt_lower _ _ h.1
      simp only; omega
    · simp [weightPow, hac, hbd] at h

/-- The same module with its basis renamed. -/
def reindex (e : ι ≃ κ) (M : WeightModule K ι) : WeightModule K κ where
  wt := M.wt ∘ e.symm
  raise := M.raise.submatrix e.symm e.symm
  lower := M.lower.submatrix e.symm e.symm
  wt_raise i j := M.wt_raise (e.symm i) (e.symm j)
  wt_lower i j := M.wt_lower (e.symm i) (e.symm j)

/-- The transposed module: the dual one for the variable `A⁻¹`. -/
def dual (M : WeightModule K ι) : WeightModule K ι where
  wt i := -M.wt i
  raise := M.raiseᵀ
  lower := M.lowerᵀ
  wt_raise i j h := by have := M.wt_raise j i h; omega
  wt_lower i j h := by have := M.wt_lower j i h; omega

/-- A direct sum. -/
def sum {S : Type*} [DecidableEq S] {ι : S → Type*} (M : ∀ s, WeightModule K (ι s)) :
    WeightModule K (Σ s, ι s) where
  wt x := (M x.1).wt x.2
  raise := blockDiagonal' fun s => (M s).raise
  lower := blockDiagonal' fun s => (M s).lower
  wt_raise := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    obtain rfl : s = t := by_contra fun hst => h (blockDiagonal'_apply_ne _ i j hst)
    exact (M s).wt_raise i j (by rwa [blockDiagonal'_apply_eq] at h)
  wt_lower := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    obtain rfl : s = t := by_contra fun hst => h (blockDiagonal'_apply_ne _ i j hst)
    exact (M s).wt_lower i j (by rwa [blockDiagonal'_apply_eq] at h)

/-- The fundamental module: `true` of weight `1`, `false` of weight `-1`. -/
def fundamental : WeightModule K Bool where
  wt b := if b then 1 else -1
  raise := of fun i j => if i = true ∧ j = false then 1 else 0
  lower := of fun i j => if i = false ∧ j = true then 1 else 0
  wt_raise i j := by cases i <;> cases j <;> simp
  wt_lower i j := by cases i <;> cases j <;> simp

/-- A word as its first letter and the rest. -/
def consWord (m : ℕ) : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
  Fin.consEquiv fun _ => Bool

/-- The tensor powers of the fundamental module, on the words of its letters. -/
def tensorPower (A : Kˣ) : (m : ℕ) → WeightModule K (Fin m → Bool)
  | 0 => ⟨0, 0, 0, by simp, by simp⟩
  | m + 1 => (fundamental.tensor A (tensorPower A m)).reindex (consWord m)

/-- The module of dimension `n` on the basis `v j = F ^ j v 0`. -/
def irreducible (A : Kˣ) (n : ℕ) : WeightModule K (Fin n) where
  wt j := (n : ℤ) - 1 - 2 * (j : ℕ)
  raise := of fun i j =>
    if (i : ℕ) + 1 = j then qNat (A ^ 2) j * qNat (A ^ 2) (n - j) else 0
  lower := of fun i j => if (i : ℕ) = j + 1 then 1 else 0
  wt_raise i j h := by
    simp only [of_apply] at h
    split_ifs at h with hij
    · omega
    · exact absurd rfl h
  wt_lower i j h := by
    simp only [of_apply] at h
    split_ifs at h with hij
    · omega
    · exact absurd rfl h

/-- The quantum dimension in the sign convention of the bracket, a closed strand's value. -/
def circleTrace [Fintype ι] (A : Kˣ) (M : WeightModule K ι) : K :=
  ∑ i, (((-A ^ 2) ^ M.wt i : Kˣ) : K)

/-- A map of modules, from `M` to `N`. -/
def IsHom [Fintype ι] [Fintype κ] (M : WeightModule K ι) (N : WeightModule K κ)
    (g : Matrix κ ι K) : Prop :=
  (∀ i j, g i j ≠ 0 → N.wt i = M.wt j) ∧ g * M.raise = N.raise * g ∧ g * M.lower = N.lower * g

theorem wt_raise_pow [Fintype ι] [DecidableEq ι] (M : WeightModule K ι) :
    ∀ (k : ℕ) (i j : ι), (M.raise ^ k) i j ≠ 0 → M.wt i = M.wt j + 2 * k
  | 0, i, j, h => by
    rw [pow_zero] at h
    obtain rfl : i = j := by_contra fun hij => h (one_apply_ne hij)
    simp
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := wt_raise_pow M k i l (left_ne_zero_of_mul hl)
    have := M.wt_raise l j (right_ne_zero_of_mul hl)
    push_cast
    omega

theorem wt_lower_pow [Fintype ι] [DecidableEq ι] (M : WeightModule K ι) :
    ∀ (k : ℕ) (i j : ι), (M.lower ^ k) i j ≠ 0 → M.wt i = M.wt j - 2 * k
  | 0, i, j, h => by
    rw [pow_zero] at h
    obtain rfl : i = j := by_contra fun hij => h (one_apply_ne hij)
    simp
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have := wt_lower_pow M k i l (left_ne_zero_of_mul hl)
    have := M.wt_lower l j (right_ne_zero_of_mul hl)
    push_cast
    omega

theorem wt_tensorPower (A : Kˣ) : ∀ (m : ℕ) (w : Fin m → Bool),
    (tensorPower A m).wt w = wordWeight w
  | 0, w => by simp [tensorPower, wordWeight]
  | m + 1, w => by
    have h : (consWord m).symm w = (w 0, Fin.tail w) := rfl
    simp only [tensorPower, reindex, tensor, Function.comp_apply, h, wt_tensorPower A m,
      wordWeight, Fin.sum_univ_succ, fundamental, Fin.tail]

theorem dual_tensor [DecidableEq ι] [DecidableEq κ] (A : Kˣ) (M : WeightModule K ι)
    (N : WeightModule K κ) : (M.tensor A N).dual = M.dual.tensor A⁻¹ N.dual := by
  ext1
  · funext x
    simp only [dual, tensor]
    ring
  · simp [dual, tensor, weightPow, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose]
  · simp [dual, tensor, weightPow, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose]

end WeightModule

end Canon.QHolonomicity
