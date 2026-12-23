/-
Models of quantum `sl₂` with idempotents: the two-dimensional representation and the left
regular representation of `U̇`.
-/
import Canon.Lemmas.QuantumGroup.Sl2Dot.Presentation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Diagonal

/-!
# Models of quantum `sl₂` with idempotents

## The two-dimensional representation

For a nonzero `v` with `v ≠ v⁻¹` the matrices

`e = !![0, 1; 0, 0]`, `f = !![0, 0; 1, 0]`, `k = !![v, 0; 0, v⁻¹]`, `k' = !![v⁻¹, 0; 0, v]`

together with the projections `p 1 = !![1, 0; 0, 0]`, `p (-1) = !![0, 0; 0, 1]` and `p n = 0` for
the other integers satisfy `QuantumGroup.IdemSl2.IdemRel v`: this is the representation of
highest weight `1`, with weights `1` and `-1`.

## The regular model

For a nonzero `v` with `v ≠ v⁻¹`, the vector space with basis `ε (b, a, n)` (`b a : ℕ`, `n : ℤ`)
is a representation of quantum `sl₂` with idempotents.  The vector `ε (b, a, n)` stands for the
monomial `F^b E^a 1_n`, and the operators are those of left multiplication:

* `F ε (b, a, n) = ε (b + 1, a, n)`,
* `E ε (b, a, n) = ε (b, a + 1, n) + [b] [n + 2 a + 1 - b] ε (b - 1, a, n)`,
* `K ε (b, a, n) = v ^ (n + 2 a - 2 b) ε (b, a, n)`,
* `1_m ε (b, a, n) = ε (b, a, n)` if `m = n + 2 a - 2 b`, and `0` otherwise.

The relations hold (`idemRel_model`).  Since `F^b E^a 1_n` sends `ε (0, 0, n)` to `ε (b, a, n)`,
the monomials `F^b E^a 1_n` are linearly independent in every algebra that maps to this model.

## Weight representations

Matrices `e`, `f` that raise and lower a weight function by `2`, with `e f - f e` the diagonal
matrix of the quantum integers of the weights, satisfy the relations together with the diagonal
matrices `v ^ w`, `v ^ (-w)` and the projections to the weight spaces (`idemRel_of_weight`).
Examples: the one-dimensional representation of weight `0` (`idemRel_trivial`) and the
three-dimensional representation with weights `-2`, `0`, `2` in the basis `x`, `E x`, `E² x`
(`idemRel_threeDim`).  In the latter `E`, `F` and the idempotents act by matrices with entries in
`ℤ[v, v⁻¹]`, while the divided power `E^(2) 1_{-2}` has the entry `1 / (v + v⁻¹)`.
-/

namespace QuantumGroup.IdemSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- The matrix of `E` in the two-dimensional representation. -/
def twoDimE (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 1; 0, 0]

/-- The matrix of `F` in the two-dimensional representation. -/
def twoDimF (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 0; 1, 0]

/-- The matrix of `K` in the two-dimensional representation. -/
def twoDimK (v : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![v, 0; 0, v⁻¹]

/-- The matrix of `K⁻¹` in the two-dimensional representation. -/
def twoDimK' (v : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![v⁻¹, 0; 0, v]

/-- The matrix of the idempotent `1_n` in the two-dimensional representation: the projection to
the weight space of weight `n`, which is a line for `n = 1` and `n = -1` and zero otherwise. -/
def twoDimP (𝕜 : Type*) [Field 𝕜] (n : ℤ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  if n = 1 then !![1, 0; 0, 0] else if n = -1 then !![0, 0; 0, 1] else 0

/-- The two-dimensional representation satisfies the relations of quantum `sl₂` with
idempotents. -/
theorem idemRel_twoDim (v : 𝕜) (hv : v ≠ 0) (hv' : v - v⁻¹ ≠ 0) :
    IdemRel v (twoDimE 𝕜) (twoDimF 𝕜) (twoDimK v) (twoDimK' v) (twoDimP 𝕜) where
  k_mul_k' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimK, twoDimK', hv]
  k'_mul_k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimK, twoDimK', hv]
  k_mul_e := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimK, twoDimE]
    field_simp
  k_mul_f := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimK, twoDimF]
    field_simp
  e_mul_f := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimK, twoDimK', twoDimE, twoDimF, hv']
    rw [← neg_sub v, mul_neg, inv_mul_cancel₀ hv']
  p_mul_p n m := by
    by_cases hn : n = 1
    · by_cases hm : m = 1
      · subst hn hm
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twoDimP]
      · by_cases hm' : m = -1
        · subst hn hm'
          ext i j
          fin_cases i <;> fin_cases j <;> simp [twoDimP]
        · subst hn
          simp [twoDimP, hm, hm', Ne.symm hm]
    · by_cases hn' : n = -1
      · by_cases hm : m = 1
        · subst hn' hm
          ext i j
          fin_cases i <;> fin_cases j <;> simp [twoDimP]
        · by_cases hm' : m = -1
          · subst hn' hm'
            ext i j
            fin_cases i <;> fin_cases j <;> simp [twoDimP]
          · subst hn'
            simp [twoDimP, hm, hm', Ne.symm hm']
      · simp [twoDimP, hn, hn']
  k_mul_p n := by
    by_cases hn : n = 1
    · subst hn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimK]
    · by_cases hn' : n = -1
      · subst hn'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimK]
      · simp [twoDimP, hn, hn']
  p_mul_k n := by
    by_cases hn : n = 1
    · subst hn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimK]
    · by_cases hn' : n = -1
      · subst hn'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimK]
      · simp [twoDimP, hn, hn']
  e_mul_p n := by
    by_cases hn : n = 1
    · subst hn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimE]
    · by_cases hn' : n = -1
      · subst hn'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimE]
      · by_cases hn'' : n = -3
        · subst hn''
          ext i j
          fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimE]
        · have h1 : n + 2 ≠ 1 := by omega
          have h2 : n + 2 ≠ -1 := by omega
          simp [twoDimP, hn, hn', h1, h2]
  f_mul_p n := by
    by_cases hn : n = 1
    · subst hn
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimF]
    · by_cases hn' : n = -1
      · subst hn'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimF]
      · by_cases hn'' : n = 3
        · subst hn''
          ext i j
          fin_cases i <;> fin_cases j <;> simp [twoDimP, twoDimF]
        · have h1 : n - 2 ≠ 1 := by omega
          have h2 : n - 2 ≠ -1 := by omega
          simp [twoDimP, hn, hn', h1, h2]

end QuantumGroup.IdemSl2

namespace QuantumGroup.IdemSl2

open QuantumGroup.Sl2Dot

variable {𝕜 : Type*} [Field 𝕜]

/-- The space of the regular model: finitely supported functions on triples `(b, a, n)`. -/
abbrev PbwSpace (𝕜 : Type*) [Field 𝕜] : Type _ :=
  (ℕ × ℕ × ℤ) →₀ 𝕜

/-- The basis vector `ε (b, a, n)` of the regular model, which stands for `F^b E^a 1_n`. -/
noncomputable abbrev pbwVec (𝕜 : Type*) [Field 𝕜] (b a : ℕ) (n : ℤ) : PbwSpace 𝕜 :=
  Finsupp.single (b, a, n) 1

/-- The operator of `F` in the regular model. -/
noncomputable def modelF (𝕜 : Type*) [Field 𝕜] : Module.End 𝕜 (PbwSpace 𝕜) :=
  Finsupp.linearCombination 𝕜 fun i : ℕ × ℕ × ℤ => pbwVec 𝕜 (i.1 + 1) i.2.1 i.2.2

/-- The operator of `E` in the regular model. -/
noncomputable def modelE (v : 𝕜) : Module.End 𝕜 (PbwSpace 𝕜) :=
  Finsupp.linearCombination 𝕜 fun i : ℕ × ℕ × ℤ => pbwVec 𝕜 i.1 (i.2.1 + 1) i.2.2 +
    (qNum v i.1 * qNum v (i.2.2 + 2 * i.2.1 + 1 - i.1)) • pbwVec 𝕜 (i.1 - 1) i.2.1 i.2.2

/-- The operator of `K` in the regular model. -/
noncomputable def modelK (v : 𝕜) : Module.End 𝕜 (PbwSpace 𝕜) :=
  Finsupp.linearCombination 𝕜 fun i : ℕ × ℕ × ℤ =>
    v ^ (i.2.2 + 2 * i.2.1 - 2 * i.1) • pbwVec 𝕜 i.1 i.2.1 i.2.2

/-- The operator of `K⁻¹` in the regular model. -/
noncomputable def modelK' (v : 𝕜) : Module.End 𝕜 (PbwSpace 𝕜) :=
  Finsupp.linearCombination 𝕜 fun i : ℕ × ℕ × ℤ =>
    v ^ (-(i.2.2 + 2 * i.2.1 - 2 * i.1)) • pbwVec 𝕜 i.1 i.2.1 i.2.2

/-- The operator of the idempotent `1_m` in the regular model: the projection to the span of the
basis vectors of weight `m`. -/
noncomputable def modelP (𝕜 : Type*) [Field 𝕜] (m : ℤ) : Module.End 𝕜 (PbwSpace 𝕜) :=
  Finsupp.linearCombination 𝕜 fun i : ℕ × ℕ × ℤ =>
    if i.2.2 + 2 * i.2.1 - 2 * i.1 = m then pbwVec 𝕜 i.1 i.2.1 i.2.2 else 0

/-- `F ε (b, a, n) = ε (b + 1, a, n)`. -/
@[simp]
theorem modelF_vec (b a : ℕ) (n : ℤ) : modelF 𝕜 (pbwVec 𝕜 b a n) = pbwVec 𝕜 (b + 1) a n := by
  simp [modelF]

/-- `E ε (b, a, n) = ε (b, a + 1, n) + [b] [n + 2 a + 1 - b] ε (b - 1, a, n)`. -/
@[simp]
theorem modelE_vec (v : 𝕜) (b a : ℕ) (n : ℤ) :
    modelE v (pbwVec 𝕜 b a n) = pbwVec 𝕜 b (a + 1) n +
      (qNum v b * qNum v (n + 2 * a + 1 - b)) • pbwVec 𝕜 (b - 1) a n := by
  simp [modelE]

/-- `K ε (b, a, n) = v ^ (n + 2 a - 2 b) ε (b, a, n)`. -/
@[simp]
theorem modelK_vec (v : 𝕜) (b a : ℕ) (n : ℤ) :
    modelK v (pbwVec 𝕜 b a n) = v ^ (n + 2 * a - 2 * b) • pbwVec 𝕜 b a n := by
  simp [modelK]

/-- `K⁻¹ ε (b, a, n) = v ^ (-(n + 2 a - 2 b)) ε (b, a, n)`. -/
@[simp]
theorem modelK'_vec (v : 𝕜) (b a : ℕ) (n : ℤ) :
    modelK' v (pbwVec 𝕜 b a n) = v ^ (-(n + 2 * a - 2 * b)) • pbwVec 𝕜 b a n := by
  simp [modelK']

/-- `1_m ε (b, a, n)` is `ε (b, a, n)` if `m = n + 2 a - 2 b` and `0` otherwise. -/
@[simp]
theorem modelP_vec (m : ℤ) (b a : ℕ) (n : ℤ) :
    modelP 𝕜 m (pbwVec 𝕜 b a n) = if n + 2 * a - 2 * b = m then pbwVec 𝕜 b a n else 0 := by
  simp [modelP]

/-- Two endomorphisms of the regular model agree when they agree on the basis vectors. -/
theorem pbwSpace_end_ext {φ ψ : Module.End 𝕜 (PbwSpace 𝕜)}
    (h : ∀ (b a : ℕ) (n : ℤ), φ (pbwVec 𝕜 b a n) = ψ (pbwVec 𝕜 b a n)) : φ = ψ := by
  apply Finsupp.lhom_ext
  rintro ⟨b, a, n⟩ c
  have hc : Finsupp.single (b, a, n) c = c • pbwVec 𝕜 b a n := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, h]

/-- The regular model satisfies the relations of quantum `sl₂` with idempotents. -/
theorem idemRel_model (v : 𝕜) (hv0 : v ≠ 0) (hv : v - v⁻¹ ≠ 0) :
    IdemRel v (modelE v) (modelF 𝕜) (modelK v) (modelK' v) (modelP 𝕜) where
  k_mul_k' := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, modelK'_vec, map_smul, modelK_vec, smul_smul, ← zpow_add₀ hv0,
      neg_add_cancel, zpow_zero, one_smul, Module.End.one_apply]
  k'_mul_k := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, modelK_vec, map_smul, modelK'_vec, smul_smul, ← zpow_add₀ hv0,
      add_neg_cancel, zpow_zero, one_smul, Module.End.one_apply]
  k_mul_e := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, modelE_vec, modelK_vec,
      map_add, map_smul, map_smul, modelK_vec, modelK_vec, modelE_vec, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      rw [← zpow_ofNat, ← zpow_add₀ hv0]
      congr 1
      push_cast
      ring
    · rcases b with _ | b
      · simp [qNum_zero]
      · rw [Nat.add_one_sub_one]
        congr 1
        rw [← zpow_ofNat, ← zpow_add₀ hv0]
        have e : (n + 2 * (a : ℤ) - 2 * (b : ℤ)) =
            ((2 : ℕ) : ℤ) + (n + 2 * (a : ℤ) - 2 * ((b + 1 : ℕ) : ℤ)) := by
          push_cast
          ring
        rw [e, Nat.cast_ofNat, mul_comm]
  k_mul_f := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, modelF_vec, modelK_vec,
      modelK_vec, map_smul, modelF_vec, smul_smul]
    congr 1
    rw [← zpow_ofNat, ← zpow_neg, ← zpow_add₀ hv0]
    congr 1
    push_cast
    ring
  e_mul_f := by
    apply pbwSpace_end_ext
    intro b a n
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, modelF_vec, modelE_vec, modelE_vec, map_add, map_smul, modelF_vec,
      modelF_vec, modelK_vec, modelK'_vec]
    have hK : (v - v⁻¹)⁻¹ • (v ^ (n + 2 * (a : ℤ) - 2 * b) • pbwVec 𝕜 b a n -
        v ^ (-(n + 2 * (a : ℤ) - 2 * b)) • pbwVec 𝕜 b a n) =
        qNum v (n + 2 * a - 2 * b) • pbwVec 𝕜 b a n := by
      rw [← sub_smul, smul_smul, qNum, div_eq_inv_mul]
    rw [hK]
    rcases b with _ | b
    · simp only [Nat.cast_zero, qNum_zero, zero_mul, zero_smul, add_zero, zero_add,
        Nat.add_one_sub_one, Nat.cast_one, qNum_one hv, one_mul, add_sub_cancel_left]
      congr 2
      ring
    · have h1 := qNum_succ_mul_sub hv0 hv ((b : ℤ) + 1) (n + 2 * a - ((b : ℤ) + 1))
      rw [Nat.add_one_sub_one, Nat.add_one_sub_one, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      have e1 : n + 2 * (a : ℤ) + 1 - ((b : ℤ) + 1 + 1) = n + 2 * a - ((b : ℤ) + 1) := by ring
      have e2 : n + 2 * (a : ℤ) + 1 - ((b : ℤ) + 1) = n + 2 * a - ((b : ℤ) + 1) + 1 := by ring
      have e3 : n + 2 * (a : ℤ) - 2 * ((b : ℤ) + 1) =
          n + 2 * a - ((b : ℤ) + 1) - ((b : ℤ) + 1) := by ring
      rw [e1, e2, e3]
      exact h1
  p_mul_p m l := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, modelP_vec]
    by_cases h1 : n + 2 * (a : ℤ) - 2 * b = l
    · rw [if_pos h1, modelP_vec]
      by_cases h2 : m = l
      · rw [if_pos h2, modelP_vec, if_pos (h1.trans h2.symm)]
      · rw [if_neg h2, if_neg (fun h => h2 (h.symm.trans h1)), LinearMap.zero_apply]
    · rw [if_neg h1, map_zero]
      by_cases h2 : m = l
      · rw [if_pos h2, modelP_vec, if_neg (fun h => h1 (h.trans h2))]
      · rw [if_neg h2, LinearMap.zero_apply]
  k_mul_p m := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, LinearMap.smul_apply, modelP_vec]
    by_cases h1 : n + 2 * (a : ℤ) - 2 * b = m
    · rw [if_pos h1, modelK_vec, h1]
    · rw [if_neg h1, map_zero, smul_zero]
  p_mul_k m := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, LinearMap.smul_apply, modelK_vec, map_smul, modelP_vec]
    by_cases h1 : n + 2 * (a : ℤ) - 2 * b = m
    · rw [if_pos h1, h1]
    · rw [if_neg h1, smul_zero, smul_zero]
  e_mul_p m := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, Module.End.mul_apply, modelP_vec, modelE_vec, map_add, map_smul,
      modelP_vec, modelP_vec]
    have e1 : (n + 2 * ((a + 1 : ℕ) : ℤ) - 2 * (b : ℤ) = m + 2) ↔
        (n + 2 * (a : ℤ) - 2 * b = m) := by
      push_cast
      constructor <;> intro h <;> linarith
    by_cases h1 : n + 2 * (a : ℤ) - 2 * b = m
    · rw [if_pos h1, if_pos (e1.mpr h1), modelE_vec]
      congr 1
      rcases b with _ | b
      · simp [qNum_zero]
      · rw [if_pos]
        rw [Nat.add_one_sub_one]
        push_cast at h1
        linarith
    · rw [if_neg h1, if_neg (fun h => h1 (e1.mp h)), map_zero, zero_add]
      rcases b with _ | b
      · simp [qNum_zero]
      · rw [if_neg, smul_zero]
        rw [Nat.add_one_sub_one]
        intro h
        apply h1
        push_cast
        linarith
  f_mul_p m := by
    apply pbwSpace_end_ext
    intro b a n
    rw [Module.End.mul_apply, Module.End.mul_apply, modelP_vec, modelF_vec, modelP_vec]
    have e1 : (n + 2 * (a : ℤ) - 2 * ((b + 1 : ℕ) : ℤ) = m - 2) ↔
        (n + 2 * (a : ℤ) - 2 * b = m) := by
      push_cast
      constructor <;> intro h <;> linarith
    by_cases h1 : n + 2 * (a : ℤ) - 2 * b = m
    · rw [if_pos h1, if_pos (e1.mpr h1), modelF_vec]
    · rw [if_neg h1, if_neg (fun h => h1 (e1.mp h)), map_zero]

/-- `E^a ε (0, 0, n) = ε (0, a, n)`. -/
theorem modelE_pow_vec_zero (v : 𝕜) (a : ℕ) (n : ℤ) :
    (modelE v ^ a) (pbwVec 𝕜 0 0 n) = pbwVec 𝕜 0 a n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, modelE_vec]
    simp [qNum_zero]

/-- `F^b ε (0, a, n) = ε (b, a, n)`. -/
theorem modelF_pow_vec (b a : ℕ) (n : ℤ) :
    (modelF 𝕜 ^ b) (pbwVec 𝕜 0 a n) = pbwVec 𝕜 b a n := by
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ', Module.End.mul_apply, ih, modelF_vec]

/-- `1_m ε (0, 0, n)` is `ε (0, 0, n)` if `m = n` and `0` otherwise. -/
theorem modelP_vec_zero (m n : ℤ) :
    modelP 𝕜 m (pbwVec 𝕜 0 0 n) = if n = m then pbwVec 𝕜 0 0 n else 0 := by
  rw [modelP_vec]
  simp

/-- The monomial `F^b E^a 1_n` sends the vector `ε (0, 0, m)` to `ε (b, a, n)` if `m = n` and
to `0` otherwise. -/
theorem model_pbw_vec (v : 𝕜) (b a : ℕ) (n m : ℤ) :
    (modelF 𝕜 ^ b * modelE v ^ a * modelP 𝕜 n) (pbwVec 𝕜 0 0 m) =
      if m = n then pbwVec 𝕜 b a n else 0 := by
  rw [Module.End.mul_apply, Module.End.mul_apply, modelP_vec_zero]
  by_cases h : m = n
  · rw [if_pos h, if_pos h, h, modelE_pow_vec_zero, modelF_pow_vec]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

/-- In an algebra that maps to the regular model, with `e`, `f` and the `p n` going to the
operators of the model, the monomials `f^b e^a p_n` are linearly independent. -/
theorem linearIndependent_pbw_of_model {A : Type*} [Ring A] [Algebra 𝕜 A] (v : 𝕜) {e f : A}
    {p : ℤ → A} (ρ : A →ₐ[𝕜] Module.End 𝕜 (PbwSpace 𝕜)) (hE : ρ e = modelE v)
    (hF : ρ f = modelF 𝕜) (hP : ∀ n : ℤ, ρ (p n) = modelP 𝕜 n) :
    LinearIndependent 𝕜 fun i : ℕ × ℕ × ℤ => f ^ i.1 * e ^ i.2.1 * p i.2.2 := by
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  have h1 := congrArg (fun x : A => (ρ x) (pbwVec 𝕜 0 0 i₀.2.2) i₀) hg
  simp only [map_sum, map_smul, map_mul, map_pow, hE, hF, hP, map_zero, LinearMap.zero_apply,
    Finsupp.zero_apply, LinearMap.sum_apply, LinearMap.smul_apply, model_pbw_vec,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single i₀] at h1
  · simpa using h1
  · intro i _ hi
    by_cases h : i₀.2.2 = i.2.2
    · rw [if_pos h]
      have hne : (i.1, i.2.1, i.2.2) ≠ i₀ := hi
      rw [Finsupp.single_apply, if_neg hne, mul_zero]
    · rw [if_neg h, Finsupp.zero_apply, mul_zero]
  · intro h
    exact absurd hi₀ h

/-- The operator of `E` raises the bound on the exponent of `E` in the support by one. -/
theorem modelE_mem_supported (v : 𝕜) (a : ℕ) {x : PbwSpace 𝕜}
    (hx : x ∈ Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a}) :
    modelE v x ∈ Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a + 1} := by
  have key : Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a} ≤
      (Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a + 1}).comap (modelE v) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨b, a', n⟩, hi, rfl⟩
    have ha' : a' < a := hi
    change modelE v (pbwVec 𝕜 b a' n) ∈
      Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a + 1}
    rw [modelE_vec]
    refine Submodule.add_mem _ (Finsupp.single_mem_supported 𝕜 _ ?_)
      (Submodule.smul_mem _ _ (Finsupp.single_mem_supported 𝕜 _ ?_))
    · exact Nat.succ_lt_succ ha'
    · exact Nat.lt_succ_of_lt ha'
  exact key hx

/-- The leading term of `E^a ε (b, 0, n)` is `ε (b, a, n)`: the difference is a combination of
basis vectors `ε (b', a', n')` with `a' < a`. -/
theorem modelE_pow_vec_sub_mem (v : 𝕜) (a b : ℕ) (n : ℤ) :
    (modelE v ^ a) (pbwVec 𝕜 b 0 n) - pbwVec 𝕜 b a n ∈
      Finsupp.supported 𝕜 𝕜 {i : ℕ × ℕ × ℤ | i.2.1 < a} := by
  induction a with
  | zero =>
    rw [pow_zero, Module.End.one_apply, sub_self]
    exact zero_mem _
  | succ a ih =>
    have h1 : (modelE v ^ (a + 1)) (pbwVec 𝕜 b 0 n) - pbwVec 𝕜 b (a + 1) n =
        modelE v ((modelE v ^ a) (pbwVec 𝕜 b 0 n) - pbwVec 𝕜 b a n) +
          (qNum v b * qNum v (n + 2 * a + 1 - b)) • pbwVec 𝕜 (b - 1) a n := by
      rw [pow_succ', Module.End.mul_apply, map_sub, modelE_vec]
      abel
    rw [h1]
    exact Submodule.add_mem _ (modelE_mem_supported v a ih)
      (Submodule.smul_mem _ _ (Finsupp.single_mem_supported 𝕜 _ (Nat.lt_succ_self a)))

/-- The coefficient of `ε (b, a, n)` in `E^a ε (b, 0, n)` is `1`. -/
theorem modelE_pow_vec_apply_self (v : 𝕜) (a b : ℕ) (n : ℤ) :
    (modelE v ^ a) (pbwVec 𝕜 b 0 n) (b, a, n) = 1 := by
  have h := (Finsupp.mem_supported' 𝕜 _).mp (modelE_pow_vec_sub_mem (𝕜 := 𝕜) v a b n) (b, a, n)
    (fun hlt : a < a => lt_irrefl a hlt)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, sub_eq_zero] at h
  exact h

/-- The monomial `E^a F^b 1_n` sends the vector `ε (0, 0, m)` to `E^a ε (b, 0, n)` if `m = n`
and to `0` otherwise. -/
theorem model_ef_vec (v : 𝕜) (a b : ℕ) (n m : ℤ) :
    (modelE v ^ a * modelF 𝕜 ^ b * modelP 𝕜 n) (pbwVec 𝕜 0 0 m) =
      if m = n then (modelE v ^ a) (pbwVec 𝕜 b 0 n) else 0 := by
  rw [Module.End.mul_apply, Module.End.mul_apply, modelP_vec_zero]
  by_cases h : m = n
  · rw [if_pos h, if_pos h, h, modelF_pow_vec]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

section NonMember

variable {A : Type*} [Ring A] [Algebra 𝕜 A] {v : 𝕜} {e f : A} {p : ℤ → A}

/-- `E F 1_1` sends `ε (0, 0, m)` to `ε (1, 1, 1) + ε (0, 0, 1)` if `m = 1` and to `0`
otherwise. -/
theorem model_e_mul_f_vec (hv : v - v⁻¹ ≠ 0) (m : ℤ) :
    (modelE v * modelF 𝕜 * modelP 𝕜 1) (pbwVec 𝕜 0 0 m) =
      if m = 1 then pbwVec 𝕜 1 1 1 + pbwVec 𝕜 0 0 1 else 0 := by
  rw [Module.End.mul_apply, Module.End.mul_apply, modelP_vec_zero]
  by_cases h : m = 1
  · rw [if_pos h, if_pos h, h, modelF_vec, modelE_vec]
    simp [qNum_one hv]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

/-- In an algebra that maps to the regular model, if a nonzero multiple of `e^a f^b p_n` equals
`e f p_1`, then `n = 1` and `a = b`. -/
theorem eq_of_smul_ef_eq_of_model (hv : v - v⁻¹ ≠ 0) (ρ : A →ₐ[𝕜] Module.End 𝕜 (PbwSpace 𝕜))
    (hE : ρ e = modelE v) (hF : ρ f = modelF 𝕜) (hP : ∀ n : ℤ, ρ (p n) = modelP 𝕜 n) {c : 𝕜}
    (hc : c ≠ 0) {a b : ℕ} {n : ℤ} (h : c • (e ^ a * f ^ b * p n) = e * f * p 1) :
    n = 1 ∧ b = a := by
  have h1 := congrArg (fun x : A => (ρ x) (pbwVec 𝕜 0 0 n) (b, a, n)) h
  simp only [map_smul, map_mul, map_pow, hE, hF, hP, LinearMap.smul_apply, model_ef_vec,
    if_true, Finsupp.smul_apply, modelE_pow_vec_apply_self, smul_eq_mul, mul_one,
    model_e_mul_f_vec hv] at h1
  by_cases hn : n = 1
  · refine ⟨hn, ?_⟩
    rw [if_pos hn, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at h1
    by_contra hba
    have h2 : ¬ ((1 : ℕ), (1 : ℕ), (1 : ℤ)) = (b, a, n) := by
      intro h3
      simp only [Prod.mk.injEq] at h3
      exact hba (h3.1.symm.trans h3.2.1)
    have h3 : ¬ ((0 : ℕ), (0 : ℕ), (1 : ℤ)) = (b, a, n) := by
      intro h3
      simp only [Prod.mk.injEq] at h3
      exact hba (h3.1.symm.trans h3.2.1)
    rw [if_neg h2, if_neg h3, add_zero] at h1
    exact hc h1
  · rw [if_neg hn, Finsupp.zero_apply] at h1
    exact absurd h1 hc

/-- In an algebra that maps to the regular model, no nonzero multiple of `f^b e^a p_n` equals
`e f p_1`. -/
theorem smul_fe_ne_of_model (hv : v - v⁻¹ ≠ 0) (ρ : A →ₐ[𝕜] Module.End 𝕜 (PbwSpace 𝕜))
    (hE : ρ e = modelE v) (hF : ρ f = modelF 𝕜) (hP : ∀ n : ℤ, ρ (p n) = modelP 𝕜 n) (c : 𝕜)
    (a b : ℕ) (n : ℤ) : c • (f ^ b * e ^ a * p n) ≠ e * f * p 1 := by
  intro h
  have h1 := congrArg (fun x : A => (ρ x) (pbwVec 𝕜 0 0 1) (1, 1, 1)) h
  have h2 := congrArg (fun x : A => (ρ x) (pbwVec 𝕜 0 0 1) (0, 0, 1)) h
  simp only [map_smul, map_mul, map_pow, hE, hF, hP, LinearMap.smul_apply, model_pbw_vec,
    if_true, Finsupp.smul_apply, smul_eq_mul, model_e_mul_f_vec hv, Finsupp.add_apply,
    Finsupp.single_apply] at h1 h2
  by_cases hn : (1 : ℤ) = n
  · rw [if_pos hn] at h1 h2
    by_cases hb : b = 1
    · have h3 : ¬ (b, a, n) = ((0 : ℕ), (0 : ℕ), (1 : ℤ)) := by
        intro h3
        simp only [Prod.mk.injEq] at h3
        rw [hb] at h3
        exact one_ne_zero h3.1
      simp [h3] at h2
    · have h3 : ¬ (b, a, n) = ((1 : ℕ), (1 : ℕ), (1 : ℤ)) := by
        intro h3
        simp only [Prod.mk.injEq] at h3
        exact hb h3.1
      simp [h3] at h1
  · rw [if_neg hn] at h1
    simp at h1

end NonMember

/-- Matrices `e`, `f` that raise and lower a weight function `w` on the index set by `2`, with
`e f - f e` the diagonal matrix of the quantum integers `[w i]`, satisfy the relations of quantum
`sl₂` with idempotents, together with the diagonal matrices `v ^ w`, `v ^ (-w)` and the
projections to the weight spaces. -/
theorem idemRel_of_weight {ι : Type*} [Fintype ι] [DecidableEq ι] {v : 𝕜} (hv : v ≠ 0)
    (w : ι → ℤ) (e f : Matrix ι ι 𝕜) (he : ∀ i j, e i j ≠ 0 → w i = w j + 2)
    (hf : ∀ i j, f i j ≠ 0 → w i = w j - 2)
    (hef : e * f - f * e = Matrix.diagonal fun i => qNum v (w i)) :
    IdemRel v e f (Matrix.diagonal fun i => v ^ w i) (Matrix.diagonal fun i => v ^ (-w i))
      (fun n => Matrix.diagonal fun i => if w i = n then 1 else 0) where
  k_mul_k' := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hv)]
  k'_mul_k := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv)]
  k_mul_e := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    by_cases h : e i j = 0
    · rw [h, mul_zero, zero_mul, mul_zero]
    · rw [he i j h, zpow_add₀ hv, zpow_ofNat]
      ring
  k_mul_f := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    by_cases h : f i j = 0
    · rw [h, mul_zero, zero_mul, mul_zero]
    · rw [hf i j h, zpow_sub₀ hv, zpow_ofNat]
      field_simp
  e_mul_f := by
    rw [hef]
    ext i j
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    split_ifs
    · rw [qNum, smul_eq_mul, div_eq_inv_mul]
    · rw [sub_zero, smul_zero]
  p_mul_p n m := by
    rw [Matrix.diagonal_mul_diagonal]
    split_ifs with hnm
    · subst hnm
      congr 1
      funext i
      split_ifs <;> simp
    · rw [← Matrix.diagonal_zero]
      congr 1
      funext i
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hnm
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  k_mul_p n := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  p_mul_k n := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, one_mul, mul_one]
    · rw [zero_mul, mul_zero]
  e_mul_p n := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : e i j = 0
    · rw [h, zero_mul, mul_zero]
    · have hw := he i j h
      by_cases hj : w j = n
      · rw [if_pos hj, if_pos (by omega), mul_one, one_mul]
      · rw [if_neg hj, if_neg (by omega), mul_zero, zero_mul]
  f_mul_p n := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : f i j = 0
    · rw [h, zero_mul, mul_zero]
    · have hw := hf i j h
      by_cases hj : w j = n
      · rw [if_pos hj, if_pos (by omega), mul_one, one_mul]
      · rw [if_neg hj, if_neg (by omega), mul_zero, zero_mul]

/-- The one-dimensional representation of weight `0`: `e` and `f` act by zero, `k` by `1`, and
the idempotent `p 0` by `1`, the other idempotents by zero. -/
theorem idemRel_trivial (v : 𝕜) :
    IdemRel v (0 : 𝕜) 0 1 1 (fun n : ℤ => if n = 0 then 1 else 0) where
  k_mul_k' := by simp
  k'_mul_k := by simp
  k_mul_e := by simp
  k_mul_f := by simp
  e_mul_f := by simp
  p_mul_p n m := by
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · simp [hn, hm]
      · have hnm : n ≠ m := fun h => hm (h ▸ hn)
        simp [hm, hnm]
    · simp [hn]
  k_mul_p n := by
    by_cases hn : n = 0 <;> simp [hn]
  p_mul_k n := by
    by_cases hn : n = 0 <;> simp [hn]
  e_mul_p n := by simp
  f_mul_p n := by simp

/-- The weights `-2`, `0`, `2` of the three-dimensional representation. -/
def threeDimW : Fin 3 → ℤ :=
  ![-2, 0, 2]

/-- The matrix of `E` in the three-dimensional representation, in the basis `x`, `E x`, `E² x`
generated by a vector `x` of lowest weight. -/
def threeDimE (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- The matrix of `F` in the three-dimensional representation. -/
def threeDimF (v : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, v + v⁻¹, 0; 0, 0, v + v⁻¹; 0, 0, 0]

/-- The matrix of the idempotent `1_n` in the three-dimensional representation: the projection
to the weight space of weight `n`. -/
def threeDimP (𝕜 : Type*) [Field 𝕜] (n : ℤ) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.diagonal fun i => if threeDimW i = n then 1 else 0

/-- The three-dimensional representation satisfies the relations of quantum `sl₂` with
idempotents. -/
theorem idemRel_threeDim {v : 𝕜} (hv0 : v ≠ 0) (hv : v - v⁻¹ ≠ 0) :
    IdemRel v (threeDimE 𝕜) (threeDimF v) (Matrix.diagonal fun i => v ^ threeDimW i)
      (Matrix.diagonal fun i => v ^ (-threeDimW i)) (threeDimP 𝕜) := by
  refine idemRel_of_weight hv0 threeDimW (threeDimE 𝕜) (threeDimF v) ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [threeDimE, threeDimW]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [threeDimF, threeDimW]
  · have h2 := qNum_two hv0 hv
    have h2' : qNum v (-2) = -(v + v⁻¹) := by rw [qNum_neg, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeDimE, threeDimF, threeDimW, h2, h2', qNum_zero]

/-- Products of matrices with entries in a subring have entries in that subring. -/
theorem mul_apply_mem {ι : Type*} [Fintype ι] (S : Subring 𝕜) {M N : Matrix ι ι 𝕜}
    (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) (i j : ι) : (M * N) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem S fun l _ => Subring.mul_mem S (hM i l) (hN l j)

/-- Powers of a matrix with entries in a subring have entries in that subring. -/
theorem pow_apply_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Subring 𝕜)
    {M : Matrix ι ι 𝕜} (hM : ∀ i j, M i j ∈ S) (a : ℕ) (i j : ι) : (M ^ a) i j ∈ S := by
  induction a generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem S
    · exact Subring.zero_mem S
  | succ a ih =>
    rw [pow_succ]
    exact mul_apply_mem S ih hM i j

section ThreeDim

variable {U : Type*} [Ring U] [Algebra 𝕜 U] {v : 𝕜} {e f : U} {p : ℤ → U}
  (ρ : U →ₐ[𝕜] Matrix (Fin 3) (Fin 3) 𝕜)

/-- In the three-dimensional representation the elements `c e^a 1_n` and `c f^a 1_n` act by
matrices with entries in any subring that contains `c`, `v` and `v⁻¹`. -/
theorem threeDim_apply_mem (hE : ρ e = threeDimE 𝕜) (hF : ρ f = threeDimF v)
    (hP : ∀ n, ρ (p n) = threeDimP 𝕜 n) (S : Subring 𝕜) (hv : v ∈ S) (hv' : v⁻¹ ∈ S) {c : 𝕜}
    (hc : c ∈ S) (a : ℕ) (n : ℤ) (i j : Fin 3) :
    ρ (c • (e ^ a * p n)) i j ∈ S ∧ ρ (c • (f ^ a * p n)) i j ∈ S := by
  have hE' : ∀ i j, threeDimE 𝕜 i j ∈ S := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [threeDimE]
  have hF' : ∀ i j, threeDimF v i j ∈ S := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [threeDimF, Subring.add_mem S hv hv']
  have hP' : ∀ i j, threeDimP 𝕜 n i j ∈ S := by
    intro i j
    rw [threeDimP, Matrix.diagonal_apply]
    split_ifs
    · exact Subring.one_mem S
    · exact Subring.zero_mem S
    · exact Subring.zero_mem S
  constructor
  · rw [map_smul, map_mul, map_pow, hE, hP, Matrix.smul_apply, smul_eq_mul]
    exact Subring.mul_mem S hc (mul_apply_mem S (pow_apply_mem S hE' a) hP' i j)
  · rw [map_smul, map_mul, map_pow, hF, hP, Matrix.smul_apply, smul_eq_mul]
    exact Subring.mul_mem S hc (mul_apply_mem S (pow_apply_mem S hF' a) hP' i j)

/-- In the three-dimensional representation the divided power `e^(2) 1_{-2}` has the entry
`1 / (v + v⁻¹)`. -/
theorem threeDim_divPow_apply (hv0 : v ≠ 0) (hv : v - v⁻¹ ≠ 0) (hE : ρ e = threeDimE 𝕜)
    (hP : ∀ n, ρ (p n) = threeDimP 𝕜 n) :
    ρ ((qFact v 2)⁻¹ • e ^ 2 * p (-2)) 2 0 = (v + v⁻¹)⁻¹ := by
  rw [map_mul, map_smul, map_pow, hE, hP, qFact_two hv0 hv]
  simp [threeDimE, threeDimP, threeDimW, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

end ThreeDim

end QuantumGroup.IdemSl2
