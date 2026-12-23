import Canon.QuantumGroup.QuantumDeterminant
import Canon.Lemmas.QuantumMatrix.Sorting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Quantum matrices

Lemmas on matrices whose entries satisfy the relations of the quantum matrix algebra
(`QuantumGroup.IsQMatrix`):

* the relations, one by one, and their transport along algebra maps;
* the inversions of a sequence as inversions of its list of values;
* diagonal quantum matrices;
* the product of two quantum matrices with commuting entries is a quantum matrix.
-/

section Relations

/-!
## The relations of a quantum matrix

A matrix `X` with entries in an `R`-algebra is a quantum matrix for the unit `q` when its entries
satisfy the relations of the quantum matrix algebra `M_q(n)`; `QuantumGroup.IsQMatrix q X` states
this.
-/

universe u v w

namespace QuantumGroup

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- The entries of `X` satisfy the relations of the quantum matrix algebra `M_q(n)`: for rows
`i < j` and columns `k < l`,
`X i l * X i k = q • (X i k * X i l)`, `X j k * X i k = q • (X i k * X j k)`,
`X i l * X j k = X j k * X i l` and
`X i k * X j l = X j l * X i k + (q⁻¹ - q) • (X i l * X j k)`. -/
def IsQMatrix (q : Rˣ) (X : Fin n → Fin n → B) : Prop :=
  (∀ i k l, k < l → X i l * X i k = (q : R) • (X i k * X i l)) ∧
  (∀ i j k, i < j → X j k * X i k = (q : R) • (X i k * X j k)) ∧
  (∀ i j k l, i < j → k < l → X i l * X j k = X j k * X i l) ∧
  (∀ i j k l, i < j → k < l →
    X i k * X j l = X j l * X i k + ((↑q⁻¹ : R) - q) • (X i l * X j k))

namespace IsQMatrix

variable {q : Rˣ} {X : Fin n → Fin n → B}

/-- Two entries of a row. -/
theorem row (h : IsQMatrix q X) (i : Fin n) {k l : Fin n} (hkl : k < l) :
    X i l * X i k = (q : R) • (X i k * X i l) :=
  h.1 i k l hkl

/-- Two entries of a column. -/
theorem col (h : IsQMatrix q X) {i j : Fin n} (hij : i < j) (k : Fin n) :
    X j k * X i k = (q : R) • (X i k * X j k) :=
  h.2.1 i j k hij

/-- The antidiagonal entries of a `2 × 2` minor commute. -/
theorem anti (h : IsQMatrix q X) {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    X i l * X j k = X j k * X i l :=
  h.2.2.1 i j k l hij hkl

/-- The diagonal entries of a `2 × 2` minor. -/
theorem diag (h : IsQMatrix q X) {i j k l : Fin n} (hij : i < j) (hkl : k < l) :
    X i k * X j l = X j l * X i k + ((↑q⁻¹ : R) - q) • (X i l * X j k) :=
  h.2.2.2 i j k l hij hkl

end IsQMatrix

section Map

variable {C : Type w} [Ring C] [Algebra R C] {q : Rˣ} {X : Fin n → Fin n → B}

/-- The image of a quantum matrix under an algebra homomorphism is a quantum matrix. -/
theorem IsQMatrix.map (h : IsQMatrix q X) (f : B →ₐ[R] C) : IsQMatrix q fun i j => f (X i j) :=
  ⟨fun i k l hkl => by rw [← map_mul, h.row i hkl, map_smul, map_mul],
    fun i j k hij => by rw [← map_mul, h.col hij k, map_smul, map_mul],
    fun i j k l hij hkl => by rw [← map_mul, h.anti hij hkl, map_mul],
    fun i j k l hij hkl => by rw [← map_mul, h.diag hij hkl, map_add, map_smul, map_mul, map_mul]⟩

end Map

end QuantumGroup

end Relations

section Inversions

/-!
## Inversions of a sequence and of its list of values

The number of inversions `QuantumGroup.inversions C` of a sequence `C : Fin n → Fin n`, a count of
pairs of positions, agrees with the recursive count `QuantumGroup.listInversions` on the list of
its values.
-/

namespace QuantumGroup

open Finset

variable {α : Type*}

/-- The entries of `List.ofFn D` with a property are counted by the positions with it. -/
theorem countP_ofFn (p : α → Bool) : ∀ {m : ℕ} (D : Fin m → α),
    (List.ofFn D).countP p = (univ.filter fun j => p (D j)).card
  | 0, D => by simp
  | m + 1, D => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p fun i => D i.succ, Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_succ, add_comm]

variable [LinearOrder α]

/-- The inversions of the list of values of a sequence are the pairs of positions `i < j` with
`C j < C i`. -/
theorem listInversions_ofFn : ∀ {m : ℕ} (C : Fin m → α),
    listInversions (List.ofFn C) =
      (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ C p.2 < C p.1).card
  | 0, C => by simp
  | m + 1, C => by
    rw [List.ofFn_succ, listInversions_cons, countP_ofFn, listInversions_ofFn fun i => C i.succ]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, decide_eq_true_eq]
    simp [Fin.succ_lt_succ_iff, Fin.succ_pos]

/-- The two counts of inversions of a sequence `Fin n → Fin n` agree. -/
theorem listInversions_ofFn_eq_inversions {n : ℕ} (C : Fin n → Fin n) :
    listInversions (List.ofFn C) = inversions C :=
  listInversions_ofFn C

end QuantumGroup

end Inversions

section Diagonal

/-!
## Diagonal quantum matrices

A diagonal matrix with commuting diagonal entries `d i` is a quantum matrix for every `q`, and its
quantum determinant is the ordered product of the `d i`. In particular the identity matrix
satisfies the defining relations of `O_q(SL_n)`, and so does every diagonal matrix whose entries
commute and have product `1`: these are the points of the diagonal torus of the quantum group.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- The identity permutation has no inversions. -/
theorem inversions_id : inversions (id : Fin n → Fin n) = 0 := by
  rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨h1, h2⟩
  exact lt_asymm h1 h2

/-- A diagonal matrix with commuting entries is a quantum matrix. -/
theorem isQMatrix_diagonal (q : Rˣ) (d : Fin n → B) (hd : ∀ i j, d i * d j = d j * d i) :
    IsQMatrix q fun i j => if i = j then d i else 0 := by
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · by_cases h : i = k
    · subst h
      simp [hkl.ne]
    · simp [h]
  · by_cases h : i = k
    · subst h
      simp [hij.ne']
    · simp [h]
  · by_cases h : i = l
    · subst h
      have : j ≠ k := fun h' => lt_asymm hij (h' ▸ hkl)
      simp [this]
    · simp [h]
  · have h0 : (if i = l then d i else 0) * (if j = k then d j else 0) = 0 := by
      by_cases h : i = l
      · subst h
        have : j ≠ k := fun h' => lt_asymm hij (h' ▸ hkl)
        simp [this]
      · simp [h]
    rw [h0, smul_zero, add_zero]
    by_cases h : i = k
    · by_cases h' : j = l
      · simp [h, h', hd]
      · simp [h']
    · simp [h]

/-- The quantum determinant of a diagonal matrix is the ordered product of its diagonal. -/
theorem qdet_diagonal (q : Rˣ) (d : Fin n → B) :
    qdet q (fun i j => if i = j then d i else 0) = (List.ofFn d).prod := by
  unfold qdet
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [inversions_id]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      exact hσ (Equiv.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    rw [List.prod_eq_zero, smul_zero]
    rw [List.mem_ofFn]
    exact ⟨i, by simp [hi]⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

end QuantumGroup

end Diagonal

section Product

/-!
## The product of two quantum matrices

If `X` and `Y` are quantum matrices with entries in `R`-algebras `B₁` and `B₂`, then the matrix
`Z i j = ∑ k, X i k ⊗ₜ Y k j` with entries in `B₁ ⊗[R] B₂` is a quantum matrix
(`QuantumGroup.IsQMatrix.tmul`). This is what makes the matrix comultiplication of the quantum
matrix algebra an algebra homomorphism.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ} {B₁ B₂ : Type*} [Ring B₁] [Algebra R B₁] [Ring B₂]
  [Algebra R B₂]

/-- The product of two entries of `Z i j = ∑ k, X i k ⊗ₜ Y k j`, with the double sum split into
its diagonal and the pairs `a < b`. -/
theorem tmulMatrix_mul (X : Fin n → Fin n → B₁) (Y : Fin n → Fin n → B₂) (i j k l : Fin n) :
    (∑ a, X i a ⊗ₜ[R] Y a j) * (∑ b, X k b ⊗ₜ[R] Y b l) =
      ∑ a, (X i a * X k a) ⊗ₜ[R] (Y a j * Y a l) +
        ∑ a, ∑ b, if a < b then
          (X i a * X k b) ⊗ₜ[R] (Y a j * Y b l) + (X i b * X k a) ⊗ₜ[R] (Y b j * Y a l) else 0 := by
  rw [Finset.sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  exact sum_sum_eq_diag_add_lt fun a b => (X i a * X k b) ⊗ₜ[R] (Y a j * Y b l)

variable {q : Rˣ} {X : Fin n → Fin n → B₁} {Y : Fin n → Fin n → B₂}

theorem IsQMatrix.tmul_row (hX : IsQMatrix q X) (hY : IsQMatrix q Y) (i : Fin n) {k l : Fin n}
    (hkl : k < l) :
    (∑ a, X i a ⊗ₜ[R] Y a l) * (∑ b, X i b ⊗ₜ[R] Y b k) =
      (q : R) • ((∑ a, X i a ⊗ₜ[R] Y a k) * (∑ b, X i b ⊗ₜ[R] Y b l)) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  rw [tmulMatrix_mul, tmulMatrix_mul, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hY.row a hkl, TensorProduct.tmul_smul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rw [hX.row i hab, hY.diag hab hkl, ← hY.anti hab hkl]
      simp only [TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_smul]
      match_scalars <;> grind
    · simp

theorem IsQMatrix.tmul_col (hX : IsQMatrix q X) (hY : IsQMatrix q Y) {i j : Fin n} (hij : i < j)
    (k : Fin n) :
    (∑ a, X j a ⊗ₜ[R] Y a k) * (∑ b, X i b ⊗ₜ[R] Y b k) =
      (q : R) • ((∑ a, X i a ⊗ₜ[R] Y a k) * (∑ b, X j b ⊗ₜ[R] Y b k)) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  rw [tmulMatrix_mul, tmulMatrix_mul, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hX.col hij a, TensorProduct.smul_tmul']
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have hQ : X j a * X i b = X i b * X j a := (hX.anti hij hab).symm
      have hP : X j b * X i a = X i a * X j b - ((↑q⁻¹ : R) - q) • (X i b * X j a) :=
        eq_sub_of_add_eq (hX.diag hij hab).symm
      rw [hQ, hP, hY.col hab k]
      simp only [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_add, smul_sub, smul_smul]
      match_scalars <;> grind
    · simp

theorem IsQMatrix.tmul_anti (hX : IsQMatrix q X) (hY : IsQMatrix q Y) {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) :
    (∑ a, X i a ⊗ₜ[R] Y a l) * (∑ b, X j b ⊗ₜ[R] Y b k) =
      (∑ a, X j a ⊗ₜ[R] Y a k) * (∑ b, X i b ⊗ₜ[R] Y b l) := by
  rw [tmulMatrix_mul, tmulMatrix_mul]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [hX.col hij a, hY.row a hkl, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have hQ : X j a * X i b = X i b * X j a := (hX.anti hij hab).symm
      have hP : X j b * X i a = X i a * X j b - ((↑q⁻¹ : R) - q) • (X i b * X j a) :=
        eq_sub_of_add_eq (hX.diag hij hab).symm
      have hU : Y b k * Y a l = Y a l * Y b k := (hY.anti hab hkl).symm
      rw [hQ, hP, hU, hY.diag hab hkl]
      simp only [TensorProduct.tmul_add, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul]
      abel
    · rfl

theorem IsQMatrix.tmul_diag (hX : IsQMatrix q X) (hY : IsQMatrix q Y) {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) :
    (∑ a, X i a ⊗ₜ[R] Y a k) * (∑ b, X j b ⊗ₜ[R] Y b l) =
      (∑ a, X j a ⊗ₜ[R] Y a l) * (∑ b, X i b ⊗ₜ[R] Y b k) +
        ((↑q⁻¹ : R) - q) • ((∑ a, X i a ⊗ₜ[R] Y a l) * (∑ b, X j b ⊗ₜ[R] Y b k)) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  have hd : ∀ a, (X i a * X j a) ⊗ₜ[R] (Y a k * Y a l) =
      (X j a * X i a) ⊗ₜ[R] (Y a l * Y a k) +
        ((↑q⁻¹ : R) - q) • (X i a * X j a) ⊗ₜ[R] (Y a l * Y a k) := by
    intro a
    rw [hX.col hij a, hY.row a hkl]
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    match_scalars
    grind
  have ho : ∀ a b, (if a < b then
        (X i a * X j b) ⊗ₜ[R] (Y a k * Y b l) + (X i b * X j a) ⊗ₜ[R] (Y b k * Y a l) else 0) =
      (if a < b then
        (X j a * X i b) ⊗ₜ[R] (Y a l * Y b k) + (X j b * X i a) ⊗ₜ[R] (Y b l * Y a k) else 0) +
      ((↑q⁻¹ : R) - q) • (if a < b then
        (X i a * X j b) ⊗ₜ[R] (Y a l * Y b k) + (X i b * X j a) ⊗ₜ[R] (Y b l * Y a k) else 0) := by
    intro a b
    split_ifs with hab
    · have hQ : X j a * X i b = X i b * X j a := (hX.anti hij hab).symm
      have hP : X j b * X i a = X i a * X j b - ((↑q⁻¹ : R) - q) • (X i b * X j a) :=
        eq_sub_of_add_eq (hX.diag hij hab).symm
      have hU : Y b k * Y a l = Y a l * Y b k := (hY.anti hab hkl).symm
      rw [hQ, hP, hU, hY.diag hab hkl]
      simp only [TensorProduct.tmul_add, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add]
      abel
    · simp
  rw [tmulMatrix_mul, tmulMatrix_mul, tmulMatrix_mul]
  simp only [hd, ho, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

/-- The product `Z i j = ∑ k, X i k ⊗ₜ Y k j` of two quantum matrices, with entries in the tensor
product of the two algebras, is a quantum matrix. -/
theorem IsQMatrix.tmul (hX : IsQMatrix q X) (hY : IsQMatrix q Y) :
    IsQMatrix q fun i j => ∑ k, X i k ⊗ₜ[R] Y k j :=
  ⟨fun i _ _ hkl => hX.tmul_row hY i hkl, fun _ _ k hij => hX.tmul_col hY hij k,
    fun _ _ _ _ hij hkl => hX.tmul_anti hY hij hkl, fun _ _ _ _ hij hkl => hX.tmul_diag hY hij hkl⟩

end QuantumGroup

end Product
