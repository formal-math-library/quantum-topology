/-
The vector representation of quantum `SL_n` as a representation of the coordinate ring, and the
relation between the two coproduct orders that it satisfies.
-/
import Canon.Lemmas.QuantumMatrix.Basic
import Canon.QuantumGroup.OqSL
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Diagonal
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The vector representation of `O_q(SL_n)` and the relation `𝐱 L = R 𝐱`

The matrix coefficients of the vector representation of the quantum group give an algebra
homomorphism `Φ` from the coordinate ring `O_q(SL_n)` to the `n × n` matrices
(`QuantumGroup.OqSL.rRep`): the generator `x k k` goes to `c` times the diagonal matrix with
`q` in position `k` and `1` elsewhere, `x k l` with `k < l` goes to `c (q - q⁻¹)` times the
matrix unit `E l k`, and `x k l` with `k > l` goes to `0`; here `c ^ n * q = 1`. It is the
evaluation of the R-matrix on one tensor factor.

* `QuantumGroup.isQMatrix_rMat`, `QuantumGroup.qdet_rMat`: these matrices satisfy the relations
  of `O_q(SL_n)`.
* `QuantumGroup.OqSL.rtt`: for every `a`, `𝐱 · L(a) = R(a) · 𝐱`, where `𝐱` is the matrix of
  generators, `L(a) = ∑ a₁ ⊗ Φ a₂` and `R(a) = ∑ Φ a₁ ⊗ a₂`, both read as matrices with entries
  in `O_q(SL_n)`. This is the relation that makes `x ⊗ v ↦ ∑ Φ(x₁) v ⊗ x₀` a map of comodules.
* `QuantumGroup.OqSL.rRep_apply_of_lt`, `QuantumGroup.OqSL.rChar`: the matrices `Φ a` are lower
  triangular, so their diagonal entries are characters of `O_q(SL_n)`.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The diagonal matrix with entry `q` in position `k` and `1` elsewhere. -/
def rDiag (q : Rˣ) (k : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i => if i = k then (q : R) else 1

/-- The matrix coefficients of the vector representation of the quantum group on `Rⁿ`, read
as a matrix of matrices: `rMat q c k k` is `c` times the diagonal matrix with `q` in position
`k`, `rMat q c k l` is `c (q - q⁻¹)` times the matrix unit `E l k` for `k < l`, and
`rMat q c k l = 0` for `k > l`. -/
def rMat (q : Rˣ) (c : R) (k l : Fin n) : Matrix (Fin n) (Fin n) R :=
  if k = l then c • rDiag q k
  else if k < l then (c * ((q : R) - (↑q⁻¹ : R))) • Matrix.single l k 1
  else 0

variable {q : Rˣ} {c : R}

theorem rMat_self (k : Fin n) : rMat q c k k = c • rDiag q k := by
  rw [rMat, if_pos rfl]

theorem rMat_of_lt {k l : Fin n} (h : k < l) :
    rMat q c k l = (c * ((q : R) - (↑q⁻¹ : R))) • Matrix.single l k 1 := by
  rw [rMat, if_neg h.ne, if_pos h]

theorem rMat_of_gt {k l : Fin n} (h : l < k) : rMat q c k l = 0 := by
  rw [rMat, if_neg h.ne', if_neg h.not_gt]

theorem rDiag_mul_single (k a b : Fin n) :
    rDiag q k * Matrix.single a b (1 : R) =
      (if a = k then (q : R) else 1) • Matrix.single a b 1 := by
  ext i j
  rw [rDiag, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

theorem single_mul_rDiag (k a b : Fin n) :
    Matrix.single a b (1 : R) * rDiag q k =
      (if b = k then (q : R) else 1) • Matrix.single a b 1 := by
  ext i j
  rw [rDiag, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.single_apply]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

theorem single_mul_single_ne {a b b' d : Fin n} (h : b ≠ b') :
    Matrix.single a b (1 : R) * Matrix.single b' d (1 : R) = 0 :=
  Matrix.single_mul_single_of_ne (h := h) ..

theorem rDiag_comm (k l : Fin n) : rDiag q k * rDiag q l = rDiag q l * rDiag q k := by
  simp [rDiag, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The matrices `rMat q c k l` form a quantum matrix with entries in the matrix algebra. -/
theorem isQMatrix_rMat (q : Rˣ) (c : R) :
    IsQMatrix q (rMat q c : Fin n → Fin n → Matrix (Fin n) (Fin n) R) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
    fun i j k l hij hkl => ?_⟩
  · rcases lt_trichotomy i k with h | rfl | h
    · rw [rMat_of_lt (h.trans hkl), rMat_of_lt h]
      simp only [smul_mul_assoc, mul_smul_comm, single_mul_single_ne h.ne,
        single_mul_single_ne (h.trans hkl).ne, smul_zero]
    · rw [rMat_of_lt hkl, rMat_self]
      simp only [smul_mul_assoc, mul_smul_comm, single_mul_rDiag, rDiag_mul_single, if_pos,
        if_neg hkl.ne', smul_smul]
      congr 1
      ring
    · rw [rMat_of_gt h]
      simp
  · rcases lt_trichotomy j k with h | rfl | h
    · rw [rMat_of_lt h, rMat_of_lt (hij.trans h)]
      simp only [smul_mul_assoc, mul_smul_comm, single_mul_single_ne h.ne,
        single_mul_single_ne (hij.trans h).ne, smul_zero]
    · rw [rMat_of_lt hij, rMat_self]
      simp only [smul_mul_assoc, mul_smul_comm, single_mul_rDiag, rDiag_mul_single, if_pos,
        if_neg hij.ne, smul_smul]
      congr 1
      ring
    · rw [rMat_of_gt h]
      simp
  · rcases lt_trichotomy j k with h | rfl | h
    · rw [rMat_of_lt ((hij.trans h).trans hkl), rMat_of_lt h]
      simp only [smul_mul_assoc, mul_smul_comm,
        single_mul_single_ne (hij.trans h).ne,
        single_mul_single_ne (h.trans hkl).ne, smul_zero]
    · rw [rMat_of_lt (hij.trans hkl), rMat_self]
      simp only [smul_mul_assoc, mul_smul_comm, single_mul_rDiag, rDiag_mul_single,
        if_neg hij.ne, if_neg hkl.ne', smul_smul]
      congr 1
      ring
    · rw [rMat_of_gt h]
      simp
  · rcases lt_trichotomy j l with hjl | rfl | hjl
    · rw [rMat_of_lt hjl, rMat_of_lt (hij.trans hjl)]
      rcases lt_trichotomy i k with hik | rfl | hik
      · rw [rMat_of_lt hik]
        rcases lt_trichotomy j k with hjk | rfl | hjk
        · rw [rMat_of_lt hjk]
          simp only [smul_mul_assoc, mul_smul_comm,
            single_mul_single_ne (hij.trans hjl).ne,
            single_mul_single_ne hjk.ne,
            single_mul_single_ne hik.ne, smul_zero, add_zero]
        · rw [rMat_self]
          simp only [smul_mul_assoc, mul_smul_comm,
            single_mul_single_ne (hij.trans hjl).ne,
            Matrix.single_mul_single_same, single_mul_rDiag, if_neg hij.ne, smul_zero, smul_smul,
            mul_one, one_smul]
          have e : c * ((q : R) - (↑q⁻¹ : R)) * (c * ((q : R) - (↑q⁻¹ : R))) +
              ((↑q⁻¹ : R) - q) * (c * (c * ((q : R) - (↑q⁻¹ : R)))) = 0 := by ring
          rw [← add_smul, e, zero_smul]
        · rw [rMat_of_gt hjk]
          simp only [smul_mul_assoc, mul_smul_comm,
            single_mul_single_ne (hij.trans hjl).ne,
            single_mul_single_ne hjk.ne', smul_zero, mul_zero, add_zero]
      · rw [rMat_self, rMat_of_gt hij]
        simp only [smul_mul_assoc, mul_smul_comm, single_mul_rDiag, rDiag_mul_single,
          if_neg (hij.trans hjl).ne', if_neg hij.ne', smul_smul, mul_zero, smul_zero, add_zero]
        congr 1
        ring
      · rw [rMat_of_gt hik, rMat_of_gt (hik.trans hij)]
        simp
    · rw [rMat_self, rMat_of_gt hkl]
      rcases lt_trichotomy i k with hik | rfl | hik
      · rw [rMat_of_lt hik]
        simp only [smul_mul_assoc, mul_smul_comm, single_mul_rDiag, rDiag_mul_single,
          if_neg hij.ne, if_neg hkl.ne, smul_smul, mul_zero, smul_zero, add_zero]
        congr 1
        ring
      · rw [rMat_self]
        simp only [smul_mul_assoc, mul_smul_comm, rDiag_comm i j, mul_zero, smul_zero, add_zero,
          smul_smul]
      · rw [rMat_of_gt hik]
        simp
    · rw [rMat_of_gt hjl, rMat_of_gt (hkl.trans hjl)]
      simp

/-- A permutation of `Fin n` that moves no element up is the identity. -/
theorem perm_eq_one_of_forall_le (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≤ i) : σ = 1 := by
  have key : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m → σ i = i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases (h i).lt_or_eq with hlt | heq
      · have h1 : σ (σ i) = σ i := ih (σ i : ℕ) (by rw [← hi]; exact hlt) (σ i) rfl
        exact absurd (σ.injective h1) hlt.ne
      · exact heq
  exact Equiv.ext fun i => key i i rfl

/-- The quantum determinant of the matrix `rMat q c` is `c ^ n * q`. -/
theorem qdet_rMat (q : Rˣ) (c : R) :
    qdet q (rMat q c : Fin n → Fin n → Matrix (Fin n) (Fin n) R) =
      (c ^ n * (q : R)) • (1 : Matrix (Fin n) (Fin n) R) := by
  unfold qdet
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Equiv.Perm.coe_one, inversions_id, pow_zero, one_smul]
    have e : (List.ofFn fun i : Fin n => rMat q c (id i) i) =
        List.map (Matrix.diagonalRingHom (Fin n) R)
          (List.ofFn fun i : Fin n => fun j : Fin n => c * if j = i then (q : R) else 1) := by
      rw [List.map_ofFn]
      congr 1
      funext i
      rw [id, rMat_self, rDiag, Function.comp_apply, Matrix.diagonalRingHom_apply,
        ← Matrix.diagonal_smul]
      rfl
    rw [e, ← map_list_prod, List.prod_ofFn, Matrix.diagonalRingHom_apply, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul]
    congr 1
    funext j
    rw [Finset.prod_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
    simp
  · intro σ _ hσ
    have h1 : ∃ i, i < σ i := by
      by_contra hcon
      exact hσ (perm_eq_one_of_forall_le σ fun i => not_lt.1 fun hi => hcon ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := h1
    rw [List.prod_eq_zero, smul_zero]
    rw [List.mem_ofFn]
    exact ⟨i, rMat_of_gt hi⟩
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrices `rMat q c k l` satisfy the defining relations of `O_q(SL_n)` when
`c ^ n * q = 1`. -/
theorem rel_rMat (q : Rˣ) {c : R} (hc : c ^ n * (q : R) = 1)
    ⦃a b : Matrix (Fin n) (Fin n) R⦄ (h : Rel q (rMat q c) a b) : a = b :=
  rel_iff.2 ⟨isQMatrix_rMat q c, by rw [qdet_rMat, hc, one_smul]⟩ h

/-- The entries of the matrices `rMat q c s r`. -/
theorem rMat_apply (q : Rˣ) (c : R) (s r i j : Fin n) :
    rMat q c s r i j =
      (if s = r ∧ i = j then c * (if j = r then (q : R) else 1) else 0) +
        (if (s = j ∧ i = r) ∧ j < r then c * ((q : R) - (↑q⁻¹ : R)) else 0) := by
  rcases lt_trichotomy s r with h | rfl | h
  · have e1 : ¬ (s = r ∧ i = j) := fun hh => h.ne hh.1
    rw [rMat_of_lt h, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, if_neg e1, zero_add]
    by_cases h1 : r = i ∧ s = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨⟨rfl, rfl⟩, h⟩, mul_one]
    · have e2 : ¬ ((s = j ∧ i = r) ∧ j < r) := fun hh => h1 ⟨hh.1.2.symm, hh.1.1⟩
      rw [if_neg h1, mul_zero, if_neg e2]
  · have e2 : ¬ ((s = j ∧ i = s) ∧ j < s) := fun hh => hh.2.ne hh.1.1.symm
    rw [rMat_self, Matrix.smul_apply, rDiag, Matrix.diagonal_apply, smul_eq_mul, if_neg e2,
      add_zero]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos (⟨rfl, rfl⟩ : s = s ∧ i = i)]
    · have e1 : ¬ (s = s ∧ i = j) := fun hh => hij hh.2
      rw [if_neg hij, mul_zero, if_neg e1]
  · have e1 : ¬ (s = r ∧ i = j) := fun hh => h.ne' hh.1
    have e2 : ¬ ((s = j ∧ i = r) ∧ j < r) := fun hh => lt_asymm h (hh.1.1 ▸ hh.2)
    rw [rMat_of_gt h, Matrix.zero_apply, if_neg e1, if_neg e2, add_zero]

namespace OqSL

/-- The vector representation of the quantum group, as an algebra homomorphism from
`O_q(SL_n)` to the matrix algebra: it sends `x k l` to `rMat q c k l`, where `c ^ n * q = 1`. -/
noncomputable def rRep (q : Rˣ) {c : R} (hc : c ^ n * (q : R) = 1) :
    (OqSL R q n).1 →ₐ[R] Matrix (Fin n) (Fin n) R :=
  lift (rMat q c) (rel_rMat q hc)

@[simp]
theorem rRep_x (q : Rˣ) {c : R} (hc : c ^ n * (q : R) = 1) (k l : Fin n) :
    rRep q hc (x k l) = rMat q c k l :=
  lift_x _ _ k l

variable (q : Rˣ) {c : R} (hc : c ^ n * (q : R) = 1)

/-- The algebra homomorphism `a ↦ ∑ a₁ ⊗ Φ a₂` from `O_q(SL_n)` to matrices with entries in
`O_q(SL_n)`, where `Φ` is the vector representation `rRep`. -/
noncomputable def lHom : (OqSL R q n).1 →ₐ[R] Matrix (Fin n) (Fin n) (OqSL R q n).1 :=
  (matrixEquivTensor (Fin n) R (OqSL R q n).1).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id R (OqSL R q n).1) (rRep q hc)).comp
      (Bialgebra.comulAlgHom R (OqSL R q n).1))

/-- The algebra homomorphism `a ↦ ∑ Φ a₁ ⊗ a₂` from `O_q(SL_n)` to matrices with entries in
`O_q(SL_n)`, where `Φ` is the vector representation `rRep`. -/
noncomputable def rHom : (OqSL R q n).1 →ₐ[R] Matrix (Fin n) (Fin n) (OqSL R q n).1 :=
  (matrixEquivTensor (Fin n) R (OqSL R q n).1).symm.toAlgHom.comp
    ((Algebra.TensorProduct.comm R (Matrix (Fin n) (Fin n) R) (OqSL R q n).1).toAlgHom.comp
      ((Algebra.TensorProduct.map (rRep q hc) (AlgHom.id R (OqSL R q n).1)).comp
        (Bialgebra.comulAlgHom R (OqSL R q n).1)))

theorem lHom_x (p r : Fin n) :
    lHom q hc (x p r) = ∑ s, (x p s : (OqSL R q n).1) • (rMat q c s r).map (algebraMap R _) := by
  simp [lHom, coalgebra_comul_x]

theorem rHom_x (p r : Fin n) :
    rHom q hc (x p r) = ∑ s, (x s r : (OqSL R q n).1) • (rMat q c p s).map (algebraMap R _) := by
  simp [rHom, coalgebra_comul_x]


theorem sum_mul_algebraMap_ite {A : Type*} [Ring A] [Algebra R A] (f : Fin n → A) (s₀ : Fin n)
    (a : R) : ∑ s, f s * algebraMap R A (if s = s₀ then a else 0) = a • f s₀ := by
  rw [Finset.sum_eq_single s₀]
  · rw [if_pos rfl, Algebra.smul_def, Algebra.commutes]
  · intro s _ hs
    rw [if_neg hs, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lHom_x_apply (p r i j : Fin n) :
    lHom q hc (x p r) i j =
      (if i = j then (c * (if j = r then (q : R) else 1)) • (x p r : (OqSL R q n).1) else 0) +
        (if i = r ∧ j < r then (c * ((q : R) - (↑q⁻¹ : R))) • (x p j : (OqSL R q n).1) else 0) := by
  rw [lHom_x, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have e : ¬ (i = r ∧ i < r) := fun hh => hh.2.ne hh.1
    rw [if_pos rfl, if_neg e, add_zero, ← sum_mul_algebraMap_ite]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : ¬ ((s = i ∧ i = r) ∧ i < r) := fun hh => hh.2.ne hh.1.2
    rw [rMat_apply, if_neg e2, add_zero]
    congr 2
    by_cases hs : s = r
    · rw [if_pos hs, if_pos ⟨hs, rfl⟩]
    · rw [if_neg hs, if_neg (fun hh => hs hh.1)]
  · rw [if_neg hij, zero_add]
    by_cases h : i = r ∧ j < r
    · rw [if_pos h, ← sum_mul_algebraMap_ite]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e1 : ¬ (s = r ∧ i = j) := fun hh => hij hh.2
      rw [rMat_apply, if_neg e1, zero_add]
      congr 2
      by_cases hs : s = j
      · rw [if_pos hs, if_pos ⟨⟨hs, h.1⟩, h.2⟩]
      · rw [if_neg hs, if_neg (fun hh => hs hh.1.1)]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s _
      have e1 : ¬ (s = r ∧ i = j) := fun hh => hij hh.2
      have e2 : ¬ ((s = j ∧ i = r) ∧ j < r) := fun hh => h ⟨hh.1.2, hh.2⟩
      rw [rMat_apply, if_neg e1, if_neg e2, add_zero, map_zero, mul_zero]

theorem rHom_x_apply (p r m i : Fin n) :
    rHom q hc (x p r) m i =
      (if m = i then (c * (if i = p then (q : R) else 1)) • (x p r : (OqSL R q n).1) else 0) +
        (if i = p ∧ p < m then (c * ((q : R) - (↑q⁻¹ : R))) • (x m r : (OqSL R q n).1) else 0) := by
  rw [rHom_x, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases hij : m = i
  · subst hij
    have e : ¬ (m = p ∧ p < m) := fun hh => hh.2.ne hh.1.symm
    rw [if_pos rfl, if_neg e, add_zero,
      ← sum_mul_algebraMap_ite (fun s => (x s r : (OqSL R q n).1))]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : ¬ ((p = m ∧ m = s) ∧ m < s) := fun hh => hh.2.ne hh.1.2
    rw [rMat_apply, if_neg e2, add_zero]
    congr 2
    by_cases hs : s = p
    · subst hs
      rw [if_pos rfl, if_pos (⟨rfl, rfl⟩ : s = s ∧ m = m)]
    · rw [if_neg hs, if_neg (fun hh => hs hh.1.symm)]
  · rw [if_neg hij, zero_add]
    by_cases h : i = p ∧ p < m
    · rw [if_pos h, ← sum_mul_algebraMap_ite (fun s => (x s r : (OqSL R q n).1))]
      refine Finset.sum_congr rfl fun s _ => ?_
      have e1 : ¬ (p = s ∧ m = i) := fun hh => hij hh.2
      rw [rMat_apply, if_neg e1, zero_add]
      congr 2
      by_cases hs : s = m
      · subst hs
        rw [if_pos rfl, if_pos ⟨⟨h.1.symm, rfl⟩, h.1 ▸ h.2⟩]
      · rw [if_neg hs, if_neg (fun hh => hs hh.1.2.symm)]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s _
      have e1 : ¬ (p = s ∧ m = i) := fun hh => hij hh.2
      have e2 : ¬ ((p = i ∧ m = s) ∧ i < s) := fun hh => h ⟨hh.1.1.symm, hh.1.1 ▸ hh.1.2 ▸ hh.2⟩
      rw [rMat_apply, if_neg e1, if_neg e2, add_zero, map_zero, mul_zero]


theorem of_x_mul_lHom_x_apply (p r m j : Fin n) :
    (Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * lHom q hc (x p r)) m j =
      (c * (if j = r then (q : R) else 1)) • ((x m j : (OqSL R q n).1) * x p r) +
        (if j < r then (c * ((q : R) - (↑q⁻¹ : R))) • ((x m r : (OqSL R q n).1) * x p j)
          else 0) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, lHom_x_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_smul_comm]
    · intro i _ hi
      rw [if_neg hi, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hjr : j < r
    · rw [if_pos hjr, Finset.sum_eq_single r]
      · rw [if_pos ⟨rfl, hjr⟩, mul_smul_comm]
      · intro i _ hi
        rw [if_neg (fun hh => hi hh.1), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hjr]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun hh => hjr hh.2), mul_zero]

theorem rHom_x_mul_of_x_apply (p r m j : Fin n) :
    (rHom q hc (x p r) * Matrix.of (x : Fin n → Fin n → (OqSL R q n).1)) m j =
      (c * (if m = p then (q : R) else 1)) • ((x p r : (OqSL R q n).1) * x m j) +
        (if p < m then (c * ((q : R) - (↑q⁻¹ : R))) • ((x m r : (OqSL R q n).1) * x p j)
          else 0) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, rHom_x_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, smul_mul_assoc]
    · intro i _ hi
      rw [if_neg (fun hh => hi hh.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hpm : p < m
    · rw [if_pos hpm, Finset.sum_eq_single p]
      · rw [if_pos ⟨rfl, hpm⟩, smul_mul_assoc]
      · intro i _ hi
        rw [if_neg (fun hh => hi hh.1), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hpm]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun hh => hpm hh.2), zero_mul]

/-- The relation `𝐱 · L(a) = R(a) · 𝐱` on the generators. -/
theorem rtt_x (p r : Fin n) :
    Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * lHom q hc (x p r) =
      rHom q hc (x p r) * Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) := by
  have hX := isQMatrix_x (R := R) (q := q) (n := n)
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  ext m j
  rw [of_x_mul_lHom_x_apply, rHom_x_mul_of_x_apply]
  rcases lt_trichotomy m p with hmp | rfl | hmp <;> rcases lt_trichotomy j r with hjr | rfl | hjr
  · -- m < p, j < r
    rw [if_neg hjr.ne, if_neg hmp.ne, if_pos hjr, if_neg hmp.not_gt, hX.diag hmp hjr]
    simp only [mul_one, smul_add, smul_smul, add_zero]
    rw [add_assoc, ← add_smul]
    have e : c * ((↑q⁻¹ : R) - q) + c * ((q : R) - (↑q⁻¹ : R)) = 0 := by ring
    rw [e, zero_smul, add_zero]
  · -- m < p, j = r
    rw [if_pos rfl, if_neg hmp.ne, if_neg (lt_irrefl _), if_neg hmp.not_gt, hX.col hmp j]
    simp only [mul_one, smul_smul, add_zero]
  · -- m < p, r < j
    rw [if_neg hjr.ne', if_neg hmp.ne, if_neg hjr.not_gt, if_neg hmp.not_gt, hX.anti hmp hjr]
  · -- m = p, j < r
    rw [if_neg hjr.ne, if_pos rfl, if_pos hjr, if_neg (lt_irrefl _), hX.row m hjr]
    simp only [mul_one, smul_smul, add_zero]
    rw [← add_smul]
    congr 1
    linear_combination (-(c : R)) * hq
  · -- m = p, j = r
    rw [if_pos rfl, if_pos rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  · -- m = p, r < j
    rw [if_neg hjr.ne', if_pos rfl, if_neg hjr.not_gt, if_neg (lt_irrefl _), hX.row m hjr]
    simp only [mul_one, smul_smul, add_zero]
  · -- p < m, j < r
    rw [if_neg hjr.ne, if_neg hmp.ne', if_pos hjr, if_pos hmp, hX.anti hmp hjr]
  · -- p < m, j = r
    rw [if_pos rfl, if_neg hmp.ne', if_neg (lt_irrefl _), if_pos hmp, hX.col hmp j]
    simp only [mul_one, smul_smul, add_zero]
    rw [← add_smul]
    congr 1
    linear_combination (c : R) * hq
  · -- p < m, r < j
    rw [if_neg hjr.ne', if_neg hmp.ne', if_neg hjr.not_gt, if_pos hmp, hX.diag hmp hjr,
      hX.anti hmp hjr]
    simp only [mul_one, smul_add, smul_smul, add_zero]
    rw [add_assoc, ← add_smul]
    have e : c * ((↑q⁻¹ : R) - q) + c * ((q : R) - (↑q⁻¹ : R)) = 0 := by ring
    rw [e, zero_smul, add_zero]


/-- The relation `𝐱 · L(a) = R(a) · 𝐱` for the matrix `𝐱` of generators, where
`L(a) = ∑ a₁ ⊗ Φ a₂` and `R(a) = ∑ Φ a₁ ⊗ a₂`. -/
theorem rtt (a : (OqSL R q n).1) :
    Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) * lHom q hc a =
      rHom q hc a * Matrix.of (x : Fin n → Fin n → (OqSL R q n).1) := by
  have h : a ∈ Algebra.adjoin R
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R q n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    exact rtt_x q hc p.1 p.2
  | algebraMap t =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes t _).symm
  | add a b _ _ ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

/-- The matrix coefficients of the vector representation `rRep`, as linear functionals. -/
noncomputable def rCoeff (i j : Fin n) : (OqSL R q n).1 →ₗ[R] R :=
  Matrix.entryLinearMap R R i j ∘ₗ (rRep q hc).toLinearMap

theorem rCoeff_apply (i j : Fin n) (a : (OqSL R q n).1) : rCoeff q hc i j a = rRep q hc a i j := rfl

theorem lHom_apply (a : (OqSL R q n).1) (i j : Fin n) :
    lHom q hc a i j =
      TensorProduct.rid R (OqSL R q n).1 ((rCoeff q hc i j).lTensor (OqSL R q n).1
        (Coalgebra.comul a)) := by
  change ((matrixEquivTensor (Fin n) R (OqSL R q n).1).symm
    (Algebra.TensorProduct.map (AlgHom.id R (OqSL R q n).1) (rRep q hc)
      (Coalgebra.comul a))) i j = _
  generalize (Coalgebra.comul a : (OqSL R q n).1 ⊗[R] (OqSL R q n).1) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    simp [rCoeff_apply, Algebra.smul_def, Algebra.commutes]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, Matrix.add_apply, h₁, h₂]

theorem rHom_apply (a : (OqSL R q n).1) (i j : Fin n) :
    rHom q hc a i j =
      TensorProduct.lid R (OqSL R q n).1 ((rCoeff q hc i j).rTensor (OqSL R q n).1
        (Coalgebra.comul a)) := by
  change ((matrixEquivTensor (Fin n) R (OqSL R q n).1).symm
    (Algebra.TensorProduct.comm R (Matrix (Fin n) (Fin n) R) (OqSL R q n).1
      (Algebra.TensorProduct.map (rRep q hc) (AlgHom.id R (OqSL R q n).1)
        (Coalgebra.comul a)))) i j = _
  generalize (Coalgebra.comul a : (OqSL R q n).1 ⊗[R] (OqSL R q n).1) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₂ =>
    simp [rCoeff_apply, Algebra.smul_def, Algebra.commutes]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, Matrix.add_apply, h₁, h₂]

/-- The relation `𝐱 · L(a) = R(a) · 𝐱` in terms of the matrix coefficients of the vector
representation: `∑ i, x m i * (a₁ φ_ij(a₂)) = ∑ i, (φ_mi(a₁) a₂) * x i j`. -/
theorem rtt_coeff (m j : Fin n) (a : (OqSL R q n).1) :
    ∑ i, x m i * TensorProduct.rid R (OqSL R q n).1 ((rCoeff q hc i j).lTensor (OqSL R q n).1
        (Coalgebra.comul a)) =
      ∑ i, TensorProduct.lid R (OqSL R q n).1 ((rCoeff q hc m i).rTensor (OqSL R q n).1
        (Coalgebra.comul a)) * x i j := by
  have h := congrFun (congrFun (rtt q hc a) m) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simpa only [Matrix.of_apply, lHom_apply, rHom_apply] using h

/-- The matrices of the vector representation are lower triangular. -/
theorem rRep_apply_of_lt (a : (OqSL R q n).1) {i j : Fin n} (hij : i < j) :
    rRep q hc a i j = 0 := by
  have h : a ∈ Algebra.adjoin R
      (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R q n).1)) := by
    rw [adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction generalizing i j with
  | mem a ha =>
    obtain ⟨p, rfl⟩ := ha
    have e1 : ¬ (p.1 = p.2 ∧ i = j) := fun hh => hij.ne hh.2
    have e2 : ¬ ((p.1 = j ∧ i = p.2) ∧ j < p.2) := fun hh => lt_asymm hij (hh.1.2 ▸ hh.2)
    rw [rRep_x, rMat_apply, if_neg e1, if_neg e2, add_zero]
  | algebraMap t =>
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_neg hij.ne]
  | add a b _ _ ha hb => rw [map_add, Matrix.add_apply, ha hij, hb hij, add_zero]
  | mul a b _ _ ha hb =>
    rw [map_mul, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases le_or_gt l i with hl | hl
    · rw [hb (lt_of_le_of_lt hl hij), mul_zero]
    · rw [ha hl, zero_mul]

/-- The diagonal entries of the vector representation are multiplicative. -/
theorem rRep_mul_diag (a b : (OqSL R q n).1) (j : Fin n) :
    rRep q hc (a * b) j j = rRep q hc a j j * rRep q hc b j j := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single j]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [rRep_apply_of_lt q hc b h, mul_zero]
    · rw [rRep_apply_of_lt q hc a h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The `j`-th diagonal entry of the vector representation, a character of `O_q(SL_n)`. -/
noncomputable def rChar (j : Fin n) : (OqSL R q n).1 →ₐ[R] R where
  toFun a := rRep q hc a j j
  map_one' := by simp
  map_mul' a b := rRep_mul_diag q hc a b j
  map_zero' := by simp
  map_add' a b := by simp
  commutes' t := by simp [Matrix.algebraMap_matrix_apply]

theorem rChar_toLinearMap (j : Fin n) : (rChar q hc j).toLinearMap = rCoeff q hc j j := rfl

theorem rChar_x (j s r : Fin n) :
    rChar q hc j (x s r) = if s = r then c * (if j = s then (q : R) else 1) else 0 := by
  change rRep q hc (x s r) j j = _
  have e2 : ¬ ((s = j ∧ j = r) ∧ j < r) := fun hh => hh.2.ne hh.1.2
  rw [rRep_x, rMat_apply, if_neg e2, add_zero]
  by_cases h : s = r
  · subst h
    rw [if_pos (⟨rfl, rfl⟩ : s = s ∧ j = j), if_pos rfl]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

end OqSL

end QuantumGroup
