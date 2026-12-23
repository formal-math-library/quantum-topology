import Canon.Lemmas.QuantumMatrix.Det
import Canon.Lemmas.QuantumMatrix.Transpose
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The inverse of a quantum matrix

A quantum matrix `X` of quantum determinant `1` is invertible, and its inverse, read in the
opposite algebra, is again a quantum matrix of quantum determinant `1`. This is what makes the
antipode of `O_q(SL_n)`.

## Main results

* `QuantumGroup.IsQMatrix.sum_mul_cofactor`: the quantum cofactors
  `(-q) ^ (j - k) • det_q (X without row j and column k)` form a right inverse of `X` up to
  `det_q X`; this is the expansion of the quantum determinant along a row, together with its
  vanishing when a row is repeated.
* `QuantumGroup.IsQMatrix.sum_cofactor_mul`: if `det_q X = 1`, they also form a left inverse.
* `QuantumGroup.isQMatrix_iff_forall`: the relations of a quantum matrix in a form uniform in
  the four indices, which says that `X ⊗ X` commutes with the matrix of the braiding.
* `QuantumGroup.IsQMatrix.op_inverse`: the inverse of a quantum matrix is a quantum matrix over
  the opposite algebra.
* `QuantumGroup.IsQMatrix.qdet_op_inverse`: its quantum determinant is `1`.
* `QuantumGroup.opMul_eq_algebraMap`, `QuantumGroup.mulOp_eq_algebraMap`: the two antipode axioms
  hold on an algebra as soon as they hold on a set of generators.

Both alternating properties are read off `QuantumGroup.IsQMatrix.sum_perm_prod_col`, for `X` and
for its transpose.
-/

open scoped TensorProduct

open MulOpposite

namespace QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}

section Inverse

/-- The expansion of the quantum determinant along a row, and its vanishing for a repeated row:
the matrix of the quantum cofactors `(-q) ^ (j - k) • det_q (X without row j and column k)` is a
right inverse of the quantum matrix `X` up to `det_q X`. -/
theorem IsQMatrix.sum_mul_cofactor {m : ℕ} {X : Fin (m + 1) → Fin (m + 1) → B}
    (hX : IsQMatrix q X) (i j : Fin (m + 1)) :
    ∑ k, X i k * (((-(q : R)) ^ (j : ℕ) * (-(↑q⁻¹ : R)) ^ (k : ℕ)) •
        qdet q fun a b => X (j.succAbove a) (k.succAbove b)) =
      if i = j then qdet q X else 0 := by
  have hq : ∀ N : ℕ, (-(q : R)) ^ N * (-(↑q⁻¹ : R)) ^ N = 1 := fun N => by
    rw [← mul_pow]
    simp
  let C : Fin (m + 1) → Fin (m + 1) := Fin.cons i j.succAbove
  have h := hX.transpose.sum_perm_prod_col C
  rw [qdet_transpose hX] at h
  have hminor : ∀ k : Fin (m + 1), qdet q (fun a b => X (j.succAbove a) (k.succAbove b)) =
      ∑ τ : Equiv.Perm (Fin m), (-(↑q⁻¹ : R)) ^ inversions τ •
        (List.ofFn fun a => X (j.succAbove a) (k.succAbove (τ a))).prod := fun k => by
    rw [← qdet_transpose
      (hX.submatrix (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove k))]
    rfl
  calc ∑ k, X i k * (((-(q : R)) ^ (j : ℕ) * (-(↑q⁻¹ : R)) ^ (k : ℕ)) •
        qdet q fun a b => X (j.succAbove a) (k.succAbove b))
      = (-(q : R)) ^ (j : ℕ) • ∑ σ : Equiv.Perm (Fin (m + 1)),
          (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (C a) (σ a)).prod := by
        rw [← (Equiv.ofBijective _ permSucc_bijective).sum_comp, Fintype.sum_prod_type,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hminor, Finset.smul_sum, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [Equiv.ofBijective_apply, inversions_permSucc, List.ofFn_succ, List.prod_cons,
          permSucc_zero, permSucc_succ, pow_add, mul_smul, mul_smul_comm, C, Fin.cons_zero,
          Fin.cons_succ]
    _ = if i = j then qdet q X else 0 := by
        rw [h]
        by_cases hij : i = j
        · subst hij
          have hC : C = ⇑(permSucc i 1) := by
            funext a
            refine Fin.cases ?_ (fun b => ?_) a <;> simp [C]
          have hinv : inversions C = i := by
            rw [hC, inversions_permSucc, Equiv.Perm.coe_one, inversions_id, add_zero]
          rw [if_pos (hC ▸ (permSucc i 1).injective), if_pos rfl, hinv, smul_smul, hq, one_smul]
        · have hC : ¬ Function.Injective C := by
            intro hinj
            obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij
            have h0 : C 0 = C z.succ := by simp [C, hz]
            exact absurd (hinj h0) (Fin.succ_ne_zero z).symm
          rw [if_neg hC, if_neg hij, smul_zero]

/-- A quantum matrix has a left inverse up to its quantum determinant: expand the quantum
determinant of the matrix whose columns are the columns other than `j` followed by the
column `c`. -/
theorem IsQMatrix.exists_left_inverse {m : ℕ} {X : Fin (m + 1) → Fin (m + 1) → B}
    (hX : IsQMatrix q X) :
    ∃ Y : Fin (m + 1) → Fin (m + 1) → B,
      ∀ j c, ∑ k, Y j k * X k c = if j = c then qdet q X else 0 := by
  classical
  have hq : ∀ N : ℕ, (-(q : R)) ^ N * (-(↑q⁻¹ : R)) ^ N = 1 := fun N => by
    rw [← mul_pow]
    simp
  let C : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) :=
    fun j c => Fin.snoc (α := fun _ => Fin (m + 1)) j.succAbove c
  have hinj : ∀ j c, Function.Injective (C j c) ↔ j = c := fun j c => by
    simp only [C]
    rw [Fin.snoc_injective_iff, Fin.range_succAbove]
    simp [Fin.succAbove_right_injective, eq_comm]
  refine ⟨fun j k => (-(q : R)) ^ inversions (C j j) •
      ∑ σ : Equiv.Perm (Fin (m + 1)), if σ (Fin.last m) = k then
        (-(↑q⁻¹ : R)) ^ inversions σ •
          (List.ofFn fun a : Fin m => X (σ a.castSucc) (j.succAbove a)).prod
        else 0, fun j c => ?_⟩
  have h := hX.sum_perm_prod_col (C j c)
  calc ∑ k, ((-(q : R)) ^ inversions (C j j) •
        ∑ σ : Equiv.Perm (Fin (m + 1)), if σ (Fin.last m) = k then
          (-(↑q⁻¹ : R)) ^ inversions σ •
            (List.ofFn fun a : Fin m => X (σ a.castSucc) (j.succAbove a)).prod
          else 0) * X k c
      = (-(q : R)) ^ inversions (C j j) • ∑ σ : Equiv.Perm (Fin (m + 1)),
          (-(↑q⁻¹ : R)) ^ inversions σ • (List.ofFn fun a => X (σ a) (C j c a)).prod := by
        simp only [smul_mul_assoc, Finset.sum_mul, ite_mul, zero_mul, ← Finset.smul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_ite_eq, List.ofFn_succ' fun a => X (σ a) (C j c a), List.concat_eq_append,
          List.prod_append]
        simp [C]
    _ = if j = c then qdet q X else 0 := by
        rw [h]
        by_cases hjc : j = c
        · subst hjc
          rw [if_pos ((hinj j j).2 rfl), if_pos rfl, smul_smul, hq, one_smul]
        · rw [if_neg (mt (hinj j c).1 hjc), if_neg hjc, smul_zero]

/-- For a quantum matrix of quantum determinant `1`, the matrix of the quantum cofactors is also a
left inverse. -/
theorem IsQMatrix.sum_cofactor_mul {m : ℕ} {X : Fin (m + 1) → Fin (m + 1) → B}
    (hX : IsQMatrix q X) (hdet : qdet q X = 1) (i j : Fin (m + 1)) :
    ∑ k : Fin (m + 1), (((-(q : R)) ^ (k : ℕ) * (-(↑q⁻¹ : R)) ^ (i : ℕ)) •
        qdet q fun a b => X (k.succAbove a) (i.succAbove b)) * X k j =
      if i = j then 1 else 0 := by
  obtain ⟨Y', hY'⟩ := hX.exists_left_inverse
  simp only [hdet] at hY'
  let Y : Fin (m + 1) → Fin (m + 1) → B := fun k j =>
    ((-(q : R)) ^ (j : ℕ) * (-(↑q⁻¹ : R)) ^ (k : ℕ)) •
      qdet q fun a b => X (j.succAbove a) (k.succAbove b)
  have hY : ∀ i j, ∑ k, X i k * Y k j = if i = j then 1 else 0 := fun i j => by
    rw [← hdet]
    exact hX.sum_mul_cofactor i j
  have h1 : Matrix.of Y' * Matrix.of X = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hY' i j
  have h2 : Matrix.of X * Matrix.of Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hY i j
  have h3 : Matrix.of Y' = Matrix.of Y := by
    calc Matrix.of Y' = Matrix.of Y' * (Matrix.of X * Matrix.of Y) := by rw [h2, mul_one]
      _ = Matrix.of Y' * Matrix.of X * Matrix.of Y := (mul_assoc _ _ _).symm
      _ = Matrix.of Y := by rw [h1, one_mul]
  have h4 : Y' = Y := Matrix.of.injective h3
  rw [← hY' i j, h4]

end Inverse

section RTT

/-- The relations of a quantum matrix in a form that is uniform in the four indices: the matrix
`X ⊗ X` commutes with the matrix of the braiding. -/
theorem isQMatrix_iff_forall {n : ℕ} {X : Fin n → Fin n → B} :
    IsQMatrix q X ↔ ∀ i j k l : Fin n,
      (if i = j then (q : R) else 1) • (X j k * X i l) +
          (if j < i then (q : R) - ↑q⁻¹ else 0) • (X i k * X j l) =
        (if k = l then (q : R) else 1) • (X i l * X j k) +
          (if l < k then (q : R) - ↑q⁻¹ else 0) • (X i k * X j l) := by
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := by simp
  constructor
  · intro h i j k l
    rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy k l with hkl | rfl | hkl
    · rw [if_neg hij.ne, if_neg hij.not_gt, if_neg hkl.ne, if_neg hkl.not_gt, h.anti hij hkl]
    · rw [if_neg hij.ne, if_neg hij.not_gt, if_pos rfl, if_neg (lt_irrefl _), h.col hij k]
      simp
    · rw [if_neg hij.ne, if_neg hij.not_gt, if_neg hkl.ne', if_pos hkl, h.diag hij hkl]
      module
    · rw [if_pos rfl, if_neg (lt_irrefl _), if_neg hkl.ne, if_neg hkl.not_gt, h.row i hkl]
      simp
    · simp
    · rw [if_pos rfl, if_neg (lt_irrefl _), if_neg hkl.ne', if_pos hkl, h.row i hkl]
      match_scalars
      grind
    · rw [if_neg hij.ne', if_pos hij, if_neg hkl.ne, if_neg hkl.not_gt, h.diag hij hkl,
        h.anti hij hkl]
      module
    · rw [if_neg hij.ne', if_pos hij, if_pos rfl, if_neg (lt_irrefl _), h.col hij k]
      match_scalars
      grind
    · rw [if_neg hij.ne', if_pos hij, if_neg hkl.ne', if_pos hkl, h.anti hij hkl]
  · intro h
    refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
      fun i j k l hij hkl => ?_⟩
    · have := h i i k l
      rw [if_pos rfl, if_neg (lt_irrefl _), if_neg hkl.ne, if_neg hkl.not_gt] at this
      simpa using this.symm
    · have := h i j k k
      rw [if_neg hij.ne, if_neg hij.not_gt, if_pos rfl, if_neg (lt_irrefl _)] at this
      simpa using this
    · have := h i j k l
      rw [if_neg hij.ne, if_neg hij.not_gt, if_neg hkl.ne, if_neg hkl.not_gt] at this
      simpa using this.symm
    · have := h i j l k
      rw [if_neg hij.ne, if_neg hij.not_gt, if_neg hkl.ne', if_pos hkl] at this
      simp only [one_smul, zero_smul, add_zero] at this
      rw [this]
      module

/-- If a matrix over pairs commutes with a twisted sum of two generalised permutation matrices,
then so does its inverse. -/
theorem inverse_commute_aux {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → ι}
    (hτ : Function.Involutive τ) {c N : ι → R} (hc : ∀ p, c (τ p) = c p) {M Z : Matrix ι ι B}
    (hMZ : M * Z = 1) (hZM : Z * M = 1)
    (hM : ∀ p r, c p • M (τ p) r + N p • M p r = c r • M p (τ r) + N r • M p r) (p r : ι) :
    c p • Z (τ p) r + N p • Z p r = c r • Z p (τ r) + N r • Z p r := by
  let Rh : Matrix ι ι B := fun p s =>
    (if s = τ p then c p • (1 : B) else 0) + if s = p then N p • (1 : B) else 0
  have h1 : ∀ (M : Matrix ι ι B) (p r : ι), (Rh * M) p r = c p • M (τ p) r + N p • M p r := by
    intro M p r
    rw [Matrix.mul_apply]
    simp only [Rh, add_mul, ite_mul, zero_mul, smul_mul_assoc, one_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∀ (M : Matrix ι ι B) (p r : ι), (M * Rh) p r = c r • M p (τ r) + N r • M p r := by
    intro M p r
    rw [Matrix.mul_apply]
    simp only [Rh, mul_add, mul_ite, mul_zero, mul_smul_comm, mul_one, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (τ r)]
      · rw [if_pos (hτ r).symm, hc]
      · intro s _ hs
        rw [if_neg]
        rintro rfl
        exact hs (hτ s).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have h3 : Rh * M = M * Rh := by
    ext p r
    rw [h1, h2, hM]
  have h4 : Rh * Z = Z * Rh := by
    calc Rh * Z = Z * M * (Rh * Z) := by rw [hZM, one_mul]
      _ = Z * (M * Rh) * Z := by simp only [mul_assoc]
      _ = Z * (Rh * M) * Z := by rw [h3]
      _ = Z * Rh * (M * Z) := by simp only [mul_assoc]
      _ = Z * Rh := by rw [hMZ, mul_one]
  have h5 := congrFun (congrFun h4 p) r
  rwa [h1, h2] at h5

/-- The inverse of a quantum matrix is a quantum matrix over the opposite algebra. -/
theorem IsQMatrix.op_inverse {n : ℕ} {X Y : Fin n → Fin n → B} (hX : IsQMatrix q X)
    (hXY : ∀ i j, ∑ k, X i k * Y k j = if i = j then 1 else 0)
    (hYX : ∀ i j, ∑ k, Y i k * X k j = if i = j then 1 else 0) :
    IsQMatrix q fun i j => op (Y i j) := by
  classical
  rw [isQMatrix_iff_forall] at hX ⊢
  intro i j k l
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) B := fun p r => X p.1 r.1 * X p.2 r.2
  let Z : Matrix (Fin n × Fin n) (Fin n × Fin n) B := fun p r => Y p.2 r.2 * Y p.1 r.1
  have hMZ : M * Z = 1 := by
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Prod.mk.injEq, M, Z]
    calc ∑ k, ∑ l, X i k * X j l * (Y l b * Y k a)
        = ∑ k, X i k * (∑ l, X j l * Y l b) * Y k a := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [mul_assoc]
      _ = if i = a ∧ j = b then 1 else 0 := by
          by_cases hjb : j = b
          · simp [hjb, hXY]
          · simp [hjb, hXY]
  have hZM : Z * M = 1 := by
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_comm]
    simp only [Prod.mk.injEq, M, Z]
    calc ∑ l, ∑ k, Y j l * Y i k * (X k a * X l b)
        = ∑ l, Y j l * (∑ k, Y i k * X k a) * X l b := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_assoc]
      _ = if i = a ∧ j = b then 1 else 0 := by
          by_cases hia : i = a
          · simp [hia, hYX]
          · simp [hia, hYX]
  have key := inverse_commute_aux (τ := Prod.swap) Prod.swap_swap
    (c := fun p : Fin n × Fin n => if p.1 = p.2 then (q : R) else 1)
    (N := fun p : Fin n × Fin n => if p.2 < p.1 then (q : R) - (↑q⁻¹ : R) else 0)
    (fun p => by simp [eq_comm]) hMZ hZM (fun p r => hX p.1 p.2 r.1 r.2) (i, j) (k, l)
  simp only [← op_mul, ← op_smul, ← op_add]
  exact congrArg op key

end RTT

section OpMul

/-- The linear map `s ⊗ₜ a ↦ unop s * a`. -/
def opMul : Bᵐᵒᵖ ⊗[R] B →ₗ[R] B :=
  LinearMap.mul' R B ∘ₗ ((opLinearEquiv R).symm.toLinearMap.rTensor B)

@[simp]
theorem opMul_tmul (s : Bᵐᵒᵖ) (a : B) : opMul (s ⊗ₜ[R] a) = unop s * a := by
  simp [opMul]

theorem opMul_mul_tmul (z : Bᵐᵒᵖ ⊗[R] B) (s : Bᵐᵒᵖ) (a : B) :
    opMul (z * s ⊗ₜ[R] a) = unop s * opMul z * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t b => simp [mul_assoc]
  | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add, add_mul]

/-- If `opMul z` is a scalar, then `opMul (z * u)` is that scalar times `opMul u`. -/
theorem opMul_mul {z : Bᵐᵒᵖ ⊗[R] B} {c : R} (hz : opMul z = algebraMap R B c)
    (u : Bᵐᵒᵖ ⊗[R] B) : opMul (z * u) = c • opMul u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul s a =>
    rw [opMul_mul_tmul, hz, opMul_tmul, ← Algebra.commutes, Algebra.smul_def, mul_assoc]
  | add u₁ u₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, smul_add]

/-- If an algebra is generated by a set `s` and `opMul ∘ D` agrees with a character `χ` on `s`,
for an algebra homomorphism `D` to `Bᵐᵒᵖ ⊗ B`, then they agree everywhere. -/
theorem opMul_eq_algebraMap {F : Type*} [Ring F] [Algebra R F] {s : Set F}
    (hs : Algebra.adjoin R s = ⊤) (D : F →ₐ[R] Bᵐᵒᵖ ⊗[R] B) (χ : F →ₐ[R] R)
    (h : ∀ g ∈ s, opMul (D g) = algebraMap R B (χ g)) (p : F) :
    opMul (D p) = algebraMap R B (χ p) := by
  have hp : p ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hp using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, opMul_tmul, Algebra.algebraMap_eq_smul_one]
    simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a b _ _ ha hb => rw [map_mul, opMul_mul ha, hb, map_mul, map_mul, Algebra.smul_def]

/-- The linear map `a ⊗ₜ s ↦ a * unop s`. -/
def mulOp : B ⊗[R] Bᵐᵒᵖ →ₗ[R] B :=
  LinearMap.mul' R B ∘ₗ ((opLinearEquiv R).symm.toLinearMap.lTensor B)

@[simp]
theorem mulOp_tmul (a : B) (s : Bᵐᵒᵖ) : mulOp (a ⊗ₜ[R] s) = a * unop s := by
  simp [mulOp]

theorem mulOp_tmul_mul (a : B) (s : Bᵐᵒᵖ) (z : B ⊗[R] Bᵐᵒᵖ) :
    mulOp (a ⊗ₜ[R] s * z) = a * mulOp z * unop s := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b t => simp [mul_assoc]
  | add z₁ z₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add, add_mul]

/-- If `mulOp z` is a scalar, then `mulOp (u * z)` is that scalar times `mulOp u`. -/
theorem mulOp_mul {z : B ⊗[R] Bᵐᵒᵖ} {c : R} (hz : mulOp z = algebraMap R B c)
    (u : B ⊗[R] Bᵐᵒᵖ) : mulOp (u * z) = c • mulOp u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a s =>
    rw [mulOp_tmul_mul, hz, mulOp_tmul, ← Algebra.commutes, Algebra.smul_def, mul_assoc]
  | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, smul_add]

/-- If an algebra is generated by a set `s` and `mulOp ∘ D` agrees with a character `χ` on `s`,
for an algebra homomorphism `D` to `B ⊗ Bᵐᵒᵖ`, then they agree everywhere. -/
theorem mulOp_eq_algebraMap {F : Type*} [Ring F] [Algebra R F] {s : Set F}
    (hs : Algebra.adjoin R s = ⊤) (D : F →ₐ[R] B ⊗[R] Bᵐᵒᵖ) (χ : F →ₐ[R] R)
    (h : ∀ g ∈ s, mulOp (D g) = algebraMap R B (χ g)) (p : F) :
    mulOp (D p) = algebraMap R B (χ p) := by
  have hp : p ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hp using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, mulOp_tmul, Algebra.algebraMap_eq_smul_one]
    simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, mulOp_mul hb, ha, map_mul, map_mul, Algebra.smul_def]
    exact (Algebra.commutes _ _).symm

end OpMul

section QdetOp

/-- The inverse of a quantum matrix of quantum determinant `1`, read in the opposite algebra, has
quantum determinant `1`. -/
theorem IsQMatrix.qdet_op_inverse {n : ℕ} {X Y : Fin n → Fin n → B}
    (hY : IsQMatrix q fun i j => op (Y i j)) (hdet : qdet q X = 1)
    (hYX : ∀ i j, ∑ k, Y i k * X k j = if i = j then 1 else 0) :
    qdet q (fun i j => op (Y i j)) = 1 := by
  classical
  let D : FreeAlgebra R (Fin n × Fin n) →ₐ[R] Bᵐᵒᵖ ⊗[R] B :=
    FreeAlgebra.lift R fun p => ∑ k, op (Y p.1 k) ⊗ₜ[R] X k p.2
  let χ : FreeAlgebra R (Fin n × Fin n) →ₐ[R] R :=
    FreeAlgebra.lift R fun p => if p.1 = p.2 then 1 else 0
  have h := opMul_eq_algebraMap (FreeAlgebra.adjoin_range_ι (R := R) (X := Fin n × Fin n)) D χ
    (by
      rintro _ ⟨p, rfl⟩
      simp only [D, χ, FreeAlgebra.lift_ι_apply, map_sum, opMul_tmul, unop_op, hYX]
      split_ifs <;> simp)
    (qdet q fun i j => FreeAlgebra.ι R (i, j))
  rw [map_qdet, map_qdet] at h
  simp only [D, χ, FreeAlgebra.lift_ι_apply] at h
  rw [hY.qdet_tmul, hdet, opMul_tmul, mul_one,
    show qdet q (fun i j : Fin n => if i = j then (1 : R) else 0) = 1 from by
      have := qdet_diagonal (B := R) q (fun _ : Fin n => (1 : R))
      simpa using this] at h
  rw [map_one] at h
  exact unop_injective h

end QdetOp

end QuantumGroup
