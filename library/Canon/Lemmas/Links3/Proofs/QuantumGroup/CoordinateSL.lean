import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.Other.Proofs.QuantumGroup.CoordinateSL
import Canon.QuantumGroup.OqSL
import Mathlib.RingTheory.Bialgebra.Equiv

/-!
# The quantum coordinate algebra of `SL(n)` in two presentations

The relations of `Canon.CoordinateSL` say that the double of the matrix of the generators commutes
with the `R`-matrix and that its powers fix the antisymmetric tensor.  Those of `QuantumGroup.OqSL`
are the relations of a quantum matrix with quantum determinant one.  They are equivalent, and the
two bialgebras are isomorphic.

## Main results

* `isQuantumSLMatrix_iff`: the relations agree.
* `equiv`, `equiv_gen`: the isomorphism of bialgebras.
-/

noncomputable section

open Canon QuantumGroup
open scoped TensorProduct

namespace Published3.Links.CoordinateSL

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A] (q : Rˣ)

/-- The product of the `R`-matrix with a matrix. -/
theorem rMatrix_mul_apply (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) (x y : Fin n × Fin n) :
    ((CoordinateSL.rMatrix q).map (algebraMap R A) * M : Matrix _ _ A) x y =
      (if x.1 = x.2 then (q : R) else 1) • M x.swap y +
        if x.2 < x.1 then ((q : R) - (↑q⁻¹ : R)) • M x y else 0 := by
  have h (z : Fin n × Fin n) : algebraMap R A (CoordinateSL.rMatrix q x z) * M z y =
      (if z = x.swap then (if x.1 = x.2 then (q : R) else 1) • M x.swap y else 0) +
        if z = x then (if x.2 < x.1 then ((q : R) - (↑q⁻¹ : R)) • M x y else 0) else 0 := by
    have e1 : (x.1 = z.2 ∧ x.2 = z.1) ↔ z = x.swap := by
      rw [Prod.ext_iff]
      exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
    rw [← Algebra.smul_def, CoordinateSL.rMatrix, Matrix.of_apply, add_smul]
    simp only [e1, eq_comm (a := x) (b := z)]
    congr 1
    · split_ifs with h1 h2 <;> simp_all
    · by_cases h1 : z = x
      · subst h1
        by_cases h2 : z.2 < z.1 <;> simp [h2]
      · simp [h1]
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The product of a matrix with the `R`-matrix. -/
theorem mul_rMatrix_apply (M : Matrix (Fin n × Fin n) (Fin n × Fin n) A) (x y : Fin n × Fin n) :
    (M * (CoordinateSL.rMatrix q).map (algebraMap R A) : Matrix _ _ A) x y =
      (if y.1 = y.2 then (q : R) else 1) • M x y.swap +
        if y.2 < y.1 then ((q : R) - (↑q⁻¹ : R)) • M x y else 0 := by
  have h (z : Fin n × Fin n) : M x z * algebraMap R A (CoordinateSL.rMatrix q z y) =
      (if z = y.swap then (if y.1 = y.2 then (q : R) else 1) • M x y.swap else 0) +
        if z = y then (if y.2 < y.1 then ((q : R) - (↑q⁻¹ : R)) • M x y else 0) else 0 := by
    have e1 : (z.1 = y.2 ∧ z.2 = y.1) ↔ z = y.swap := by rw [Prod.ext_iff]; rfl
    rw [← Algebra.commutes, ← Algebra.smul_def, CoordinateSL.rMatrix, Matrix.of_apply, add_smul]
    simp only [e1]
    congr 1
    · by_cases h1 : z = y.swap
      · subst h1
        simp [eq_comm (a := y.2)]
      · simp [h1]
    · by_cases h1 : z = y
      · subst h1
        by_cases h2 : z.2 < z.1 <;> simp [h2]
      · simp [h1]
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

variable {q} {X : Matrix (Fin n) (Fin n) A}

/-- The double of a matrix commutes with the `R`-matrix exactly when it is a quantum matrix. -/
theorem rMatrix_comm_iff :
    (CoordinateSL.rMatrix q).map (algebraMap R A) * CoordinateSL.doubleMatrix X =
        CoordinateSL.doubleMatrix X * (CoordinateSL.rMatrix q).map (algebraMap R A) ↔
      IsQMatrix q X := by
  have key (x y : Fin n × Fin n) :
      ((CoordinateSL.rMatrix q).map (algebraMap R A) * CoordinateSL.doubleMatrix X :
          Matrix _ _ A) x y =
        (CoordinateSL.doubleMatrix X * (CoordinateSL.rMatrix q).map (algebraMap R A) :
          Matrix _ _ A) x y ↔
      (if x.1 = x.2 then (q : R) else 1) • (X x.2 y.1 * X x.1 y.2) +
          (if x.2 < x.1 then ((q : R) - (↑q⁻¹ : R)) • (X x.1 y.1 * X x.2 y.2) else 0) =
        (if y.1 = y.2 then (q : R) else 1) • (X x.1 y.2 * X x.2 y.1) +
          if y.2 < y.1 then ((q : R) - (↑q⁻¹ : R)) • (X x.1 y.1 * X x.2 y.2) else 0 := by
    rw [rMatrix_mul_apply, mul_rMatrix_apply]
    rfl
  have hq : (q : R) * (↑q⁻¹ : R) = 1 := q.mul_inv
  constructor
  · intro h
    have h' (x y : Fin n × Fin n) := (key x y).1 (congrFun (congrFun h x) y)
    refine ⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
      fun i j k l hij hkl => ?_⟩
    · simpa [hkl.ne, hkl.not_gt] using (h' (i, i) (k, l)).symm
    · simpa [hij.ne, hij.not_gt] using h' (i, j) (k, k)
    · simpa [hij.ne, hij.not_gt, hkl.ne, hkl.not_gt] using (h' (i, j) (k, l)).symm
    · have h1 := h' (i, j) (l, k)
      simp only [hij.ne, hij.not_gt, hkl.ne', hkl, if_false, if_true, one_smul, add_zero] at h1
      rw [h1]
      module
  · intro h
    ext x y
    rw [key]
    obtain ⟨i, j⟩ := x
    obtain ⟨k, l⟩ := y
    dsimp only
    rcases lt_trichotomy i j with hij | rfl | hij <;> rcases lt_trichotomy k l with hkl | rfl | hkl
    · simp [hij.ne, hij.not_gt, hkl.ne, hkl.not_gt, h.anti hij hkl]
    · simp [hij.ne, hij.not_gt, h.col hij k]
    · simp only [hij.ne, hij.not_gt, hkl.ne', hkl, if_false, if_true, one_smul, add_zero]
      rw [h.diag hij hkl]
      module
    · simp [hkl.ne, hkl.not_gt, h.row i hkl]
    · simp
    · simp only [lt_irrefl, hkl.ne', hkl, if_false, if_true, one_smul, add_zero]
      rw [h.row i hkl, smul_smul, smul_smul, sub_mul, mul_comm (↑q⁻¹ : R), hq]
      module
    · simp only [hij.ne', hij, hkl.ne, hkl.not_gt, if_false, if_true, one_smul, add_zero]
      rw [h.diag hij hkl, h.anti hij hkl]
      module
    · simp only [lt_irrefl, hij.ne', hij, if_false, if_true, one_smul, add_zero]
      rw [h.col hij k, smul_smul, smul_smul, sub_mul, mul_comm (↑q⁻¹ : R), hq]
      module
    · simp [hij.ne', hij, hkl.ne', hkl, h.anti hij hkl]

/-- The image of the antisymmetric tensor under the powers of a quantum matrix. -/
theorem sum_qSign_smul_word (hX : IsQMatrix q X) (i : Fin n → Fin n) :
    ∑ m, CoordinateSL.qSign q m • CoordinateSL.word X i m =
      (CoordinateSL.qSign q i : R) • qdet q X := by
  have h := hX.transpose.sum_perm_prod_col i
  rw [qdet_transpose hX] at h
  have e := sum_perm_eq_sum_fun
    (fun m : Fin n → Fin n => (CoordinateSL.qSign q m : R) • CoordinateSL.word X i m) fun m hm => by
      rw [CoordinateSL.qSign, if_neg hm, zero_smul]
  rw [← e]
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h.trans ?_)
  · rw [CoordinateSL.qSign, if_pos σ.injective]
    rfl
  · rw [CoordinateSL.qSign]
    split_ifs with hi
    · rfl
    · rw [zero_smul]

/-- **The relations agree**: the double of a matrix commutes with the `R`-matrix and its powers fix
the antisymmetric tensor exactly when it is a quantum matrix of quantum determinant one. -/
theorem isQuantumSLMatrix_iff :
    CoordinateSL.IsQuantumSLMatrix R q X ↔ IsQMatrix q X ∧ qdet q X = 1 := by
  constructor
  · intro h
    have hX := rMatrix_comm_iff.1 h.rMatrix_comm
    have h1 := (sum_qSign_smul_word hX id).symm.trans (h.antisymmetrizer_fixed id)
    have h2 : (CoordinateSL.qSign q (id : Fin n → Fin n) : R) = 1 := by
      rw [CoordinateSL.qSign, if_pos Function.injective_id]
      exact (congrArg _ inversions_id).trans (pow_zero _)
    rw [h2, one_smul, one_smul] at h1
    exact ⟨hX, h1⟩
  · rintro ⟨hX, h1⟩
    exact ⟨rMatrix_comm_iff.2 hX, fun i => by rw [sum_qSign_smul_word hX, h1]⟩

variable (n q)

/-- The homomorphism of algebras that matches the generators. -/
def toOqSL : Canon.CoordinateSL n q →ₐ[R] (OqSL R q n).1 :=
  CoordinateSL.lift (Matrix.of OqSL.x) (isQuantumSLMatrix_iff.2 ⟨OqSL.isQMatrix_x, OqSL.qdet_x⟩)

/-- The homomorphism of algebras back that matches the generators. -/
def ofOqSL : (OqSL R q n).1 →ₐ[R] Canon.CoordinateSL n q :=
  OqSL.lift (CoordinateSL.gen n q)
    (rel_iff.2 (isQuantumSLMatrix_iff.1 CoordinateSL.isQuantumSLMatrix_gen))

/-- The homomorphism sends generators to generators. -/
theorem toOqSL_gen (i j : Fin n) : toOqSL n q (CoordinateSL.gen n q i j) = OqSL.x i j :=
  CoordinateSL.lift_gen _ _ i j

/-- The homomorphism back sends generators to generators. -/
theorem ofOqSL_x (i j : Fin n) : ofOqSL n q (OqSL.x i j) = CoordinateSL.gen n q i j :=
  OqSL.lift_x _ _ i j

/-- **The isomorphism of bialgebras** of the two presentations. -/
def equiv : Canon.CoordinateSL n q ≃ₐc[R] (OqSL R q n).1 :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (toOqSL n q) (ofOqSL n q)
      (OqSL.hom_ext fun i j => by
        rw [AlgHom.comp_apply, ofOqSL_x, toOqSL_gen, AlgHom.id_apply])
      (CoordinateSL.algHom_ext fun i j => by
        rw [AlgHom.comp_apply, toOqSL_gen, ofOqSL_x, AlgHom.id_apply]))
    (CoordinateSL.algHom_ext fun i j => by
      change Coalgebra.counit (R := R) (toOqSL n q (CoordinateSL.gen n q i j)) =
        CoordinateSL.counit n q (CoordinateSL.gen n q i j)
      rw [toOqSL_gen, OqSL.coalgebra_counit_x, CoordinateSL.counit_gen])
    (CoordinateSL.algHom_ext fun i j => by
      change Algebra.TensorProduct.map (toOqSL n q) (toOqSL n q)
          (CoordinateSL.comul n q (CoordinateSL.gen n q i j)) =
        Coalgebra.comul (R := R) (toOqSL n q (CoordinateSL.gen n q i j))
      rw [toOqSL_gen, OqSL.coalgebra_comul_x, CoordinateSL.comul_gen, map_sum]
      simp only [Algebra.TensorProduct.map_tmul, toOqSL_gen])

/-- The isomorphism sends generators to generators. -/
theorem equiv_gen (i j : Fin n) : equiv n q (CoordinateSL.gen n q i j) = OqSL.x i j :=
  toOqSL_gen n q i j

end Published3.Links.CoordinateSL
