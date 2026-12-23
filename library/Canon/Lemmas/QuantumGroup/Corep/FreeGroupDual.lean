import Canon.Analysis.CStarAlgebra.UniversalUnitary
import Canon.QuantumGroup.CompactMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The dual of a free group as a compact matrix quantum group

The universal C*-algebra of `n` unitaries, with the diagonal matrix of the generators as
fundamental matrix and `Δ g = g ⊗ g`, is the full group C*-algebra of the free group on `n`
letters.  Two of its generators do not commute, as two unitaries need not.  The file does not
depend on corepresentations, so that it serves as a witness for any notion built on them.
-/

noncomputable section

open Matrix

variable {n : ℕ}

namespace CompactMatrixQuantumGroup.FreeGroupDual

/-- The diagonal matrix of the generators of the free `*`-algebra. -/
def genDiagonal (n : ℕ) : Matrix (Fin n) (Fin n) (FreeStarAlgebra (Fin n)) :=
  Matrix.diagonal FreeStarAlgebra.gen

/-- The relations of the free group C*-algebra are bounded. -/
theorem isBoundedRelations (n : ℕ) :
    CStarSeminorm.IsBoundedRelations (unitaryRelations (genDiagonal n)) :=
  isBoundedRelations_of_unitary (genDiagonal n) (Set.Subset.refl _) fun x =>
    ⟨x, x, Matrix.diagonal_apply_eq _ x⟩

/-- A family satisfies the relations exactly when its diagonal matrix is unitary. -/
theorem eval_relations_iff {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (b : Fin n → B) :
    (∀ r ∈ unitaryRelations (genDiagonal n), FreeStarAlgebra.eval b r = 0) ↔
      Matrix.diagonal b ∈ unitary (Matrix (Fin n) (Fin n) B) := by
  rw [forall_unitaryRelations_iff, genDiagonal, Matrix.diagonal_map (map_zero _)]
  simp only [FreeStarAlgebra.eval_gen]

/-- A family of unitaries satisfies the relations. -/
theorem eval_relations_of_unitary {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] (b : Fin n → B) (hb : ∀ i, b i ∈ unitary B) :
    ∀ r ∈ unitaryRelations (genDiagonal n), FreeStarAlgebra.eval b r = 0 := by
  refine (eval_relations_iff b).2 (Unitary.mem_iff.2 ⟨?_, ?_⟩)
  all_goals
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    simp only [Pi.star_apply]
  · exact (Unitary.mem_iff.1 (hb i)).1
  · exact (Unitary.mem_iff.1 (hb i)).2

/-- The generators of the free group C*-algebra. -/
def gen (i : Fin n) : UniversalCStarAlgebra (isBoundedRelations n) :=
  UniversalCStarAlgebra.gen (isBoundedRelations n) i

theorem diagonal_gen_mem_unitary :
    Matrix.diagonal (gen (n := n)) ∈
      unitary (Matrix (Fin n) (Fin n) (UniversalCStarAlgebra (isBoundedRelations n))) :=
  (eval_relations_iff _).1 fun r hr => by
    rw [show (gen (n := n)) = UniversalCStarAlgebra.gen (isBoundedRelations n) from rfl,
      UniversalCStarAlgebra.eval_gen_eq_mk, UniversalCStarAlgebra.mk_eq_zero _ hr]

theorem gen_mem_unitary (i : Fin n) :
    gen i ∈ unitary (UniversalCStarAlgebra (isBoundedRelations n)) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 (diagonal_gen_mem_unitary (n := n))
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one] at h₁ h₂
  exact Unitary.mem_iff.2
    ⟨congrFun (Matrix.diagonal_injective h₁) i, congrFun (Matrix.diagonal_injective h₂) i⟩

theorem const_gen_mem_unitary (i : Fin n) :
    (Matrix.of fun _ _ : Fin 1 => gen i) ∈
      unitary (Matrix (Fin 1) (Fin 1) (UniversalCStarAlgebra (isBoundedRelations n))) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 (gen_mem_unitary i)
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
  · ext a c
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ a, Subsingleton.elim c a,
      Matrix.one_apply_eq]
    simp only [Matrix.star_apply, Matrix.of_apply, h₁, h₂]

theorem tmul_gen_mem_unitary (i : Fin n) :
    CStarMinTensor.tmul (gen i) (gen i) ∈
      unitary (CStarMinTensor (UniversalCStarAlgebra (isBoundedRelations n))
        (UniversalCStarAlgebra (isBoundedRelations n))) := by
  obtain ⟨h₁, h₂⟩ := Unitary.mem_iff.1 (gen_mem_unitary i)
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    simp only [CStarMinTensor.star_tmul, CStarMinTensor.tmul_mul_tmul, h₁, h₂,
      CStarMinTensor.tmul_one_one]

end CompactMatrixQuantumGroup.FreeGroupDual

namespace CompactMatrixQuantumGroup

open FreeGroupDual

/-- The dual of the free group on `n` letters: the universal C*-algebra of `n` unitaries `g`,
with the diagonal matrix of the `g` and `Δ g = g ⊗ g`. -/
def freeGroupDual (n : ℕ) : CompactMatrixQuantumGroup.{0} n where
  carrier := UniversalCStarAlgebra (FreeGroupDual.isBoundedRelations n)
  nontrivial := UniversalCStarAlgebra.nontrivial_of_char _ _
    (eval_relations_of_unitary (fun _ : Fin n => (1 : ℂ)) fun _ => one_mem _)
  fund := Matrix.diagonal gen
  fund_mem_unitary := diagonal_gen_mem_unitary
  isUnit_transpose := by
    rw [Matrix.diagonal_transpose]
    exact Unitary.isUnit_coe (U := ⟨_, diagonal_gen_mem_unitary⟩)
  dense_adjoin := UniversalCStarAlgebra.dense_of_gen_mem _ _ fun x =>
    StarAlgebra.subset_adjoin ℂ _ ⟨(x, x), Matrix.diagonal_apply_eq _ x⟩
  comul := UniversalCStarAlgebra.lift _ _
    (eval_relations_of_unitary (fun i : Fin n => CStarMinTensor.tmul (gen i) (gen i))
      tmul_gen_mem_unitary)
  comul_fund i j := by
    rw [Finset.sum_eq_single i (fun k _ hk => by
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hk), CStarMinTensor.tmul,
          TensorProduct.zero_tmul, map_zero])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      exact UniversalCStarAlgebra.lift_gen _ _ _ i
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero, CStarMinTensor.tmul, TensorProduct.tmul_zero,
        map_zero]

namespace FreeGroupDual

/-- Two generators do not commute, as two unitary matrices need not. -/
theorem gen_mul_gen_ne {i j : Fin n} (h : i ≠ j) : gen i * gen j ≠ gen j * gen i := by
  intro he
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let b : Fin n → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun k => e (if k = i then P else Q)
  have hM : ∀ k, (if k = i then P else Q) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    intro k
    split_ifs <;> refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext a c <;> fin_cases a <;>
      fin_cases c <;> simp [P, Q, Matrix.mul_apply, Matrix.star_apply]
  have hb : ∀ k, b k ∈ unitary _ := fun k => Unitary.map_mem e (hM k)
  have h' := congrArg (UniversalCStarAlgebra.lift _ _ (eval_relations_of_unitary b hb)) he
  simp only [map_mul, gen, UniversalCStarAlgebra.lift_gen, b, if_neg (Ne.symm h)] at h'
  rw [← map_mul, ← map_mul, EquivLike.apply_eq_iff_eq] at h'
  have h01 := congrFun (congrFun h' (0 : Fin 2)) (1 : Fin 2)
  norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h01

end FreeGroupDual

end CompactMatrixQuantumGroup
