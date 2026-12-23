/-
Compactness of the real orthogonal and special orthogonal groups; Householder reflections.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# The orthogonal groups are compact

The groups `O(n)` and `SO(n)` of real matrices are closed and bounded sets of matrices, hence
compact.  The homomorphism `SO(n) → O(n)` is the inclusion.  Every vector is taken by some
orthogonal matrix to a non-negative multiple of a given basis vector.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- The set of orthogonal matrices of size `n` is compact. -/
theorem isCompact_orthogonalGroup (n : ℕ) :
    IsCompact (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have : (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) = {A | A * star A = 1} := by
      ext A
      simp only [SetLike.mem_coe, mem_unitaryGroup_iff, Set.mem_ofPred_eq]
    rw [this]
    exact isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const
  · intro A hA i _ j _
    have h := entry_norm_bound_of_unitary hA i j
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h

/-- The group `O(n)` is compact. -/
theorem compactSpace_orthogonalGroup (n : ℕ) : CompactSpace (orthogonalGroup (Fin n) ℝ) :=
  isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup n)

/-- The set of the orthogonal matrices of determinant `1` is closed in `O(n)`. -/
theorem isClosed_det_eq_one (n : ℕ) :
    IsClosed {A : orthogonalGroup (Fin n) ℝ | (A : Matrix (Fin n) (Fin n) ℝ).det = 1} :=
  isClosed_eq (continuous_subtype_val.matrix_det) continuous_const

/-- The inclusion `SO(n) → O(n)`. -/
def specialOrthogonalGroup.toOrthogonalGroup (n : ℕ) :
    specialOrthogonalGroup (Fin n) ℝ →* orthogonalGroup (Fin n) ℝ :=
  (specialOrthogonalGroup (Fin n) ℝ).subtype.codRestrict _ fun A =>
    (mem_specialOrthogonalGroup_iff.mp A.2).1

@[simp]
theorem specialOrthogonalGroup.coe_toOrthogonalGroup (A : specialOrthogonalGroup (Fin n) ℝ) :
    (specialOrthogonalGroup.toOrthogonalGroup n A : Matrix (Fin n) (Fin n) ℝ) = A :=
  rfl

theorem specialOrthogonalGroup.toOrthogonalGroup_injective (n : ℕ) :
    Function.Injective (specialOrthogonalGroup.toOrthogonalGroup n) := fun _ _ h =>
  Subtype.ext (congrArg (fun M : orthogonalGroup (Fin n) ℝ => (M : Matrix (Fin n) (Fin n) ℝ)) h)

theorem specialOrthogonalGroup.continuous_toOrthogonalGroup (n : ℕ) :
    Continuous (specialOrthogonalGroup.toOrthogonalGroup n) :=
  continuous_induced_rng.2 continuous_subtype_val

/-- The group operations of `SO(n)` are continuous. -/
theorem isTopologicalGroup_specialOrthogonalGroup (n : ℕ) :
    IsTopologicalGroup (specialOrthogonalGroup (Fin n) ℝ) where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)

/-- The group `SO(n)` is compact. -/
theorem compactSpace_specialOrthogonalGroup (n : ℕ) :
    CompactSpace (specialOrthogonalGroup (Fin n) ℝ) := by
  refine (isCompact_iff_compactSpace (s := (specialOrthogonalGroup (Fin n) ℝ :
    Set (Matrix (Fin n) (Fin n) ℝ)))).mp ?_
  refine (isCompact_orthogonalGroup n).of_isClosed_subset ?_ fun A hA =>
    (mem_specialOrthogonalGroup_iff.mp hA).1
  have : (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp only [SetLike.mem_coe, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [this]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_det) continuous_const)

/-- Every vector `c` of `ℝ^ι` is taken by some orthogonal matrix to the multiple `√(c ⬝ᵥ c) eᵢ`
of a given basis vector `eᵢ` (by the identity, or by a Householder reflection). -/
theorem exists_mem_orthogonalGroup_mulVec_eq_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (i : ι) :
    ∃ A ∈ orthogonalGroup ι ℝ, A *ᵥ c = Pi.single i √(c ⬝ᵥ c) := by
  by_cases hct : c = Pi.single i √(c ⬝ᵥ c)
  · exact ⟨1, one_mem _, by rw [one_mulVec]; exact hct⟩
  · have hr : √(c ⬝ᵥ c) * √(c ⬝ᵥ c) = c ⬝ᵥ c :=
      Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => mul_self_nonneg (c j))
    set r := √(c ⬝ᵥ c) with hrdef
    set v : ι → ℝ := c - Pi.single i r with hvdef
    have hv : v ⬝ᵥ v ≠ 0 := fun h => hct (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h))
    have hvc : v ⬝ᵥ c = c ⬝ᵥ c - r * c i := by
      rw [hvdef, sub_dotProduct, single_dotProduct]
    have hvv : v ⬝ᵥ v = 2 * (v ⬝ᵥ c) := by
      rw [hvc, hvdef, sub_dotProduct, dotProduct_sub, dotProduct_sub, single_dotProduct,
        dotProduct_single, single_dotProduct, Pi.single_eq_same, ← hr]
      ring
    refine ⟨1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v, ?_, ?_⟩
    · rw [mem_orthogonalGroup_iff]
      have ht : (1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v)ᵀ = 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
        rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
      rw [ht, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm,
        vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
      have h4 : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
        field_simp; ring
      rw [h4, add_smul]
      abel
    · rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        smul_smul, hvv]
      have h1 : 2 / (2 * (v ⬝ᵥ c)) * (v ⬝ᵥ c) = 1 := by
        have : v ⬝ᵥ c ≠ 0 := fun h => hv (by rw [hvv, h, mul_zero])
        field_simp
      rw [h1, one_smul, hvdef, sub_sub_cancel]

end Matrix
