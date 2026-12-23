import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling

/-!
# The dimension of a modular category

Over any field the dimension of a modular category with scalar endomorphisms of the simple objects
is not zero: otherwise the vector of dimensions would be killed by the S-matrix.

## Main result

* `Canon.sphericalDim_ne_zero_of_isModularCategory`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open Classical in
/-- The dimension of a modular category is not zero. -/
theorem sphericalDim_ne_zero_of_isModularCategory : sphericalDim k C ≠ 0 := by
  intro h0
  have := simple_unit k (C := C)
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have hcol : Matrix.mulVec (sMatrix k C) (fun s => qdim k s.rep) = 0 := by
    funext t
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine (Finset.sum_congr rfl fun s _ => mul_comm _ _).trans ?_
    by_cases ht : IsEmpty (t.rep ≅ 𝟙_ C)
    · exact sum_qdim_mul_sMatrix_of_isModular t ht
    · obtain ⟨e⟩ := not_isEmpty_iff.1 ht
      have hk : kirbyLoop k t.rep = 0 := by
        rw [← Category.id_comp (kirbyLoop k t.rep), ← e.hom_inv_id, Category.assoc,
          kirbyLoop_naturality e.inv, kirbyLoop_unit, h0, zero_smul, Limits.zero_comp,
          Limits.comp_zero]
      simp only [kirbyLoop, rightPartialTrace_monodromy k, smul_smul, ← Finset.sum_smul] at hk
      have hz : ∑ s : SimpleClass C, qdim k s.rep * loopScalar k t.rep s.rep = 0 :=
        ((smul_eq_zero.1 hk).resolve_right (id_nonzero _))
      calc ∑ s : SimpleClass C, qdim k s.rep * sMatrix k C t s
          = (∑ s : SimpleClass C, qdim k s.rep * loopScalar k t.rep s.rep) * qdim k t.rep := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [sMatrix, Matrix.of_apply, hopfLinkScalar_eq_loopScalar_mul, mul_assoc]
        _ = 0 := by rw [hz, zero_mul]
  have hu : IsUnit (sMatrix k C) := by
    convert IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hq : (fun s : SimpleClass C => qdim k s.rep) = 0 :=
    Matrix.mulVec_injective_iff_isUnit.2 hu (hcol.trans (Matrix.mulVec_zero _).symm)
  rcases isEmpty_or_nonempty (SimpleClass C) with he | ⟨⟨t⟩⟩
  · exact id_nonzero (𝟙_ C) ((isCompleteSimpleFamily_rep k).eq_zero_of_forall_comp_left
      fun t => (he.false t).elim)
  · exact qdim_ne_zero (k := k) t.rep (id_nonzero _) (congrFun hq t)

end Canon
