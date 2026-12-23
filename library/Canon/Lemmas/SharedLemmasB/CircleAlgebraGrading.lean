import Canon.Khovanov.GradedFrobeniusAlgebra
import Canon.Khovanov.UniversalSystem
import Canon.Lemmas.GradedModule.Concentrated

/-!
# The quantum grading of the algebra of a circle and graded Frobenius systems

`KhovanovB.gradedFrobeniusAlgebra` is Khovanov's algebra `k[ε]` over a field with its quantum
grading, in which `1` has degree `1` and `ε` has degree `-1`.  In a graded Frobenius system
`KhovanovB.GradedFrobeniusSystem` the unit has degree `0`.  The two gradings of the algebra
determine each other: the degree `n` of the system is the quantum degree `1 - n`.

## Main results

* `SharedLemmasB.CircleAlgebraGrading.circleSystem`: the algebra of a circle as a graded Frobenius
  system of degree `2`, with the parts of the quantum grading in the order `n ↦ 1 - n`;
* `SharedLemmasB.CircleAlgebraGrading.not_gradedMonoid`: the quantum grading itself is no grading of
  a ring, so it belongs to no graded Frobenius system.
-/

open KhovanovB TensorProduct
open scoped DualNumber

namespace SharedLemmasB.CircleAlgebraGrading

universe u

variable {k : Type u} [Field k]

/-- An element of `k[ε]` is in the part of quantum degree `d` when it has no multiple of `1` unless
`d = 1` and no multiple of `ε` unless `d = -1`. -/
theorem mem_grading_iff {d : ℤ} {x : k[ε]} :
    x ∈ (gradedFrobeniusAlgebra k).2.1 d ↔ (d ≠ 1 → x.fst = 0) ∧ (d ≠ -1 → x.snd = 0) := by
  refine ⟨fun h => ⟨fun hd => fst_eq_zero_of_mem_degreePiece k hd h,
    fun hd => snd_eq_zero_of_mem_degreePiece k hd h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  change x ∈ degreePiece k 1 (-1) d
  unfold degreePiece
  split_ifs with h h'
  · exact Submodule.mem_span_singleton.2 ⟨x.fst, TrivSqZeroExt.ext (by simp)
      (by simpa using (h₂ (by omega)).symm)⟩
  · exact Submodule.mem_span_singleton.2 ⟨x.snd, TrivSqZeroExt.ext (by simpa using (h₁ h).symm)
      (by simp)⟩
  · exact (Submodule.mem_bot k).2 (TrivSqZeroExt.ext (h₁ h) (h₂ h'))

/-- In the order `n ↦ 1 - n` the degrees add under products. -/
theorem mul_mem_grading_one_sub {i j : ℤ} {x y : k[ε]}
    (hx : x ∈ (gradedFrobeniusAlgebra k).2.1 (1 - i))
    (hy : y ∈ (gradedFrobeniusAlgebra k).2.1 (1 - j)) :
    x * y ∈ (gradedFrobeniusAlgebra k).2.1 (1 - (i + j)) := by
  obtain ⟨hx₁, hx₂⟩ := mem_grading_iff.1 hx
  obtain ⟨hy₁, hy₂⟩ := mem_grading_iff.1 hy
  refine mem_grading_iff.2 ⟨fun h => ?_, fun h => ?_⟩
  · rw [TrivSqZeroExt.fst_mul]
    by_cases hi : i = 0
    · rw [hy₁ (by omega), mul_zero]
    · rw [hx₁ (by omega), zero_mul]
  · rw [DualNumber.snd_mul]
    by_cases hi : i = 0
    · rw [hx₂ (by omega), hy₂ (by omega), mul_zero, zero_mul, add_zero]
    · rw [hx₁ (by omega), zero_mul, zero_add]
      by_cases hj : j = 0
      · rw [hx₂ (by omega), zero_mul]
      · rw [hy₁ (by omega), mul_zero]

/-- In the order `n ↦ 1 - n` the comultiplication raises the degrees by two. -/
theorem comul_mem_closure {n : ℤ} {x : k[ε]} (hx : x ∈ (gradedFrobeniusAlgebra k).2.1 (1 - n)) :
    comul k x ∈ AddSubgroup.closure {z | ∃ i j, i + j = n + 2 ∧
      ∃ x ∈ (gradedFrobeniusAlgebra k).2.1 (1 - i),
        ∃ y ∈ (gradedFrobeniusAlgebra k).2.1 (1 - j), z = x ⊗ₜ[k] y} := by
  obtain ⟨h₁, h₂⟩ := mem_grading_iff.1 hx
  have h₀ : (1 : k[ε]) ∈ (gradedFrobeniusAlgebra k).2.1 (1 - 0) := mem_grading_iff.2 (by simp)
  have hε : (ε : k[ε]) ∈ (gradedFrobeniusAlgebra k).2.1 (1 - 2) := mem_grading_iff.2 (by simp)
  have h : comul k x = (x.fst • (1 : k[ε])) ⊗ₜ[k] (ε : k[ε]) +
      (x.fst • (ε : k[ε])) ⊗ₜ[k] (1 : k[ε]) + (x.snd • (ε : k[ε])) ⊗ₜ[k] (ε : k[ε]) := by
    simp only [comul, LinearMap.add_apply, LinearMap.smulRight_apply, AlgHom.toLinearMap_apply,
      TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply, smul_add, TensorProduct.smul_tmul']
  rw [h]
  refine add_mem (add_mem ?_ ?_) ?_ <;> refine AddSubgroup.subset_closure ?_
  · exact ⟨n, 2, rfl, _, mem_grading_iff.2 ⟨fun h => by simp [h₁ h], by simp⟩, _, hε, rfl⟩
  · exact ⟨n + 2, 0, add_zero _, _,
      mem_grading_iff.2 ⟨by simp, fun h => by simp [h₁ (by omega)]⟩, _, h₀, rfl⟩
  · exact ⟨n, 2, rfl, _, mem_grading_iff.2 ⟨by simp, fun h => by simp [h₂ h]⟩, _, hε, rfl⟩

/-- **The algebra of a circle as a graded Frobenius system** of degree `2` over `k`, with `k` in
degree `0`: its part of degree `n` is the part of quantum degree `1 - n`, so `1` has degree `0` and
`ε` has degree `2`. -/
noncomputable def circleSystem (k : Type u) [Field k] : GradedFrobeniusSystem k 2 where
  toSystem := (gradedFrobeniusAlgebra k).1
  algebraMap_injective := FaithfulSMul.algebraMap_injective k k[ε]
  ringGrading := GradedModule.trivialGrading k
  grading n := ((gradedFrobeniusAlgebra k).2.1 (1 - n)).toAddSubgroup
  ringGraded := inferInstance
  ringIsInternal := GradedModule.isInternal_concentratedAt 0
  graded :=
    { one_mem := mem_grading_iff.2 ⟨fun h => absurd (sub_zero 1) h, fun _ => TrivSqZeroExt.snd_one⟩
      mul_mem := fun _ _ _ _ => mul_mem_grading_one_sub }
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl)
    (GradedModule.isInternal_comp_equiv (Equiv.subLeft (1 : ℤ)) (gradedFrobeniusAlgebra k).2.2)
  smul_mem i j r (a : k[ε]) hr ha := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact Submodule.smul_mem _ r ha
    · rw [(GradedModule.mem_trivialGrading_of_ne hi).1 hr]
      exact (zero_smul k a).symm ▸ zero_mem _
  counit_mem n (a : k[ε]) ha := by
    by_cases hn : n - 2 = 0
    · rw [hn]
      exact GradedModule.mem_trivialGrading_zero _
    · exact (GradedModule.mem_trivialGrading_of_ne hn).2 ((mem_grading_iff.1 ha).2 (by omega))
  comul_mem _ _ := comul_mem_closure

/-- **The quantum grading is not the grading of a graded Frobenius system**: it is no grading of the
ring `k[ε]`, as its unit has quantum degree `1` and not `0`. -/
theorem not_gradedMonoid :
    ¬SetLike.GradedMonoid fun n => (gradedFrobeniusAlgebra k).2.1 n := fun h =>
  one_ne_zero (α := k) ((mem_grading_iff.1 h.one_mem).1 (by decide))

end SharedLemmasB.CircleAlgebraGrading
