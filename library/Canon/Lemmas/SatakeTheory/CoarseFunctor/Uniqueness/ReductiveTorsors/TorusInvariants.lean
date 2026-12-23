import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Torus
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Translation

/-!
# Functions invariant under a torus

A toral subspace of the Lie algebra of a group is the Lie algebra of a closed torus. A function is
invariant under the translations by this torus exactly if it has weight zero.

## Main definitions

* `SatakeTheory.CoarseFunctor.zeroCoefficient`: the normalised integral of a torus.

## Main results

* `SatakeTheory.CoarseFunctor.mem_invariants_subgroupCoaction`: the invariant functions.
-/

noncomputable section

open HopfAlgebra TensorProduct RightComodule Coalgebra DerivedGeometry

universe u

namespace SatakeTheory.CoarseFunctor

/-- The coefficient at the trivial character. -/
def zeroCoefficient (k X : Type*) [Field k] [AddCommGroup X] : AddMonoidAlgebra k X →ₗ[k] k where
  toFun F := F.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of a multiple of the trivial character. -/
@[simp]
theorem zeroCoefficient_single_zero (k X : Type*) [Field k] [AddCommGroup X] (r : k) :
    zeroCoefficient k X (AddMonoidAlgebra.single 0 r) = r := by
  change (AddMonoidAlgebra.single (0 : X) r).coeff 0 = r
  simp

/-- The coefficient of a multiple of another character. -/
theorem zeroCoefficient_single (k : Type*) {X : Type*} [Field k] [AddCommGroup X] {x : X}
    (hx : x ≠ 0) (r : k) : zeroCoefficient k X (AddMonoidAlgebra.single x r) = 0 := by
  change (AddMonoidAlgebra.single x r).coeff 0 = 0
  simp [hx]

/-- The coefficient at the trivial character is the normalised integral of a torus. -/
theorem isNormalizedIntegral_zeroCoefficient (k X : Type*) [Field k] [AddCommGroup X] :
    IsNormalizedIntegral (zeroCoefficient k X) where
  map_one := by simp [AddMonoidAlgebra.one_def]
  contract h := by
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_smul]
    | single x r =>
      rw [AddMonoidAlgebra.comul_single]
      by_cases hx : x = 0
      · subst hx
        simp [AddMonoidAlgebra.one_def]
      · simp [zeroCoefficient_single, hx]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

variable {t : Submodule k (PointDerivation k H)} (ht : PointDerivation.IsToral t)

/-- The torus translates a function by its weight. -/
theorem subgroupCoaction_of_mem (χ : toralCharacters ht) {f : H}
    (hf : f ∈ functionWeightSpace t (χ : Module.Dual k t)) :
    (subgroupCoaction (toralTorusMap ht)).coact f = f ⊗ₜ AddMonoidAlgebra.single χ (1 : k) := by
  have key : ∀ z ∈ LinearMap.range
      ((functionWeightSpace t (χ : Module.Dual k t)).subtype.lTensor H),
      Algebra.TensorProduct.map (AlgHom.id k H)
          (toralTorusMap ht : H →ₐ[k] AddMonoidAlgebra k (toralCharacters ht)) z =
        TensorProduct.rid k H ((counit (R := k)).lTensor H z) ⊗ₜ
          AddMonoidAlgebra.single χ (1 : k) := by
    rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.add_tmul]
    | tmul a b =>
      have hb : toralTorusMap ht (b : H) =
          counit (R := k) (b : H) • AddMonoidAlgebra.single χ (1 : k) := by
        rw [toralTorusMap_of_mem ht χ b.2]
        simp
      simp [hb, TensorProduct.smul_tmul]
  refine (key _ (comul_mem_functionWeightSpace hf)).trans ?_
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A weight that is not a character of the torus does not occur. -/
theorem functionWeightSpace_eq_bot {χ : Module.Dual k t} (hχ : χ ∉ toralWeightMonoid t) :
    functionWeightSpace t χ = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  obtain ⟨y, hy⟩ := comul_mem_functionWeightSpace hf
  have h := Coalgebra.lTensor_counit_comul (R := k) f
  rw [← hy, ← LinearMap.lTensor_comp_apply] at h
  have h0 : counit (R := k) ∘ₗ (functionWeightSpace t χ).subtype = 0 :=
    LinearMap.ext fun b => counit_eq_zero_of_notMem hχ b.2
  rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply] at h
  have h1 := congrArg (TensorProduct.rid k H) h
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  exact h1.symm

/-- The functions invariant under the torus are those of weight zero. -/
theorem mem_invariants_subgroupCoaction {f : H} :
    f ∈ (subgroupCoaction (toralTorusMap ht)).invariants ↔ f ∈ functionWeightSpace t 0 := by
  refine ⟨fun hf => ?_, fun hf => (subgroupCoaction_of_mem ht 0 hf).trans rfl⟩
  have hμ := isNormalizedIntegral_zeroCoefficient k (toralCharacters ht)
  rw [← (subgroupCoaction (toralTorusMap ht)).reynolds_of_mem hμ hf]
  clear hf
  have h : f ∈ ⨆ χ, functionWeightSpace t χ := by
    rw [(RightComodule.self k H).iSup_torusWeightSpace ht]
    trivial
  induction h using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mem χ a ha =>
    by_cases hχ : χ ∈ toralWeightMonoid t
    · rw [reynolds_apply, subgroupCoaction_of_mem ht ⟨χ, hχ⟩ ha, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
      by_cases h0 : (⟨χ, hχ⟩ : toralCharacters ht) = 0
      · obtain rfl : χ = 0 := congrArg Subtype.val h0
        exact Submodule.smul_mem _ _ ha
      · rw [zeroCoefficient_single k h0, zero_smul]
        exact zero_mem _
    · rw [functionWeightSpace_eq_bot hχ, Submodule.mem_bot] at ha
      rw [ha, map_zero]
      exact zero_mem _

end SatakeTheory.CoarseFunctor
