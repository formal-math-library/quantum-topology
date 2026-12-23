/-
The poles of a deformed Drinfeld tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPairMap

/-!
# The poles of a tensor product

The series `ξ_i(u)` of `V ⊗_s W` is the product of those of `V`, moved by `s`, and of `W`, so at a
point which is in neither `σ(V) + s` nor `σ(W)` it is regular and invertible.

## Main statements

* `QuantumGroup.GTL.poleSet_subset_of_isDrinfeldTensor`
-/

noncomputable section

open Finset
open scoped TensorProduct ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

/-- The value of `ξ_i(u)` of a module is the value of the representation. -/
theorem xiField_eq_xiVal {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] {P : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K) (i : I) {u : ℂ}
    (hu : u ∉ P i) :
    xiField C ħ V i u = xiVal (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K i u := by
  rw [xiField, show xiOp C ħ V i = xiSeq (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) i from rfl,
    (h.xiSeq_adapted i).value_eq hu, evalSeq_resolvent]
  rfl

variable {V W U : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- **The poles of `V ⊗_s W` lie in `σ(V) + s` and `σ(W)`.** -/
theorem poleSet_subset_of_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hP : ∀ i, (P i : Set ℂ) ⊆ xiPoles C ħ V i) (hQ : ∀ i, (Q i : Set ℂ) ⊆ xiPoles C ħ W i)
    (hs : IsGenericShift P Q s) {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} (he : IsDrinfeldTensor C ħ s e) :
    poleSet C ħ U ⊆ (· + s) '' poleSet C ħ V ∪ poleSet C ħ W := by
  classical
  obtain ⟨hU, hb⟩ := isPoleBound_of_isDrinfeldTensor hħ hV hW hs he
  refine Set.iUnion_subset fun i z hz => ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_image, not_or, not_exists, not_and] at hnot
  obtain ⟨hnV, hnW⟩ := hnot
  have hzV : z - s ∉ poleSet C ħ V := fun h => hnV _ h (sub_add_cancel z s)
  simp only [poleSet, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hzV hnW
  obtain ⟨⟨hxV, hiV⟩, -⟩ := hzV i
  obtain ⟨⟨hxW, hiW⟩, -⟩ := hnW i
  have hPz : z - s ∉ P i := fun h => hxV (hP i h)
  have hQz : z ∉ Q i := fun h => hxW (hQ i h)
  have hb' : z ∉ (P i).image (· + s) ∪ Q i := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun p hp e => hPz (by rwa [← e, add_sub_cancel_right]), hQz⟩
  have hxU : z ∉ xiPoles C ħ U i := fun h =>
    hb' (xiPoles_subset_of_isDrinfeldTensor hħ hV hW hs he i h)
  rcases hz with (hz | hz) | hz
  · exact hxU hz
  · refine (isUnit_xiField_iff_notMem_poles hħ i hxU).1 ?_ hz
    have hcomp := comp_lsmul_of_isDrinfeldTensor hħ hV hW hs he
      (AlgHom.id ℂ (Module.End ℂ (V ⊗[ℂ] W))) (e.symm.conjAlgEquiv ℂ).toAlgHom
      fun x => (e.conjAlgEquiv ℂ).symm_apply_apply x
    have hVu := (isUnit_xiField_iff_notMem_poles hħ i hxV).2 hiV
    have hWu := (isUnit_xiField_iff_notMem_poles hħ i hxW).2 hiW
    rw [xiField_eq_xiVal hV i hPz] at hVu
    rw [xiField_eq_xiVal hW i hQz] at hWu
    rw [xiField_eq_xiVal hb i hb', ← MulEquiv.isUnit_map (e.symm.conjAlgEquiv ℂ)]
    change IsUnit ((e.symm.conjAlgEquiv ℂ).toAlgHom _)
    rw [map_xiVal, hcomp, xiVal_tensorHom hħ _ _ _ hs i hPz hQz]
    refine IsUnit.mul ?_ ?_
    · have := hVu.map (Module.End.rTensorAlgHom ℂ V W)
      rwa [map_xiVal] at this
    · have := hWu.map (Module.End.lTensorAlgHom ℂ W V)
      rwa [map_xiVal] at this
  · obtain ⟨ε, hz⟩ := Set.mem_iUnion.1 hz
    rw [xPoles, RationalSeries.poles_const_smul hħ] at hz
    exact hb' ((hb ε i).poles_subset hz)

end QuantumGroup.GTL

end
