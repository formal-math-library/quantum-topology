/-
The tensor product of weight modules of the quantum group over formal power series.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# Two tensor products of weight modules

Over the ring `ℂ⟦X⟧` with `q = exp X` a weight module of the quantum group of a reductive group can
be given by the action of Lusztig's integral form (`QuantumGroup.LusztigRep`) or by the action of
the Cartan subalgebra and of the generators `E i`, `F i` (`QuantumGroup.HadicWeightRep`).  When the
form takes its values on the weights and the simple roots from the group, the two tensor products
agree: an identification of two modules and one of two others give one of the tensor products.

## Main definitions

* `SharedLemmasB.HadicLusztig.IsSameModule`: a linear equivalence identifies the two structures.

## Main results

* `SharedLemmasB.HadicLusztig.IsSameModule.tensor`: the two tensor products agree.
* `SharedLemmasB.HadicLusztig.isSameModule_trivial`: so do the two units.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

namespace SharedLemmasB.HadicLusztig

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
  {L : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : I → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ L)]

/-- The linear equivalence `e` identifies a module `V` of Lusztig's integral form at `q = exp X`
with a weight representation `M` of the h-adic quantum group, the weight `x` of the group being the
linear form `χ x`: it respects the weights and the action of the `E i` and `F i`. -/
structure IsSameModule (χ : Λ →+ Module.Dual ℂ 𝔥) (V : LusztigRep G ℂ⟦X⟧ (hadicPow 1))
    (M : HadicWeightRep L B α) (e : V.V ≃ₗ[ℂ⟦X⟧] M.M) : Prop where
  map_mem : ∀ x, ∀ v ∈ V.weight x, e v ∈ weightSpace M.H (χ x)
  map_E : ∀ i v, e (V.ρ (RestrictedUq.E G.latticeDatum ℂ⟦X⟧ (hadicPow 1) i 1) v) = M.E i (e v)
  map_F : ∀ i v, e (V.ρ (RestrictedUq.F G.latticeDatum ℂ⟦X⟧ (hadicPow 1) i 1) v) = M.F i (e v)

variable {χ : Λ →+ Module.Dual ℂ 𝔥} {V W : LusztigRep G ℂ⟦X⟧ (hadicPow 1)}
  {M N : HadicWeightRep L B α} {e : V.V ≃ₗ[ℂ⟦X⟧] M.M} {f : W.V ≃ₗ[ℂ⟦X⟧] N.M}

namespace IsSameModule

/-- The identification carries `K_μ` to `K_ν` when `μ` and `ν` have the same values on the
weights. -/
theorem map_K (h : IsSameModule χ V M e) {μ : Λ →+ ℤ} {ν : Module.Dual ℂ 𝔥}
    (hμ : ∀ x, pairing B (χ x) ν = μ x) (v : V.V) :
    e (V.ρ (RestrictedUq.K G.latticeDatum ℂ⟦X⟧ (hadicPow 1) μ) v) = M.K ν (e v) := by
  suffices hle : ⨆ x, V.weight x ≤ LinearMap.eqLocus
      (e.toLinearMap ∘ₗ V.ρ (RestrictedUq.K G.latticeDatum ℂ⟦X⟧ (hadicPow 1) μ))
      (M.K ν ∘ₗ e.toLinearMap) by
    exact hle (V.iSup_weight ▸ Submodule.mem_top)
  refine iSup_le fun x v hv => ?_
  change e (V.ρ _ v) = M.K ν (e v)
  rw [V.K_apply μ x v hv, map_smul, M.K_apply ν _ _ (h.map_mem x v hv), hμ, ← hadicPow_int_mul,
    mul_one]

/-- **The two tensor products agree**: identifications of two modules give one of their tensor
products. -/
theorem tensor (h : IsSameModule χ V M e) (h' : IsSameModule χ W N f)
    (hχ : ∀ i x, pairing B (χ x) (α i) = G.rootPairing i x) :
    IsSameModule χ (V.tensorObj W) (M.tensorObj N) (TensorProduct.congr e f) where
  map_mem x v hv := by
    refine Submodule.tensorGrading_induction (p := fun v => TensorProduct.congr e f v ∈
      weightSpace (tensorH M N) (χ x)) ?_ ?_ ?_ ?_ hv
    · rw [map_zero]
      exact zero_mem _
    · rintro a b rfl v hv w hw
      rw [map_add]
      exact tmul_mem_weightSpace M N (h.map_mem a v hv) (h'.map_mem b w hw)
    · intro s t hs ht
      rw [map_add]
      exact add_mem hs ht
    · intro c t ht
      rw [map_smul]
      exact Submodule.smul_mem _ c ht
  map_E i t := by
    change TensorProduct.congr e f (RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ t) =
      tensorE M N i (TensorProduct.congr e f t)
    rw [RestrictedUq.tensorRep_E_one, tensorE]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
      have hμ : ∀ x, pairing B (χ x) (α i) = G.latticeDatum.root i x := hχ i
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, map_add, TensorProduct.congr_tmul,
        LinearMap.id_apply, Module.End.one_apply, h.map_E, h'.map_E, h'.map_K hμ]
  map_F i t := by
    change TensorProduct.congr e f (RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ t) =
      tensorF M N i (TensorProduct.congr e f t)
    rw [RestrictedUq.tensorRep_F_one, tensorF]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v w =>
      have hμ : ∀ x, pairing B (χ x) (-α i) = (-G.latticeDatum.root i) x := fun x => by
        rw [pairing_neg_right, hχ, AddMonoidHom.neg_apply, Int.cast_neg]
        rfl
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, map_add, TensorProduct.congr_tmul,
        LinearMap.id_apply, Module.End.one_apply, h.map_F, h'.map_F, h.map_K hμ]

end IsSameModule

/-- The two units of the tensor products agree. -/
theorem isSameModule_trivial : IsSameModule χ (LusztigRep.trivial G ℂ⟦X⟧ (hadicPow 1))
    (HadicWeightRep.trivial L B α) (LinearEquiv.refl ℂ⟦X⟧ ℂ⟦X⟧) where
  map_mem x v hv := by
    by_cases hx : x = 0
    · refine mem_weightSpace.2 fun y => ?_
      rw [hx, map_zero, LinearMap.zero_apply, map_zero, zero_smul]
      rfl
    · obtain rfl : v = 0 := eq_zero_of_mem_singleDegree ℂ⟦X⟧ ℂ⟦X⟧ hx hv
      exact zero_mem (weightSpace (HadicWeightRep.trivial L B α).H (χ x))
  map_E i v := LinearMap.congr_fun ((RestrictedUq.trivialRep_E G.latticeDatum ℂ⟦X⟧ (hadicPow 1)
    i 1).trans (if_neg one_ne_zero)) v
  map_F i v := LinearMap.congr_fun ((RestrictedUq.trivialRep_F G.latticeDatum ℂ⟦X⟧ (hadicPow 1)
    i 1).trans (if_neg one_ne_zero)) v

end SharedLemmasB.HadicLusztig
