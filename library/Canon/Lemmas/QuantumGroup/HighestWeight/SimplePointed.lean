/-
A simple module with a highest weight vector is the simple quotient of the Verma module, by an
isomorphism that matches the highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple

/-!
# The pointed isomorphism with the simple quotient of a Verma module

Assume that no nonempty word in the simple roots has trivial character.  A simple module `V`
of the quantum group with a highest weight vector `v` of weight `wt` is isomorphic to the simple
quotient `SimpleModule q R wt` of the Verma module by an isomorphism that sends `v` to the
canonical generator (`QuantumGroup.exists_equiv_simpleModule_apply_eq`): the kernel of the map
from the Verma module onto `V` is a maximal submodule, hence the maximal submodule.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {R : LatticeDatum C Λ} {wt : Λ →+ ℤ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V] [IsScalarTower k (Uq k q R) V]

/-- A simple module with a highest weight vector `v` of weight `wt` is isomorphic to the simple
quotient of the Verma module of `wt`, by an isomorphism sending `v` to the canonical
generator. -/
theorem exists_equiv_simpleModule_apply_eq
    (hsep : ∀ w : List I, w ≠ [] → ∃ μ, (Uq.serreDatum k q R).wt w μ ≠ 1)
    [IsSimpleModule (Uq k q R) V] {v : V} (hv : IsHighestWeightVector q R V wt v) :
    ∃ e : V ≃ₗ[Uq k q R] SimpleModule q R wt, e v = simpleVac q R wt := by
  have hφv : vermaDesc hv (vermaVac q R wt) = v := vermaDesc_vermaVac hv
  have hsurj : Function.Surjective (vermaDesc hv) := by
    rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range (vermaDesc hv)) with h | h
    · exfalso
      have hmem : v ∈ LinearMap.range (vermaDesc hv) := ⟨_, hφv⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hv.1 hmem
    · exact h
  have hker : LinearMap.ker (vermaDesc hv) = VermaModuleB.maximalSubmodule q R wt := by
    rw [VermaModuleB.maximalSubmodule_eq_sSup hsep]
    have hco := LinearMap.isCoatom_ker_of_surjective hsurj
    exact ((hco.le_iff_eq (sSup_ne_top hsep)).mp (le_sSup hco.1)).symm
  have hsymm : ((vermaDesc hv).quotKerEquivOfSurjective hsurj).symm v =
      Submodule.Quotient.mk (vermaVac q R wt) := by
    rw [LinearEquiv.symm_apply_eq]
    exact ((LinearMap.quotKerEquivOfSurjective_apply_mk _ hsurj _).trans hφv).symm
  refine ⟨((vermaDesc hv).quotKerEquivOfSurjective hsurj).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker, ?_⟩
  change Submodule.quotEquivOfEq _ _ hker
    (((vermaDesc hv).quotKerEquivOfSurjective hsurj).symm v) = _
  rw [hsymm]
  rfl

end QuantumGroup
