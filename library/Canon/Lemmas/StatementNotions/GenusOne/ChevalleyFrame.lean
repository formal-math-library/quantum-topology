/-
The Chevalley generators as root vectors of the torus of a classical group.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Frame
import Canon.Lemmas.StatementNotions.GenusOne.ConnectionElement

/-!
# The frame of the Chevalley generators

The functions on a classical group have a torus with root vectors.  The root vectors can be taken
to be the tangent vectors of the Chevalley generators `e_i` and `f_i` of the Lie algebra.

## Main results

* `StatementNotions.GenusOne.exists_triangularFrame_lieVector`: the frame.
-/

noncomputable section

open HopfAlgebra QuantumGroup ReductiveDatum envelopingAlgebra ChainFactorization
open ShortProofs.GoodLocus StatementNotions.CommutingPairs FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

/-- The torus of the weights, with the Chevalley generators as root vectors. -/
theorem exists_triangularFrame_lieVector {I : Type} [Fintype I] [DecidableEq I] {Λ : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) :
    ∃ (φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ) (F : TriangularFrame φ (base G)),
      (∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
        φ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)) ∧
      (∀ i, F.e (simpleEquiv G i) = lieVector (lieAlgebra.e G ℂ i)) ∧
        ∀ i, F.f (simpleEquiv G i) = lieVector (lieAlgebra.f G ℂ i) := by
  have : Fintype G.cartan.roots := G.isFiniteType.finite_roots.fintype
  refine ⟨(RootPairing.Base.FunctionRing.torus ℂ (base G)).comp (toFunctionRing G),
    transferFrame (RootPairing.Base.FunctionRing.triangularFrame ℂ _) (bijective_toFunctionRing G),
    fun M hM ψ x v hv ↦ RootPairing.Base.FunctionRing.torus_coefficient (isWeighted_pullbackRep hM)
      ((mem_weightVectors_iff (N := pullbackRep M) rfl).2 hv) ψ,
    fun i ↦ PointDerivation.ext fun f ↦ congrArg (functional G f) ?_,
    fun i ↦ PointDerivation.ext fun f ↦ congrArg (functional G f) ?_⟩
  · exact (presentation_genE G _).trans (by rw [Equiv.symm_apply_apply])
  · exact (presentation_genF G _).trans (by rw [Equiv.symm_apply_apply])

end StatementNotions.GenusOne
