import Canon.Other.Proofs.Lemmas.Knot.BottomTangleCrossings
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CoreElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Calculus
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# The invariant of bottom tangles with zero linking matrix lies in the powers of the core

When the tensor powers of the core subalgebra are cores of systems of legs, the bead calculus puts
the universal invariant of a bottom tangle with vanishing crossing numbers into them.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.coreSubring`: the tensor powers as subrings.
* `Canon.FormalQuantumGroup.IsStandardData.rootUniversalInvariant_mem`: the membership.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

/-- A tensor power of the core subalgebra, closed under products, as a subring. -/
def coreSubring (h : IsStandardData D d w)
    (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
      x * y ∈ coreTensorPower D d w h 1) (N : ℕ) : Subring (RootPower D.a d N) where
  carrier := coreTensorPower D d w h N
  zero_mem' := zero_mem _
  add_mem' := add_mem
  neg_mem' := neg_mem
  one_mem' := h.one_mem_coreTensorPower h.one_mem_coreSubalgebra
  mul_mem' := h.mul_mem_coreTensorPower hmul

variable (h : IsStandardData D d w)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)

include hmul in
/-- The powers of the balanced element lie in the core in each leg. -/
theorem rootLeg_balancedSeries_mem {N : ℕ} (p : Fin N) (e : ℤ) :
    rootLeg D.a d p (FormalQuantumGroup.mk D.a d (balancedSeries D d w e)) ∈ coreTensorPower D d w
      h N := by
  have he : FormalQuantumGroup.mk D.a d (balancedSeries D d w e) =
      FormalQuantumGroup.K D.a d ((-e) • ∑ r : Fin w.length, D.wordRoot w r) := by
    rw [FormalQuantumGroup.K, balancedSeries]
    refine congrArg (FormalQuantumGroup.mk D.a d) (congrArg (expSeries (k := k)) ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.mul_sum, neg_mul]
  rw [he, show p = singleLeg p (0 : Fin 1) from rfl, ← rootPlace_rootLeg]
  exact h.singleLeg_mem h.one_mem_coreSubalgebra p (h.rootLeg_K_mem hmul _)

/-- If the tensor powers of the core subalgebra are cores of systems of legs, the universal
invariant of a bottom tangle with zero linking matrix lies in them. -/
theorem rootUniversalInvariant_mem (hK : ∀ N, IsLegCore h (h.coreSubring hmul N)) {n : ℕ}
    (T : BottomTangleDiagram n) (hT : T.HasZeroLinkingMatrix) :
    rootUniversalInvariant D d w h T ∈ coreTensorPower D d w h n := by
  obtain ⟨σ, hσ⟩ := rootPlace_invariant_mem (hS := h)
    (N := 2 * n + T.diagram.slices.length + 4)
    (K := h.coreSubring hmul _) (fun p e ↦ h.rootLeg_balancedSeries_mem hmul p e) T (hK _)
    hT.pieceCrossings_eq_zero le_rfl
  exact (h.rootPlace_mem_iff h.one_mem_coreSubalgebra hmul σ).1 hσ

end IsStandardData

end Canon.FormalQuantumGroup

end
