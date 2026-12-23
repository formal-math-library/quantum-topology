/-
The currents of the terms in a volume and the charge of a region.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Quantum.Lattice.KuboHall

/-!
# The current through the boundary of a region

The currents of the terms of a finite volume through the boundary of a region add up to `i [H, Q]`,
the rate at which the charge `Q` of the region changes (`Quantum.Lattice.sum_boundaryCurrent`).
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **The current is the rate of change of the charge.**  For the Hamiltonian `H` of the finite
volume `Λ` and the charge `Q = ∑ j ∈ S, Q j` of the finite region `S`, the sum of the currents of
the terms of `H` through the boundary of `S` is `i [H, Q]`. -/
theorem sum_boundaryCurrent (hι : IsQuasiLocalAlgebra d ι) (Φ : ∀ X : Finset V, VolumeOp d X)
    (Q : ∀ j : V, VolumeOp d {j}) (Λ S : Finset V) :
    ∑ Z ∈ Λ.powerset, boundaryCurrent hι Φ Q S Z =
      Complex.I • ⁅ι Λ (volumeHamiltonian Φ Λ), ∑ j ∈ S, ι {j} (Q j)⁆ := by
  rw [hι.apply_volumeHamiltonian, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have hout : Commute (ι Z (Φ Z)) (∑ j ∈ S \ Z, ι {j} (Q j)) :=
    Commute.sum_right _ _ _ fun j hj => hι.commute_apply
      (Finset.disjoint_singleton_right.2 (Finset.mem_sdiff.1 hj).2) _ _
  have hin : ∀ i : DecidablePred fun x => x ∈ (S : Set V),
      @Finset.filter _ _ i Z = S ∩ Z := fun i => by
    ext x
    simp [and_comm]
  rw [boundaryCurrent, hin, regionCharge, ← Finset.sum_inter_add_sum_sdiff S Z, mul_add, add_mul,
    hout.eq, add_sub_add_right_eq_sub]

end Quantum.Lattice
