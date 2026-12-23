import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.Published3.QuantumGroup.WeightLatticeDatum

/-!
# The lattice datum of the weight lattice

The quantum group of a realization, with its torus indexed by the weight lattice, is built from the
simple roots and the pairings `γ ↦ d i * γ (coroot i)`. The two ways to write this datum agree.

## Main result

* `Published3.Links.WeightDatum.rootDatum_eq_weightLatticeDatum`: the two lattice data are equal.
-/

namespace Published3.Links.WeightDatum

variable {I : Type*} [Fintype I] {C : QuantumGroup.CartanDatum I} {h : Type*} [AddCommGroup h]
  [Module ℂ h]

/-- **Lattice data of the weight lattice agree**: `QuantumGroup.Realization.rootDatum` is the
official `Published3.weightLatticeDatum`. -/
theorem rootDatum_eq_weightLatticeDatum (Rz : QuantumGroup.Realization C h) :
    Rz.rootDatum = weightLatticeDatum Rz :=
  (Rz.eq_rootDatum _ (fun _ => rfl) fun i γ => by
    rw [← coe_corootValue]
    exact (congrArg _ (nsmul_eq_mul _ _)).trans (by push_cast; rfl)).symm

end Published3.Links.WeightDatum
