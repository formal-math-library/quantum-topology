import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum

/-!
# Normalised simple Cartan data

In the proofs a simple Lie algebra with its invariant form is a simple Cartan datum whose short
roots have the square length two.  These are the Cartan data that are simple in the official sense,
read in the proofs through `QuantumGroup.CartanDatum.toOther`.

## Main results

* `Published3.Links.SimpleData.isNormalisedSimple_toOther_iff`
-/

namespace Published3.Links.SimpleData

/-- **Simple Cartan data**: `Canon.CartanDatum.IsNormalisedSimple` is the official
`QuantumGroup.CartanDatum.IsSimple`. -/
theorem isNormalisedSimple_toOther_iff {I : Type*} [Fintype I] (C : QuantumGroup.CartanDatum I) :
    C.toOther.IsNormalisedSimple ↔ C.IsSimple :=
  ⟨fun h => (SharedLemmasB.isSimple_iff_toOther C).2 ⟨h.1, h.exists_d_eq_one⟩,
    C.isNormalisedSimple_toOther⟩

end Published3.Links.SimpleData
