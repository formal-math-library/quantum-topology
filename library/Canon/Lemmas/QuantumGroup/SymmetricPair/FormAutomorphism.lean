/-
Diagram automorphisms that preserve the invariant form.
-/
import Canon.QuantumGroup.SymmetricPair

/-!
# Diagram automorphisms that preserve the invariant form

The quantum group and the invariant form of a Cartan datum see an automorphism of the Dynkin
diagram only when it preserves the symmetrizers as well.

* `QuantumGroup.CartanDatum.IsFormAutomorphism`: such an automorphism.
* `QuantumGroup.CartanDatum.IsFormAdmissiblePair`: an admissible pair whose involution is one.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- An automorphism of the Dynkin diagram that preserves the symmetrizers. -/
structure IsFormAutomorphism (σ : Equiv.Perm I) : Prop extends C.IsDiagramAutomorphism σ where
  /-- The symmetrizers are preserved. -/
  d_apply : ∀ i, C.d (σ i) = C.d i

/-- An admissible pair whose involution preserves the symmetrizers. -/
structure IsFormAdmissiblePair [Fintype I] (X : Set I) (τ : Equiv.Perm I) : Prop
    extends C.IsAdmissiblePair X τ where
  /-- The symmetrizers are preserved. -/
  d_apply : ∀ i, C.d (τ i) = C.d i

/-- The involution of such a pair is an automorphism that preserves the symmetrizers. -/
theorem IsFormAdmissiblePair.isFormAutomorphism [Fintype I] {C : CartanDatum I} {X : Set I}
    {τ : Equiv.Perm I} (h : C.IsFormAdmissiblePair X τ) : C.IsFormAutomorphism τ :=
  ⟨h.isDiagramAutomorphism, h.d_apply⟩

end QuantumGroup.CartanDatum
