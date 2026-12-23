import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra

/-!
# The antipode of the quantum coordinate ring

The algebra map `QuantumGroup.OqSL2.antipode` from the quantum coordinate ring to its opposite is
the antipode of the Hopf algebra `QuantumGroup.OqSL2`.
-/

namespace Published3.Links.CoordinateAntipode

open QuantumGroup MulOpposite

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- An algebra map from the quantum coordinate ring to its opposite is the map `OqSL2.antipode`
exactly when its underlying map is the antipode of the Hopf algebra. -/
theorem eq_antipode_iff (S : OqSL2 R q →ₐ[R] (OqSL2 R q)ᵐᵒᵖ) :
    S = OqSL2.antipode ↔ ∀ x, unop (S x) = HopfAlgebra.antipode R x :=
  ⟨fun h x ↦ h ▸ (OqSL2.hopfAlgebra_antipode x).symm,
    fun h ↦ AlgHom.ext fun x ↦ unop_injective ((h x).trans (OqSL2.hopfAlgebra_antipode x))⟩

end Published3.Links.CoordinateAntipode
