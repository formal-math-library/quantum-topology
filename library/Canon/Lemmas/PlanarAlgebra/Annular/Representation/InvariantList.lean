/-
The invariants list the irreducible Hilbert representations of the shaded annular category.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws

/-!
# The list of irreducible Hilbert representations

Irreducible Hilbert representations of the shaded annular category are listed, up to unitary
equivalence, by the lowest weight with the eigenvalue of the rotation or of the double loop, and by
the shading where the double loop is zero.

## Main results

* `AnnularTL.Invariant.exists_forall_hasInvariant`
-/

namespace AnnularTL.Invariant

/-- **The invariants list the irreducible Hilbert representations**: the invariant is a bijection
from the unitary equivalence classes of these representations to the members of
`AnnularTL.Invariant` on the list whose lowest weight module carries a positive form. -/
theorem exists_forall_hasInvariant (δ : ℝ) :
    ∃ f : {V : ShadedRep.{0} δ // V.IsIrreducible} → Invariant,
      Set.range f = {inv | inv.IsValid ∧ inv.CarriesPositiveForm δ} ∧
        ∀ V W : {V : ShadedRep.{0} δ // V.IsIrreducible}, V.1.HasInvariant (f V) ∧
          (f V = f W ↔ V.1.UnitarilyEquivalent W.1) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  choose f hf hu using fun V : {V : ShadedRep.{0} δ // V.IsIrreducible} =>
    HilbertRep.existsUnique_invariant @hc @ha V.2
  refine ⟨f, Set.ext fun inv => ⟨?_, fun ⟨hv, h⟩ => ?_⟩, fun V W => ⟨(hf V).2,
    (HilbertRep.unitarilyEquivalent_iff_invariant @hc @ha V.2 W.2 (hf V).1 (hf V).2 (hf W).1
      (hf W).2).symm⟩⟩
  · rintro ⟨V, rfl⟩
    exact ⟨(hf V).1, HilbertRep.carriesPositiveForm @hc @ha V.2 (hf V).2⟩
  · obtain ⟨V, hV, hi⟩ := exists_irreducible_of_carriesPositiveForm inv hv h
    exact ⟨⟨V, hV⟩, (hu ⟨V, hV⟩ inv ⟨hv, hi⟩).symm⟩

end AnnularTL.Invariant
