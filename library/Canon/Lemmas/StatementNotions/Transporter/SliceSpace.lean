/-
The vector space of a Kostant slice and the regular elements.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate

/-!
# Regular elements and the Kostant slice

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group.  A
regular element is conjugate to the element `e + v` of the slice, `⁅f, v⁆ = 0`, at which the
invariant functions have the same values.

## Main definitions

* `StatementNotions.SliceSpace f`: the elements killed by `f`.

## Main results

* `StatementNotions.exists_adjoint_eq_of_forall_eq`: the statement above.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module WithConv

universe u

namespace StatementNotions

open FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The vector space of a Kostant slice. -/
abbrev SliceSpace (f : PointDerivation k H) : Type u := LinearMap.ker (ad k (PointDerivation k H) f)

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- **A regular element is conjugate to the element of the slice with the same invariants.** -/
theorem exists_adjoint_eq_of_forall_eq {x : PointDerivation k H}
    (hx : finrank k (LinearMap.ker (ad k (PointDerivation k H) x)) ≤ rank k (PointDerivation k H))
    {v : SliceSpace f} (hv : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions,
      P (e + v) = P x) : ∃ g, lieAdjointRepresentation k H g x = e + v := by
  obtain ⟨g, s, hs, hg⟩ := exists_adjoint_eq_add t he hx
  refine ⟨g, hg.trans ?_⟩
  rw [(existsUnique_slice t he x).unique ⟨hs, fun P hP ↦ by rw [← hg, hP.2]⟩ ⟨v.2, hv⟩]

end StatementNotions
