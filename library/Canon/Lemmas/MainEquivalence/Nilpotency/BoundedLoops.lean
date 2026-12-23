import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Schubert
import Canon.Lemmas.MainEquivalence.Nilpotency.Power

/-!
# Bounded loops

## Main definition

* `HopfAlgebra.CellDatum.boundedLoops`: the loops over a field in the closure of an orbit.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace HopfAlgebra.CellDatum

variable {k H K X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (l : Y)

/-- The loops over a field in the closure of the orbit of `t ^ l`. -/
def boundedLoops : Set (LoopGroup k H K) :=
  {g | ∃ (m : Y) (h h' : ArcGroup k H K), b.IsDominantCoweight m ∧ l - m ∈ b.corootCone ∧
    g = ArcGroup.toLoopGroup k H K h * D.power m * ArcGroup.toLoopGroup k H K h'}

/-- The bounded loops over the ground field. -/
theorem boundedLoops_self : D.boundedLoops b l = D.schubertUnion b l := by
  ext g
  constructor
  · rintro ⟨m, h, h', hm, hml, rfl⟩
    exact ⟨m, hm, hml, _, ⟨h, rfl⟩, _, ⟨h', rfl⟩, rfl⟩
  · rintro ⟨m, hm, hml, _, ⟨h, rfl⟩, _, ⟨h', rfl⟩, rfl⟩
    exact ⟨m, h, h', hm, hml, rfl⟩

end HopfAlgebra.CellDatum

end
