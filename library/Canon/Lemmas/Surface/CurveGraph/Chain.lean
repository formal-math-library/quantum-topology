/-
Boundary chains of a family of arcs in the universal cover.
-/
import Canon.Lemmas.FareySet.Unicorn.Paths

/-!
# Boundary chains

A family `A` of arcs lifts to chords which cut the universal cover into regions. A boundary chain
is a sequence of consecutive sides of one region: two successive chords share the cusp `z (i + 1)`
and no chord of the family at this cusp lies between them, on the side of the region. The region is
to the left of none of its sides: it lies on the arc from `z i` to `z (i + 2)`.

* `FareySet.IsFamilyLift`, `FareySet.IsBoundaryChain`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- The chord is a lift of an arc of the family. -/
def IsFamilyLift (A : Set (ArcOrbit C G)) (s : C × C) : Prop := ∃ q ∈ A, IsLift s q

/-- The successive sides of one of the regions cut out by the lifts of the family. -/
structure IsBoundaryChain (A : Set (ArcOrbit C G)) (z : ℤ → C) : Prop where
  isLift : ∀ i, IsFamilyLift A (z i, z (i + 1))
  sbtw : ∀ i, sbtw (z (i + 1)) (z i) (z (i + 2))
  consecutive : ∀ i u, IsFamilyLift A (z (i + 1), u) → ¬ SBtw.sbtw (z i) u (z (i + 2))

/-- The reverse of a lift of the family is a lift. -/
theorem IsFamilyLift.swap {A : Set (ArcOrbit C G)} {s : C × C} (h : IsFamilyLift A s) :
    IsFamilyLift A s.swap := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, h.congr Sym2.eq_swap⟩

/-- A translate of a lift of the family is a lift. -/
theorem IsFamilyLift.smul {A : Set (ArcOrbit C G)} {s : C × C} (h : IsFamilyLift A s) (g : G) :
    IsFamilyLift A (g • s) := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, h.smul g⟩

end FareySet
