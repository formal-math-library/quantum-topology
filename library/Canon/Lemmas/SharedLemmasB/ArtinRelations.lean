import Canon.Lemmas.Garside.ArtinEmbedding
import Canon.Topology.Knot.Braid.PositiveMonoid

/-!
# The two descriptions of Artin's braid relations

Garside's theorems are proved for every set of relations on `m` letters that satisfies
`Garside.IsArtinRel m`.  On `n - 1` letters exactly one relation does: the relation
`BraidGroup.ArtinRelation` that presents the monoid of positive braids on `n` strands.

## Main results

* `SharedLemmasB.isArtinRel_iff`: a set of relations satisfies `IsArtinRel (n - 1)` exactly when it
  is `BraidGroup.ArtinRelation`.
* `SharedLemmasB.artinPositiveMonoid_mul_left_cancel`: Garside's cancellation, for the monoid of
  positive braids.
-/

namespace SharedLemmasB

open BraidGroup

variable {n : ℕ}

/-- **The two descriptions of Artin's relations agree**: a set of relations between positive words
in `n - 1` letters satisfies `Garside.IsArtinRel` exactly when it is the relation
`BraidGroup.ArtinRelation`. -/
theorem isArtinRel_iff {rels : FreeMonoid (Fin (n - 1)) → FreeMonoid (Fin (n - 1)) → Prop} :
    Garside.IsArtinRel (n - 1) rels ↔ rels = ArtinRelation := by
  have key : Garside.IsArtinRel (n - 1) (ArtinRelation (n := n)) := by
    intro x y
    constructor
    · rintro (⟨i, j, h⟩ | ⟨i, j, h⟩)
      · exact Or.inl ⟨i, j, h, rfl, rfl⟩
      · exact Or.inr ⟨i, j, h, rfl, rfl⟩
    · rintro (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
      · exact ArtinRelation.commute i j h
      · exact ArtinRelation.braid i j h
  constructor
  · intro h
    ext x y
    exact (h x y).trans (key x y).symm
  · rintro rfl
    exact key

/-- Garside's left cancellation holds in the monoid of positive braids on `n` strands. -/
theorem artinPositiveMonoid_mul_left_cancel (a b c : ArtinPositiveMonoid n)
    (h : a * b = a * c) : b = c :=
  (isArtinRel_iff.2 rfl).mul_left_cancel a b c h

end SharedLemmasB
