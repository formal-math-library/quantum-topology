/-
Archings at one material vertex are equivalent.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.LinkRelation
import Canon.Lemmas.Topology.TetrahedralGluing.PillowArching

/-!
# Independence of the arch at a material vertex

In a gluing in one piece with at least two tetrahedra, arches from one material vertex to any
corners off it give gluings that moves join.
-/

namespace TetrahedralGluing

variable {σ : Type}

/-- Equivalence of archings relates the edges at the corner of a pillow. -/
theorem relatesPillows_archRelated : RelatesPillows @ArchRelated :=
  fun _ _ K _ _ h _ _ _ hai haj M hK =>
    ⟨hai, haj, fun _ => archEquivalent_of_pillow K h hai haj M hK⟩

/-- Archings at two positions that start at one material vertex are equivalent. -/
theorem archEquivalent_of_startsAt [Finite σ] [Nontrivial σ] {K : TetrahedralGluing σ}
    (hj : K.IsJoined) {w : K.EndPair} (hw : K.IsMaterial w) {x y : σ × Fin 4 × Fin 4}
    (hx : K.StartsAt w x) (hy : K.StartsAt w y) : K.ArchEquivalent x y :=
  (isPositionRelation_archRelated.allPositionsRelated relatesPillows_archRelated K w hw x y hx
    hy).2.2 hj

end TetrahedralGluing
