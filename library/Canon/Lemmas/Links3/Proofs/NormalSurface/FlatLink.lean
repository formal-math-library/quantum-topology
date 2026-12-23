import Canon.Lemmas.NormalSurfaces.Crushing.FlatLinks
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Published3.Triangulation.OneVertex

/-!
# Vertex links in the flat surface and the search for a second vertex

The points at level one from the corners at a vertex form the vertex link of this vertex.  The test
on the list of a gluing finds two vertices exactly when the gluing has a tetrahedron and is no
one-vertex triangulation.
-/

open NormalSurface

namespace Published3.Links.FlatLink

/-- A set is the vertex link of `v` exactly when `v` is a vertex and the set has the coordinates of
the link. -/
theorem isVertexLink_iff {τ : Type*} {g : TetrahedralGluing τ} {v : g.space} {S : Set g.space} :
    g.IsVertexLink v S ↔
      (∃ t a, g.vertex t a = v) ∧ g.HasPieceCoordinates S (g.linkCoordinates v) := by
  classical
  refine ⟨fun h => ⟨h.1, h.hasPieceCoordinates⟩, fun h => ⟨h.1, fun t => ?_⟩⟩
  obtain ⟨D, hD, hdisj, hpart⟩ := h.2 t
  have hpos : ∀ a : Fin 4, g.vertex t a = v →
      0 < g.linkCoordinates v (t, a.castLE (by norm_num)) := fun a ha => by
    simp [TetrahedralGluing.linkCoordinates, ha]
  have hk : ∀ p : Σ k : Fin 10, Fin (g.linkCoordinates v (t, k)),
      ∃ (a : Fin 4) (ha : g.vertex t a = v), p = ⟨a.castLE (by norm_num), ⟨0, hpos a ha⟩⟩ := by
    rintro ⟨k, i, hi⟩
    have hi' := hi
    simp only [TetrahedralGluing.linkCoordinates] at hi'
    by_cases h4 : k.val < 4
    · rw [dif_pos h4] at hi'
      by_cases hv : g.vertex t ⟨k.val, h4⟩ = v
      · rw [if_pos hv, Nat.lt_one_iff] at hi'
        subst hi'
        exact ⟨⟨k.val, h4⟩, hv, rfl⟩
      · exact absurd hi' (by rw [if_neg hv]; exact Nat.not_lt_zero i)
    · exact absurd hi' (by rw [dif_neg h4]; exact Nat.not_lt_zero i)
  refine ⟨fun a => if ha : g.vertex t a = v then
    D ⟨a.castLE (by norm_num), ⟨0, hpos a ha⟩⟩ else ∅, fun a ha => ?_, fun a ha => dif_neg ha,
    fun a b hab => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha, ← TetrahedralGluing.isPieceOfType_corner]
    exact hD ⟨_, _⟩
  · dsimp only
    split_ifs
    · exact hdisj fun e => hab (Fin.ext (congrArg (fun p => p.1.val) e :))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.empty_disjoint _
  · rw [hpart]
    refine Set.Subset.antisymm (Set.iUnion_subset fun p => ?_) (Set.iUnion_subset fun a => ?_)
    · obtain ⟨a, ha, rfl⟩ := hk p
      exact Set.subset_iUnion_of_subset a (by rw [dif_pos ha])
    · split_ifs
      · exact Set.subset_iUnion _ _
      · exact Set.empty_subset _

/-- **Links.**  The points at level one from the corners at a vertex are the vertex link. -/
theorem isVertexLink_flatLink {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (hx : NormalSurfaces.IsFlatCoordinates g x) (t : τ) (a : Fin 4) :
    g.IsVertexLink (g.vertex t a) (NormalSurfaces.flatLink g x (g.vertex t a)) :=
  isVertexLink_iff.2 ⟨⟨t, a, rfl⟩, hx.hasPieceCoordinates_flatLink _⟩

/-- **Vertices.**  The test on the list of a gluing succeeds exactly when there is a tetrahedron and
the gluing is no one-vertex triangulation. -/
theorem hasTwoVerticesList_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    NormalSurfaces.hasTwoVerticesList g.numberList = true ↔ 0 < n ∧ ¬ IsOneVertex g := by
  rw [NormalSurfaces.hasTwoVerticesList_iff]
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨p.1.pos, fun ⟨v, _, hv⟩ => h ((hv _ ⟨_, _, rfl⟩).trans (hv _ ⟨_, _, rfl⟩).symm)⟩
  · rintro ⟨hn, h⟩
    by_contra! hall
    refine h ⟨g.vertex ⟨0, hn⟩ 0, ⟨_, _, rfl⟩, ?_⟩
    rintro _ ⟨t, a, rfl⟩
    exact hall (t, a) (⟨0, hn⟩, 0)

end Published3.Links.FlatLink
