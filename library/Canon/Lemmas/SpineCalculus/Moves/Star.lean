/-
The star of a vertex and its frontier in a quasi-regular triangulation.
-/
import Canon.Lemmas.SpineCalculus.Moves.DualGraph

/-!
# The star of a vertex and its frontier

The star of a point is the set of the tetrahedra with a vertex there. A side of the star is on its
frontier if the tetrahedron beyond it is outside the star: the point is then opposite the side,
and a 2–3 move across it puts that tetrahedron into the star. A point is touched at an edge if a
face has that edge and a vertex at the point. Where a point off a set of edges is touched at none
of them, the star has a frontier, and one that avoids any given tetrahedron beyond it.

## Main definitions

* `SpineCalculus.vertexStar`, `SpineCalculus.IsFrontier`, `SpineCalculus.IsTouchedAt`.

## Main results

* `SpineCalculus.IsFrontier.corner_eq`: the point is opposite a frontier side.
* `SpineCalculus.exists_isFrontier_target_ne`: frontiers of a point that is touched nowhere.
* `SpineCalculus.exists_isFrontier_side_ne`: a second frontier side.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open scoped Classical in
/-- The tetrahedra with a vertex at the point `v`. -/
noncomputable def vertexStar (hT : T.IsQuasiRegular) (v : M) : Finset T.Tet :=
  univ.filter fun t => ∃ a, cornerPoint hT t a = v

/-- Membership in the star of a point. -/
theorem mem_vertexStar {hT : T.IsQuasiRegular} {v : M} {t : T.Tet} :
    t ∈ vertexStar hT v ↔ ∃ a, cornerPoint hT t a = v := by
  simp [vertexStar]

/-- The side `x` leads out of the star of the point `v`. -/
def IsFrontier (hT : T.IsQuasiRegular) (v : M) (x : T.Tet × Fin 4) : Prop :=
  x.1 ∈ vertexStar hT v ∧ (T.neighbourSide x.1 x.2).1 ∉ vertexStar hT v

/-- The point is opposite every frontier side of its star. -/
theorem IsFrontier.corner_eq {hT : T.IsQuasiRegular} {v : M} {x : T.Tet × Fin 4}
    (h : IsFrontier hT v x) : cornerPoint hT x.1 x.2 = v := by
  obtain ⟨b, hb⟩ := mem_vertexStar.1 h.1
  by_contra hne
  have hba : b ≠ x.2 := fun e => hne (e ▸ hb)
  exact h.2 (mem_vertexStar.2 ⟨_, (cornerPoint_neighbourSide hT hba).trans hb⟩)

/-- A tetrahedron of the star has one frontier side at most. -/
theorem IsFrontier.side_eq {hT : T.IsQuasiRegular} {v : M} {t : T.Tet} {a b : Fin 4}
    (ha : IsFrontier hT v (t, a)) (hb : IsFrontier hT v (t, b)) : a = b :=
  cornerPoint_injective hT t (ha.corner_eq.trans hb.corner_eq.symm)

/-- Frontier sides towards different tetrahedra are sides of different tetrahedra. -/
theorem IsFrontier.fst_ne {hT : T.IsQuasiRegular} {v : M} {x y : T.Tet × Fin 4}
    (hx : IsFrontier hT v x) (hy : IsFrontier hT v y)
    (h : (T.neighbourSide x.1 x.2).1 ≠ (T.neighbourSide y.1 y.2).1) : x.1 ≠ y.1 := by
  obtain ⟨t, a⟩ := x
  obtain ⟨t', b⟩ := y
  rintro rfl
  exact h (by rw [hx.side_eq hy])

/-- The point `v` is touched at the edge `e`: some face has this edge and `v` as its third
vertex. -/
def IsTouchedAt (hT : T.IsQuasiRegular) (v : M) (e : T.Edge) : Prop :=
  ∃ t a b c, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ edgeOf T t a b = e ∧ cornerPoint hT t c = v

/-- A point that is no end of an edge is touched at it if a tetrahedron of its star has the
edge. -/
theorem isTouchedAt_of_mem_vertexStar {hT : T.IsQuasiRegular} {v : M} {t : T.Tet}
    (ht : t ∈ vertexStar hT v) {a b : Fin 4} (hab : a ≠ b)
    (ha : cornerPoint hT t a ≠ v) (hb : cornerPoint hT t b ≠ v) :
    IsTouchedAt hT v (edgeOf T t a b) := by
  obtain ⟨c, hc⟩ := mem_vertexStar.1 ht
  exact ⟨t, a, b, c, hab, fun e => ha (e ▸ hc), fun e => hb (e ▸ hc), rfl, hc⟩

/-- If a point that is no end of an edge is not touched at it, two different tetrahedra at that
edge are outside its star. -/
theorem exists_two_notMem_vertexStar {hT : T.IsQuasiRegular} {v : M} {e : T.Edge}
    (hend : v ∉ edgeEnds hT e)
    (he : ¬ IsTouchedAt hT v e) :
    ∃ t u, t ≠ u ∧ t ∉ vertexStar hT v ∧ u ∉ vertexStar hT v := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  obtain ⟨u, s, hut, hu⟩ := exists_ne_edge_eq hT t ⟨{a, b}, Finset.card_pair hab⟩
  obtain ⟨c, d, hcd, hs⟩ := Finset.card_eq_two.1 s.2
  have key : ∀ w p q, p ≠ q → edgeOf T w p q = edgeOf T t a b → w ∉ vertexStar hT v := by
    intro w p q hpq hw hmem
    rw [← hw, edgeEnds_edgeOf hT hpq, Sym2.mem_iff, not_or] at hend
    exact he (hw ▸ isTouchedAt_of_mem_vertexStar hmem hpq (Ne.symm hend.1) (Ne.symm hend.2))
  refine ⟨t, u, hut.symm, key t a b hab rfl, key u c d hcd ?_⟩
  rw [edgeOf_eq hcd, edgeOf_eq hab, ← hu]
  exact congrArg (T.edge u) (Subtype.ext hs.symm)

/-- A vertex which is no end of an edge and is not touched at it has, for any tetrahedron outside
its star, a frontier side towards another tetrahedron; in particular it has a frontier side. -/
theorem exists_isFrontier_target_ne [PreconnectedSpace M] {hT : T.IsQuasiRegular} {v : M}
    (hv : (vertexStar hT v).Nonempty) {e : T.Edge}
    (hend : v ∉ edgeEnds hT e)
    (he : ¬ IsTouchedAt hT v e) {u : T.Tet} (hu : u ∉ vertexStar hT v) :
    ∃ x, IsFrontier hT v x ∧ (T.neighbourSide x.1 x.2).1 ≠ u := by
  obtain ⟨t, t', hne, ht, ht'⟩ := exists_two_notMem_vertexStar hend he
  obtain ⟨w, hw, hwu⟩ : ∃ w, w ∉ vertexStar hT v ∧ w ≠ u := by
    by_cases h : t = u
    · exact ⟨t', ht', h ▸ hne.symm⟩
    · exact ⟨t, ht, h⟩
  obtain ⟨s, hs, a, ha, hau⟩ := exists_cut_target_ne hT hv hu hw hwu
  exact ⟨(s, a), ⟨hs, ha⟩, hau⟩

/-- A vertex which is no end of an edge and is not touched at it has a frontier side other than
a given side. -/
theorem exists_isFrontier_side_ne [PreconnectedSpace M] {hT : T.IsQuasiRegular} {v : M}
    (hv : (vertexStar hT v).Nonempty) {e : T.Edge}
    (hend : v ∉ edgeEnds hT e)
    (he : ¬ IsTouchedAt hT v e) (x : T.Tet × Fin 4) :
    ∃ y, IsFrontier hT v y ∧ y ≠ x := by
  obtain ⟨t, -, -, ht, -⟩ := exists_two_notMem_vertexStar hend he
  obtain ⟨s, hs, a, ha, hax⟩ := exists_cut_side_ne hT hv ht x
  exact ⟨(s, a), ⟨hs, ha⟩, hax⟩

end SpineCalculus
