import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SubdivisionSide

/-!
# Nested pairs in ordered tetrahedra

A point with positive weight on two nested faces lies in a tetrahedron, ordered by its
coordinates, of which they are two initial segments, and there the heights of the two sides are
linear in the coordinates.

## Main results

* `Canon.exists_ordered_of_pos`, `Canon.exists_ordered_of_lt`
* `Canon.sideHeight_ordered`
-/

noncomputable section

open Finset Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {s t q : Finset E} {x : E}

/-- A point with positive weight on two nested faces, of which the second has one vertex more,
has them as consecutive initial segments of its ordered tetrahedron. -/
theorem exists_ordered_of_pos (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
    (hx : x ∈ K.space) (hs : s ∈ K.faces) (ht : t ∈ K.faces) {i j : Fin 4}
    (hi : s.card = i + 1) (hj : t.card = j + 1) (hsx : 0 < faceWeight hK s x)
    (htx : 0 < faceWeight hK t x) :
    ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p ∈ K.faces ∧
      x ∈ convexHull ℝ (univ.image p : Set E) ∧ Antitone ((bary K · x) ∘ p) ∧
      listPrefix p i = s ∧ listPrefix p j = t := by
  obtain ⟨p, hp, hpK, hxp, hb⟩ := exists_ordered_of_mem_space hK hpure hx
  have key : ∀ (r : Finset E) (k : Fin 4), r ∈ K.faces → r.card = k + 1 →
      0 < faceWeight hK r x → listPrefix p k = r := by
    intro r k hr hk hrx
    by_contra hne
    refine hrx.ne' ((faceWeight_of_ordered hK hp hpK hxp hb).2 r hr fun m hm ↦ hne ?_)
    rw [hm, card_listPrefix hp] at hk
    rw [hm, show m = k from Fin.ext (by omega)]
  exact ⟨p, hp, hpK, hxp, hb, key s i hs hi hsx, key t j ht hj htx⟩

omit hK in
/-- A point of a tetrahedron with coordinates larger on a face than on the rest of a larger
face, and there than outside it, has them as initial segments of an ordering. -/
theorem exists_ordered_of_lt (hqc : q.card = 4) (hst : s ⊆ t) (htq : t ⊆ q) {i j : Fin 4}
    (hi : s.card = i + 1) (hj : t.card = j + 1)
    (hlt : ∀ v ∈ s, ∀ u ∈ q \ s, bary K u x < bary K v x)
    (hlt' : ∀ v ∈ t, ∀ u ∈ q \ t, bary K u x < bary K v x) :
    ∃ p : Fin 4 → E, Function.Injective p ∧ univ.image p = q ∧
      Antitone ((bary K · x) ∘ p) ∧ listPrefix p i = s ∧ listPrefix p j = t := by
  obtain ⟨p, hp, rfl, hb⟩ := exists_sorted hqc (bary K · x)
  refine ⟨p, hp, rfl, hb, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := exists_prefix_eq hp (hst.trans htq) (card_pos.1 (by omega)) hb hlt
    rw [card_listPrefix hp] at hi
    rw [show i = m from Fin.ext (by omega)]
  · obtain ⟨m, rfl⟩ := exists_prefix_eq hp htq (card_pos.1 (by omega)) hb hlt'
    rw [card_listPrefix hp] at hj
    rw [show j = m from Fin.ext (by omega)]

/-- In an ordered tetrahedron the heights of the two sides are linear in the coordinates. -/
theorem sideHeight_ordered [FiniteDimensional ℝ E] {p : Fin 4 → E} (hp : Function.Injective p)
    (hpK : univ.image p ∈ K.faces) {x : K.space}
    (hx : (x : E) ∈ convexHull ℝ (univ.image p : Set E))
    (hb : Antitone ((bary K · (x : E)) ∘ p)) :
    sideHeight hK 1 x = 3 * bary K (p 2) x + bary K (p 3) x ∧
      sideHeight hK 3 x = bary K (p 0) x + bary K (p 1) x - 2 * bary K (p 2) x := by
  have hsum := (bary_spec hpK hx).2.2.1
  rw [sum_image fun _ _ _ _ h ↦ hp h, Fin.sum_univ_four] at hsum
  have key : ∀ k : ℕ, ∑ r ∈ sideFaces hK k, faceWeight hK r x =
      ∑ r ∈ hK.toFinset, faceWeight hK r x • if r.card = k ∨ r.card = k + 1 then (1 : ℝ) else 0 :=
    fun k ↦ by simp [sideFaces, sum_filter]
  constructor <;>
  · rw [sideHeight_apply, key, sum_faceWeight_ordered hK hp hpK hx hb, Fin.sum_univ_four]
    simp [card_listPrefix hp, (faceWeight_of_ordered hK hp hpK hx hb).1]
    linarith

end Canon
