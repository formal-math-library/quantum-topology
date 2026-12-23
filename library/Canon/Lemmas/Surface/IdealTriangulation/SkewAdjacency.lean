/-
Lemmas on the skew-adjacency matrix of an ideal triangulation and on folded edges.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Lemmas.Surface.IdealVertex
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Folded edges and the skew-adjacency matrix

The skew-adjacency matrix of an ideal triangulation is the signed count of its corners.  The
signed adjacency matrix is its negative read at the edges that stand for the two given arcs: the
loop around a folded edge, and the edge itself otherwise.

* `Surface.skewAdjacency_apply_eq_neg`: the signed count of corners is skew-symmetric.
* `Surface.mem_enclosingEdges`, `Surface.enclosingEdges_eq_singleton`: the edges that stand for
  an edge; an edge that is not folded stands for itself.
* `Surface.IdealTriangulation.foldedCorners_eq_singleton`,
  `Surface.IdealTriangulation.enclosingEdges_of_side_eq`: an edge that is two consecutive sides
  of a face is folded at that corner only, and stands for the third side of the face.
* `Surface.IdealTriangulation.enclosingEdges_side_add_two`,
  `Surface.IdealTriangulation.card_enclosingEdges`: the third side of a self-folded triangle
  is not folded; exactly one edge stands for each edge.
* `Surface.IdealTriangulation.skewAdjacency_eq`,
  `Surface.IdealTriangulation.skewAdjacency_apply_eq_neg`: the matrix is the signed count of
  corners; its skew-symmetry.
* `Surface.IdealTriangulation.skewAdjacency_side_eq_zero`: a folded edge has a zero row.
* `Surface.IdealTriangulation.signedAdjacency_apply_of_enclosingEdges`: the entries of the
  signed adjacency matrix.
* `Surface.IdealTriangulation.not_isBoundaryVertex_of_side_eq`,
  `Surface.IdealTriangulation.side_injective_of_isBoundaryVertex`: the vertex inside a
  self-folded triangle is a puncture, so a triangulation all of whose vertices lie on the
  boundary has no self-folded triangle.
-/

namespace Surface

variable {F E : Type*} [Fintype F] [DecidableEq E]

/-- The corner `p` is one at which the edge `i` is folded exactly when the side that starts at
`p` and the next side of the same face both lie on `i`. -/
theorem mem_foldedCorners {side : F → Fin 3 → E} {i : E} {p : F × Fin 3} :
    p ∈ foldedCorners side i ↔ side p.1 p.2 = i ∧ side p.1 (p.2 + 1) = i := by
  simp [foldedCorners]

/-- The signed count of corners is skew-symmetric. -/
theorem skewAdjacency_apply_eq_neg (side : F → Fin 3 → E) (i j : E) :
    skewAdjacency side i j = -skewAdjacency side j i := by
  simp only [skewAdjacency, Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The edges that stand for `i`: the third sides of the faces two consecutive sides of which
lie on `i`, and `i` itself when there is no such face. -/
theorem mem_enclosingEdges {side : F → Fin 3 → E} {i e : E} :
    e ∈ enclosingEdges side i ↔
      (∃ f k, side f k = i ∧ side f (k + 1) = i ∧ side f (k + 2) = e) ∨
        ((∀ f k, side f k = i → side f (k + 1) ≠ i) ∧ e = i) := by
  by_cases h : (foldedCorners side i).Nonempty
  · rw [enclosingEdges, if_pos h, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_foldedCorners] at hp
      exact Or.inl ⟨p.1, p.2, hp.1, hp.2, rfl⟩
    · rintro (⟨f, k, h1, h2, rfl⟩ | ⟨h1, -⟩)
      · exact ⟨(f, k), mem_foldedCorners.2 ⟨h1, h2⟩, rfl⟩
      · obtain ⟨p, hp⟩ := h
        rw [mem_foldedCorners] at hp
        exact absurd hp.2 (h1 p.1 p.2 hp.1)
  · rw [enclosingEdges, if_neg h, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact Or.inr ⟨fun f k h1 h2 => h ⟨(f, k), mem_foldedCorners.2 ⟨h1, h2⟩⟩, rfl⟩
    · rintro (⟨f, k, h1, h2, -⟩ | ⟨-, h1⟩)
      · exact absurd ⟨(f, k), mem_foldedCorners.2 ⟨h1, h2⟩⟩ h
      · exact h1

omit [Fintype F] [DecidableEq E] in
/-- A map on `Fin 3` that takes different values at `k` and `k + 1` for every `k` is
injective. -/
theorem injective_of_forall_ne_add_one {g : Fin 3 → E} (h : ∀ k, g k ≠ g (k + 1)) :
    Function.Injective g := by
  have h3 : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  intro a b hab
  by_contra hne
  rcases h3 a b hne with h1 | h1
  · exact h a (by rw [← h1]; exact hab)
  · exact h b (by rw [← h1]; exact hab.symm)

/-- An edge that is never two consecutive sides of a face stands for itself. -/
theorem enclosingEdges_eq_singleton {side : F → Fin 3 → E} {i : E}
    (h : ∀ f k, side f k = i → side f (k + 1) ≠ i) : enclosingEdges side i = {i} := by
  have h0 : ¬ (foldedCorners side i).Nonempty := by
    rintro ⟨p, hp⟩
    rw [mem_foldedCorners] at hp
    exact h p.1 p.2 hp.1 hp.2
  rw [enclosingEdges, if_neg h0]

/-- In a labelling whose faces have three different sides every edge stands for itself. -/
theorem enclosingEdges_eq_singleton_of_injective {side : F → Fin 3 → E}
    (h : ∀ f, Function.Injective (side f)) (i : E) : enclosingEdges side i = {i} := by
  refine enclosingEdges_eq_singleton fun f k h1 h2 => ?_
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  exact h3 k (h f (h1.trans h2.symm))

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The skew-adjacency matrix of an ideal triangulation is the signed count of corners of the
labelling of the sides of its faces. -/
theorem skewAdjacency_eq : T.skewAdjacency = Surface.skewAdjacency T.side :=
  rfl

/-- An edge that is the sides `k` and `k + 1` of the face `f` is folded at the corner `(f, k)`
and at no other corner. -/
theorem foldedCorners_eq_singleton {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    foldedCorners T.side (T.side f k) = {(f, k)} := by
  have h3 : ∀ k : Fin 3, k ≠ k + 1 ∧ k + 1 + 1 ≠ k ∧ k + 1 + 1 ≠ k + 1 := by decide
  ext p
  rw [mem_foldedCorners, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases T.side_le_two p (f, k) (f, k + 1) h1 h with h4 | h4 | h4
    · exact h4
    · exact absurd (congrArg Prod.snd h4) (h3 k).1
    · exfalso
      rcases T.side_le_two (p.1, p.2 + 1) (f, k) (f, k + 1) h2 h with h5 | h5 | h5
      · have h6 : p.2 + 1 = k := congrArg Prod.snd h5
        have h7 : p.2 = k + 1 := congrArg Prod.snd h4
        rw [h7] at h6
        exact (h3 k).2.1 h6
      · exact (h3 k).1 (congrArg Prod.snd h5)
      · have h6 : p.2 + 1 = k + 1 := congrArg Prod.snd h5
        have h7 : p.2 = k + 1 := congrArg Prod.snd h4
        rw [h7] at h6
        exact (h3 k).2.2 h6
  · rintro rfl
    exact ⟨rfl, h.symm⟩

/-- An edge that is the sides `k` and `k + 1` of the face `f` stands for the third side of `f`,
the loop around it. -/
theorem enclosingEdges_of_side_eq {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    enclosingEdges T.side (T.side f k) = {T.side f (k + 2)} := by
  have h0 : (foldedCorners T.side (T.side f k)).Nonempty := by
    rw [T.foldedCorners_eq_singleton h]
    exact Finset.singleton_nonempty _
  rw [enclosingEdges, if_pos h0, T.foldedCorners_eq_singleton h, Finset.image_singleton]

omit [Fintype F] [DecidableEq E] in
/-- The third side of a self-folded triangle is a different edge from the folded one. -/
theorem side_add_two_ne_of_side_eq {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    T.side f (k + 2) ≠ T.side f k := by
  have h3 : ∀ k : Fin 3, k + 2 ≠ k ∧ k ≠ k + 1 ∧ k + 2 ≠ k + 1 := by decide
  intro h1
  rcases T.side_le_two (f, k + 2) (f, k) (f, k + 1) h1 h with h4 | h4 | h4
  · exact (h3 k).1 (congrArg Prod.snd h4)
  · exact (h3 k).2.1 (congrArg Prod.snd h4)
  · exact (h3 k).2.2 (congrArg Prod.snd h4)

/-- The third side of a self-folded triangle, the loop, is not folded: it stands for itself. -/
theorem enclosingEdges_side_add_two {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1)) :
    enclosingEdges T.side (T.side f (k + 2)) = {T.side f (k + 2)} := by
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  refine enclosingEdges_eq_singleton fun g m h1 h2 => ?_
  -- the edge `side f (k + 2)` would be a side three times
  rcases T.side_le_two (g, m) (g, m + 1) (f, k + 2) (h1.trans h2.symm) h2 with h4 | h4 | h4
  · exact h3 m (congrArg Prod.snd h4)
  · -- `(g, m + 1) = (f, k + 2)`, so `(g, m) = (f, k + 1)`, a side on the folded edge
    have hg : g = f := congrArg Prod.fst h4
    have hm : m + 1 = k + 2 := congrArg Prod.snd h4
    have hm' : m = k + 1 := by
      have h5 : ∀ m k : Fin 3, m + 1 = k + 2 → m = k + 1 := by decide
      exact h5 m k hm
    subst hg hm'
    exact T.side_add_two_ne_of_side_eq h (h1.symm.trans h.symm)
  · -- `(g, m) = (f, k + 2)`, so `(g, m + 1) = (f, k)`, a side on the folded edge
    have hg : g = f := congrArg Prod.fst h4
    have hm : m = k + 2 := congrArg Prod.snd h4
    subst hg hm
    have h5 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    rw [h5 k] at h2
    exact T.side_add_two_ne_of_side_eq h h2.symm

/-- In an ideal triangulation exactly one edge stands for a given edge: an edge is folded in at
most one triangle, so the loop around it is well defined. -/
theorem card_enclosingEdges (i : E) : (enclosingEdges T.side i).card = 1 := by
  by_cases h : ∃ f k, T.side f k = i ∧ T.side f (k + 1) = i
  · obtain ⟨f, k, h1, h2⟩ := h
    have h3 := T.enclosingEdges_of_side_eq (h1.trans h2.symm)
    rw [h1] at h3
    rw [h3, Finset.card_singleton]
  · rw [enclosingEdges_eq_singleton fun f k h1 h2 => h ⟨f, k, h1, h2⟩, Finset.card_singleton]

/-- The skew-adjacency matrix of an ideal triangulation is skew-symmetric. -/
theorem skewAdjacency_apply_eq_neg (i j : E) : T.skewAdjacency i j = -T.skewAdjacency j i :=
  Surface.skewAdjacency_apply_eq_neg T.side i j

/-- The entry of the signed adjacency matrix at the arcs `i`, `j` is the negative of the signed
count of corners at the edges that stand for `i` and for `j`. -/
theorem signedAdjacency_apply_of_enclosingEdges {i j : {e : E // ¬ T.IsBoundaryEdge e}}
    {e e' : E} (hi : enclosingEdges T.side i = {e}) (hj : enclosingEdges T.side j = {e'}) :
    T.signedAdjacency i j = -T.skewAdjacency e e' := by
  simp only [signedAdjacency, Matrix.of_apply, hi, hj, Finset.sum_singleton]

/-- A folded edge has a zero row in the skew-adjacency matrix: if the sides `k` and `k + 1` of
the face `f` lie on one edge, the three corners of `f` cancel, and the edge is a side of no
other face. -/
theorem skewAdjacency_side_eq_zero {f : F} {k : Fin 3} (h : T.side f k = T.side f (k + 1))
    (j : E) : T.skewAdjacency (T.side f k) j = 0 := by
  have hside : ∀ g m, T.side g m = T.side f k → g = f := by
    intro g m hg
    have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
    rcases T.side_le_two (g, m) (f, k) (f, k + 1) hg h with h1 | h1 | h1
    · exact congrArg Prod.fst h1
    · exact absurd (congrArg Prod.snd h1) (h3 k)
    · exact congrArg Prod.fst h1
  simp only [skewAdjacency_eq, Surface.skewAdjacency, Matrix.of_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  by_cases hg : g = f
  · subst hg
    have key : ∀ a b c : E, a = b →
        ((if a = a ∧ b = j then (1 : ℤ) else 0) - (if a = j ∧ b = a then 1 else 0))
        + ((if b = a ∧ c = j then 1 else 0) - (if b = j ∧ c = a then 1 else 0))
        + ((if c = a ∧ a = j then 1 else 0) - (if c = j ∧ a = a then 1 else 0)) = 0 := by
      intro a b c hab
      split_ifs <;> grind
    have e : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k := by decide
    rw [← Equiv.sum_comp (Equiv.addLeft k) fun m : Fin 3 =>
      ((if T.side g m = T.side g k ∧ T.side g (m + 1) = j then (1 : ℤ) else 0) -
        (if T.side g m = j ∧ T.side g (m + 1) = T.side g k then 1 else 0)), Fin.sum_univ_three]
    simp only [Equiv.coe_addLeft, add_zero, (e k).1, (e k).2]
    simpa using key _ _ (T.side g (k + 2)) h
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg fun h1 => hg (hside g m h1.1), if_neg fun h1 => hg (hside g (m + 1) h1.2)]
    rfl

omit [Fintype F] [DecidableEq E] in
/-- The vertex inside a self-folded triangle is a puncture: if the sides `k` and `k + 1` of the
face `f` lie on the same edge, the ideal vertex at the corner `k + 1`, where the two sides meet,
does not lie on the boundary. -/
theorem not_isBoundaryVertex_of_side_eq {f : F} {k : Fin 3}
    (h : T.side f k = T.side f (k + 1)) : ¬ T.IsBoundaryVertex (T.vertex f (k + 1)) := by
  have h3 : ∀ k : Fin 3, k ≠ k + 1 ∧ k + 1 + 2 = k := by decide
  have h3' : ∀ m k : Fin 3, m + 2 = k → m = k + 1 := by decide
  -- a corner on the folded edge is `(f, k)` or `(f, k + 1)`
  have hside : ∀ p : F × Fin 3, T.side p.1 p.2 = T.side f k → p = (f, k) ∨ p = (f, k + 1) := by
    intro p hp
    rcases T.side_le_two p (f, k) (f, k + 1) hp h with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd (congrArg Prod.snd h1) (h3 k).1
    · exact Or.inr h1
  -- the corner `(f, k + 1)` is glued to itself only
  have hstep : ∀ p q : F × Fin 3, CornerGlued T.side p q → (p = (f, k + 1) ↔ q = (f, k + 1)) := by
    rintro p q ⟨hne, hs⟩
    constructor
    · rintro rfl
      rcases hside (q.1, q.2 + 2) (hs.symm.trans h.symm) with h1 | h1
      · have e1 : q.1 = f := congrArg Prod.fst h1
        have e2 : q.2 + 2 = k := congrArg Prod.snd h1
        exact Prod.ext e1 (h3' q.2 k e2)
      · exact absurd h1.symm hne
    · rintro rfl
      have hs' : T.side p.1 p.2 = T.side f k := by rw [hs, (h3 k).2]
      rcases hside p hs' with h1 | h1
      · exact absurd (by rw [h1, (h3 k).2]) hne
      · exact h1
  have hclass : ∀ p q : F × Fin 3, Relation.EqvGen (CornerGlued T.side) p q →
      (p = (f, k + 1) ↔ q = (f, k + 1)) := by
    intro p q hpq
    induction hpq with
    | rel _ _ hr => exact hstep _ _ hr
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  rintro ⟨g, m, hb, hv | hv⟩
  · have h1 : (g, m) = (f, k + 1) :=
      (hclass _ _ (T.vertex_eq_vertex_iff.1 hv)).2 rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 : ((g, k) : F × Fin 3) = (g, k + 1) := hb.unique h rfl
    exact (h3 k).1 (congrArg Prod.snd h2)
  · have h1 : (g, m + 1) = (f, k + 1) :=
      (hclass _ _ (T.vertex_eq_vertex_iff.1 hv)).2 rfl
    obtain ⟨rfl, hm⟩ := Prod.mk.inj h1
    have hm' : m = k := add_right_cancel hm
    subst hm'
    have h2 : ((g, m) : F × Fin 3) = (g, m + 1) := hb.unique rfl h.symm
    exact (h3 m).1 (congrArg Prod.snd h2)

omit [Fintype F] [DecidableEq E] in
/-- An ideal triangulation all of whose ideal vertices lie on the boundary has no self-folded
triangle: the three sides of every face lie on three different edges. -/
theorem side_injective_of_isBoundaryVertex (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v) (f : F) :
    Function.Injective (T.side f) :=
  injective_of_forall_ne_add_one fun _ h => T.not_isBoundaryVertex_of_side_eq h (hT _)

end IdealTriangulation

end Surface
