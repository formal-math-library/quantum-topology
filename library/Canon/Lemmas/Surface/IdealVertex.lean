/-
Lemmas on the ideal vertices of an ideal triangulation and on its connected components.
-/
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Logic.Relation

/-!
# Ideal vertices and connected components of an ideal triangulation

* `Surface.reflTransGen_iff_of_rank`: the reflexive transitive closure of a relation that raises
  a rank by one.
* `Surface.cornerGlued_of_side_eq`: two glued sides identify their ends crosswise.
* `Surface.IdealTriangulation.vertex_eq_vertex_iff`, `exists_vertex_eq`, `Vertex.lift`: the
  ideal vertices as a quotient of the set of corners.
* `Surface.FaceLinked`: two faces have sides with the same label; its reflexive transitive
  closure describes the components of the dual graph of a side labelling.
* `Surface.IdealTriangulation.isClopen_iUnion_faceSet`: a union of faces that is closed under
  passing to linked faces is open and closed in the surface.
* `Surface.IdealTriangulation.connectedComponent_subset_iUnion_faceSet`: the connected component
  of a point of a face lies in the union of the faces joined to that face by chains of linked
  faces.
* `Surface.IdealTriangulation.exists_vertex_ne_of_nontrivial_vertexSet`,
  `exists_boundary_end_of_isBoundaryVertex`: the hypotheses "at least two ideal vertices in every
  connected component" and "every ideal vertex lies on the boundary" in terms of corners.
-/

open Topology

namespace Surface

variable {F E : Type*}

/-- A relation that keeps a label and raises a rank by one, such that every element of nonzero
rank has a predecessor and an element is determined by its label and its rank: its reflexive
transitive closure relates `a` to `b` exactly when they have the same label and the rank of `a`
is at most the rank of `b`.  This decides, for instance, which corners follow which around the
vertices of a triangulation whose vertices lie on the boundary. -/
theorem reflTransGen_iff_of_rank {α β : Type*} {r : α → α → Prop} (v : α → β) (rk : α → ℕ)
    (h1 : ∀ a b, r a b → v a = v b ∧ rk b = rk a + 1) (h2 : ∀ b, rk b ≠ 0 → ∃ a, r a b)
    (h3 : ∀ a b, v a = v b → rk a = rk b → a = b) (a b : α) :
    Relation.ReflTransGen r a b ↔ v a = v b ∧ rk a ≤ rk b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, le_rfl⟩
    | tail _ hbc ih =>
      obtain ⟨h4, h5⟩ := h1 _ _ hbc
      exact ⟨ih.1.trans h4, by omega⟩
  · rintro ⟨hv, hle⟩
    obtain ⟨n, hn⟩ : ∃ n, rk b = rk a + n := ⟨rk b - rk a, by omega⟩
    clear hle
    induction n generalizing b with
    | zero => rw [h3 a b hv (by omega)]
    | succ n ih =>
      obtain ⟨b₀, hb₀⟩ := h2 b (by omega)
      obtain ⟨h4, h5⟩ := h1 _ _ hb₀
      exact Relation.ReflTransGen.tail (ih b₀ (hv.trans h4.symm) (by omega)) hb₀

/-- In `Fin 3`, adding `1` and then `2` gives back the same element. -/
theorem fin_three_add_one_add_two (l : Fin 3) : l + 1 + 2 = l := by
  fin_cases l <;> rfl

/-- In `Fin 3`, adding `2` and then `1` gives back the same element. -/
theorem fin_three_add_two_add_one' (l : Fin 3) : l + 2 + 1 = l := by
  fin_cases l <;> rfl

/-- When the side `k` of `f` and the side `l` of `g` are different sides with the same label,
the start of the first is glued to the end of the second: the corner `(f, k)` is related to the
corner `(g, l + 1)`. -/
theorem cornerGlued_of_side_eq (side : F → Fin 3 → E) {f g : F} {k l : Fin 3}
    (h : side f k = side g l) (hne : (f, k) ≠ (g, l)) : CornerGlued side (f, k) (g, l + 1) := by
  refine ⟨?_, ?_⟩
  · simpa only [fin_three_add_one_add_two] using hne
  · simpa only [fin_three_add_one_add_two] using h

/-- The relation `Surface.CornerGlued` in terms of the side that ends at the second corner. -/
theorem cornerGlued_iff (side : F → Fin 3 → E) (p q : F × Fin 3) :
    CornerGlued side p q ↔ ∃ l : Fin 3, q.2 = l + 1 ∧ (p.1, p.2) ≠ (q.1, l) ∧
      side p.1 p.2 = side q.1 l := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.2 + 2, (fin_three_add_two_add_one' q.2).symm, h1, h2⟩
  · rintro ⟨l, hl, h1, h2⟩
    have : q.2 + 2 = l := by rw [hl, fin_three_add_one_add_two]
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

/-- Two faces are *linked* by a side labelling when a side of the first and a side of the second
carry the same label.  A face is linked to itself. -/
def FaceLinked (side : F → Fin 3 → E) (f g : F) : Prop :=
  ∃ k l : Fin 3, side f k = side g l

/-- Every face is linked to itself. -/
theorem FaceLinked.refl (side : F → Fin 3 → E) (f : F) : FaceLinked side f f :=
  ⟨0, 0, rfl⟩

/-- Being linked is symmetric. -/
theorem FaceLinked.symm {side : F → Fin 3 → E} {f g : F} (h : FaceLinked side f g) :
    FaceLinked side g f := by
  obtain ⟨k, l, h⟩ := h
  exact ⟨l, k, h.symm⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Two corners give the same ideal vertex exactly when they are related by the equivalence
relation that the gluing of corners generates. -/
theorem vertex_eq_vertex_iff {f g : F} {k m : Fin 3} :
    T.vertex f k = T.vertex g m ↔ Relation.EqvGen (CornerGlued T.side) (f, k) (g, m) :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- Every ideal vertex is the vertex of some face at some corner. -/
theorem exists_vertex_eq (v : T.Vertex) : ∃ f k, T.vertex f k = v := by
  induction v using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

/-- Glued sides have their ends identified crosswise: if the side `k` of `f` and the side `l` of
`g` are different sides with the same label, the start of each is the end of the other. -/
theorem vertex_eq_of_side_eq {f g : F} {k l : Fin 3} (h : T.side f k = T.side g l)
    (hne : (f, k) ≠ (g, l)) :
    T.vertex f k = T.vertex g (l + 1) ∧ T.vertex f (k + 1) = T.vertex g l :=
  ⟨Quot.sound (cornerGlued_of_side_eq T.side h hne),
    (Quot.sound (cornerGlued_of_side_eq T.side h.symm (Ne.symm hne))).symm⟩

/-- A labelling of the corners that takes the same value on glued corners is a function of the
ideal vertices. -/
def Vertex.lift {V : Type*} (lbl : F × Fin 3 → V)
    (h : ∀ p q, CornerGlued T.side p q → lbl p = lbl q) : T.Vertex → V :=
  Quot.lift lbl h

/-- The value of a lifted labelling at the vertex of a corner. -/
@[simp]
theorem Vertex.lift_vertex {V : Type*} (lbl : F × Fin 3 → V)
    (h : ∀ p q, CornerGlued T.side p q → lbl p = lbl q) (f : F) (k : Fin 3) :
    Vertex.lift T lbl h (T.vertex f k) = lbl (f, k) :=
  rfl

/-- Two corners with different values of a labelling that is constant on glued corners are
different ideal vertices. -/
theorem vertex_ne_of_label {V : Type*} (lbl : F × Fin 3 → V)
    (h : ∀ p q, CornerGlued T.side p q → lbl p = lbl q) {f g : F} {k m : Fin 3}
    (hne : lbl (f, k) ≠ lbl (g, m)) : T.vertex f k ≠ T.vertex g m :=
  fun he => hne (congrArg (Vertex.lift T lbl h) he)

/-- Every face is a non-empty subset of the surface. -/
theorem faceSet_nonempty (f : F) : (T.faceSet f).Nonempty :=
  ⟨_, ⟨⟨_, sideZero_mem (t := 1 / 2) (by norm_num) (by norm_num)⟩, rfl⟩⟩

/-- If two faces have a point of the surface in common, they are linked. -/
theorem faceLinked_of_faceMap_eq {f g : F} {x y : idealTriangle}
    (h : T.faceMap f x = T.faceMap g y) : FaceLinked T.side f g := by
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, -⟩ | ⟨k, l, -, hs, -⟩
  · exact FaceLinked.refl _ _
  · exact ⟨k, l, hs⟩

/-- Let `A` be a set of faces containing every face linked to one of its members.  A point of a
face lies in the union of the faces of `A` only if the face belongs to `A`. -/
theorem faceMap_mem_iUnion_faceSet_iff {A : Set F}
    (hA : ∀ f ∈ A, ∀ g, FaceLinked T.side f g → g ∈ A) (g : F) (x : idealTriangle) :
    T.faceMap g x ∈ ⋃ f ∈ A, T.faceSet f ↔ g ∈ A := by
  constructor
  · intro h
    obtain ⟨f, hf, y, hy⟩ := Set.mem_iUnion₂.1 h
    exact hA f hf g (T.faceLinked_of_faceMap_eq hy)
  · intro h
    exact Set.mem_iUnion₂.2 ⟨g, h, x, rfl⟩

/-- A union of faces that contains every face linked to one of its members is open. -/
theorem isOpen_iUnion_faceSet {A : Set F}
    (hA : ∀ f ∈ A, ∀ g, FaceLinked T.side f g → g ∈ A) : IsOpen (⋃ f ∈ A, T.faceSet f) := by
  rw [← T.toHomeomorph.isOpen_preimage, IdealRealization.isOpen_iff]
  intro g
  by_cases hg : g ∈ A
  · convert isOpen_univ
    exact Set.eq_univ_of_forall fun x => (T.faceMap_mem_iUnion_faceSet_iff hA g x).2 hg
  · convert isOpen_empty
    exact Set.eq_empty_of_forall_notMem fun x hx =>
      hg ((T.faceMap_mem_iUnion_faceSet_iff hA g x).1 hx)

/-- A union of faces that contains every face linked to one of its members is open and closed in
the surface. -/
theorem isClopen_iUnion_faceSet {A : Set F}
    (hA : ∀ f ∈ A, ∀ g, FaceLinked T.side f g → g ∈ A) : IsClopen (⋃ f ∈ A, T.faceSet f) := by
  refine ⟨?_, T.isOpen_iUnion_faceSet hA⟩
  have hAc : ∀ f ∈ Aᶜ, ∀ g, FaceLinked T.side f g → g ∈ Aᶜ :=
    fun f hf g hfg hg => hf (hA g hg f hfg.symm)
  have hcompl : (⋃ f ∈ A, T.faceSet f)ᶜ = ⋃ f ∈ Aᶜ, T.faceSet f := by
    ext s
    obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq s
    rw [Set.mem_compl_iff, T.faceMap_mem_iUnion_faceSet_iff hA,
      T.faceMap_mem_iUnion_faceSet_iff hAc, Set.mem_compl_iff]
  rw [← isOpen_compl_iff, hcompl]
  exact T.isOpen_iUnion_faceSet hAc

/-- The connected component of a point of the face `f` is contained in the union of the faces
that are joined to `f` by a chain of linked faces. -/
theorem connectedComponent_subset_iUnion_faceSet {f : F} {s : S} (hs : s ∈ T.faceSet f) :
    connectedComponent s ⊆
      ⋃ g ∈ {g | Relation.ReflTransGen (FaceLinked T.side) f g}, T.faceSet g := by
  refine IsClopen.connectedComponent_subset (T.isClopen_iUnion_faceSet ?_) ?_
  · intro g hg g' hgg'
    exact Relation.ReflTransGen.tail hg hgg'
  · exact Set.mem_iUnion₂.2 ⟨f, Relation.ReflTransGen.refl, hs⟩

/-- A face that meets the connected component of a point of the face `f` is joined to `f` by a
chain of linked faces. -/
theorem reflTransGen_faceLinked_of_inter_connectedComponent {f g : F} {s : S}
    (hs : s ∈ T.faceSet f) (h : (T.faceSet g ∩ connectedComponent s).Nonempty) :
    Relation.ReflTransGen (FaceLinked T.side) f g := by
  obtain ⟨y, ⟨x, rfl⟩, hy⟩ := h
  have hA : ∀ g ∈ {g | Relation.ReflTransGen (FaceLinked T.side) f g}, ∀ g',
      FaceLinked T.side g g' → g' ∈ {g | Relation.ReflTransGen (FaceLinked T.side) f g} :=
    fun g hg g' hgg' => Relation.ReflTransGen.tail hg hgg'
  exact (T.faceMap_mem_iUnion_faceSet_iff hA g x).1
    (T.connectedComponent_subset_iUnion_faceSet hs hy)

/-- If the ideal vertices adjacent to every connected component of the surface are at least two,
then for every face `f` there are two corners, of faces joined to `f` by chains of linked faces,
that are different ideal vertices. -/
theorem exists_vertex_ne_of_nontrivial_vertexSet
    (h2 : ∀ s : S, (T.vertexSet (connectedComponent s)).Nontrivial) (f : F) :
    ∃ (g g' : F) (k l : Fin 3), Relation.ReflTransGen (FaceLinked T.side) f g ∧
      Relation.ReflTransGen (FaceLinked T.side) f g' ∧ T.vertex g k ≠ T.vertex g' l := by
  obtain ⟨s, hs⟩ := T.faceSet_nonempty f
  obtain ⟨v, ⟨g, k, hg, rfl⟩, v', ⟨g', l, hg', rfl⟩, hne⟩ := h2 s
  exact ⟨g, g', k, l, T.reflTransGen_faceLinked_of_inter_connectedComponent hs hg,
    T.reflTransGen_faceLinked_of_inter_connectedComponent hs hg', hne⟩

/-- If every ideal vertex lies on the boundary, then every corner is related, by the equivalence
relation that the gluing of corners generates, to the start or to the end of a side whose label
is the label of no other side. -/
theorem exists_boundary_end_of_isBoundaryVertex (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    (c : F × Fin 3) :
    ∃ (f : F) (k : Fin 3), (∃! p : F × Fin 3, T.side p.1 p.2 = T.side f k) ∧
      (Relation.EqvGen (CornerGlued T.side) (f, k) c ∨
        Relation.EqvGen (CornerGlued T.side) (f, k + 1) c) := by
  obtain ⟨f, k, hb, h⟩ := hT (T.vertex c.1 c.2)
  exact ⟨f, k, hb, h.imp Quot.eqvGen_exact Quot.eqvGen_exact⟩

end IdealTriangulation

end Surface
