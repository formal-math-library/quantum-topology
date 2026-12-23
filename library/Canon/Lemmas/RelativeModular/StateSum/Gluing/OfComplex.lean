/-
The gluing of an oriented closed complex of tetrahedra.
-/
import Canon.Lemmas.RelativeModular.StateSum.Gluing.Relabel
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.EquivFin

/-!
# Gluings of oriented simplicial complexes

An oriented closed complex of tetrahedra is a finite family of positively ordered tetrahedra on a
vertex type, no two with the same vertices, such that each triangle is in exactly two of them,
with opposite orientations. It gives a gluing whose edges are the pairs and whose faces are the
triples of vertices that occur. An isomorphism of complexes, in particular another choice of the
positive orders, relabels the gluing, so it keeps the state sum.

## Main definitions

* `RelativeModular.TetComplex`, `TetComplex.toGluing`.
* `RelativeModular.TetComplex.Hom`: an isomorphism of complexes.
* `RelativeModular.TetComplex.Hom.relabelling`.

## Main results

* `RelativeModular.SixJSystem.gluingValue_hom`: isomorphic complexes have the same value.
-/

namespace RelativeModular

universe u₁ u₂ w₁ w

/-- The standard boundary of a face has three different vertices. -/
theorem faceFrame_injective : ∀ a, Function.Injective (faceFrame a) := by
  decide

/-- The standard boundary of a face has every vertex but the opposite one. -/
theorem exists_faceFrame_eq : ∀ {a b : Fin 4}, b ≠ a → ∃ i, faceFrame a i = b := by
  decide

/-- Positively ordered tetrahedra on the vertices `V` forming a closed oriented complex: each
triangle is in exactly two tetrahedra, which induce opposite orientations on it. -/
structure TetComplex (V : Type) [DecidableEq V] where
  /-- The tetrahedra. -/
  Tet : Type
  /-- There are finitely many tetrahedra. -/
  [fintypeTet : Fintype Tet]
  /-- The vertices of a tetrahedron in a positive order. -/
  vertex : Tet → Fin 4 → V
  /-- A tetrahedron has four vertices. -/
  vertex_injective : ∀ t, Function.Injective (vertex t)
  /-- A tetrahedron is given by its vertices. -/
  eq_of_vertices : ∀ t t', (∀ a, ∃ b, vertex t' b = vertex t a) → t = t'
  /-- Every triangle has an opposite side. -/
  exists_opposite : ∀ t a, ∃ t' a' s, t' ≠ t ∧
    ∀ i, vertex t' (faceFrame a' (s - i)) = vertex t (faceFrame a i)
  /-- A triangle has no third side. -/
  eq_or_eq : ∀ p q r : Tet × Fin 4,
    Finset.univ.image (fun i => vertex p.1 (faceFrame p.2 i)) =
      Finset.univ.image (fun i => vertex q.1 (faceFrame q.2 i)) →
    Finset.univ.image (fun i => vertex p.1 (faceFrame p.2 i)) =
      Finset.univ.image (fun i => vertex r.1 (faceFrame r.2 i)) →
    p = q ∨ p = r ∨ q = r

namespace TetComplex

variable {V : Type} [DecidableEq V] (C : TetComplex V)

instance : Fintype C.Tet :=
  C.fintypeTet

/-- The vertices of a side. -/
def triangle (p : C.Tet × Fin 4) : Finset V :=
  Finset.univ.image fun i => C.vertex p.1 (faceFrame p.2 i)

/-- The side `q` is opposite to `p`, its vertex `s - i` at the vertex `i` of `p`. -/
def IsOpposite (p q : C.Tet × Fin 4) (s : Fin 3) : Prop :=
  ∀ i, C.vertex q.1 (faceFrame q.2 (s - i)) = C.vertex p.1 (faceFrame p.2 i)

variable {C} in
theorem IsOpposite.symm {p q : C.Tet × Fin 4} {s : Fin 3} (h : C.IsOpposite p q s) :
    C.IsOpposite q p s := fun i => by
  rw [← h (s - i), sub_sub_cancel]

variable {C} in
theorem IsOpposite.triangle_eq {p q : C.Tet × Fin 4} {s : Fin 3} (h : C.IsOpposite p q s) :
    C.triangle q = C.triangle p := by
  ext x
  simp only [triangle, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s - i, (h.symm i)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s - i, h i⟩

variable {C} in
theorem IsOpposite.unique {p q : C.Tet × Fin 4} {s s' : Fin 3} (h : C.IsOpposite p q s)
    (h' : C.IsOpposite p q s') : s = s' := by
  simpa using faceFrame_injective _ (C.vertex_injective _ ((h 0).trans (h' 0).symm))

/-- A side is given by its tetrahedron and its triangle. -/
theorem eq_of_triangle_eq {p q : C.Tet × Fin 4} (h : p.1 = q.1)
    (h' : C.triangle p = C.triangle q) : p = q := by
  obtain ⟨t, a⟩ := p
  obtain ⟨t', a'⟩ := q
  obtain rfl : t = t' := h
  by_contra hne
  have hne' : a ≠ a' := fun e => hne (by rw [e])
  obtain ⟨i, hi⟩ := exists_faceFrame_eq hne'.symm
  have hm : C.vertex t a' ∈ C.triangle (t, a') := h' ▸ Finset.mem_image.2 ⟨i, by simp, by rw [hi]⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
  exact (by decide : ∀ a j, faceFrame a j ≠ a) _ _ (C.vertex_injective t hj)

/-- The opposite side. -/
noncomputable def opposite (p : C.Tet × Fin 4) : C.Tet × Fin 4 :=
  ((C.exists_opposite p.1 p.2).choose, (C.exists_opposite p.1 p.2).choose_spec.choose)

/-- The matching of a side with the opposite one. -/
noncomputable def oppositeShift (p : C.Tet × Fin 4) : Fin 3 :=
  (C.exists_opposite p.1 p.2).choose_spec.choose_spec.choose

theorem isOpposite_opposite (p : C.Tet × Fin 4) :
    C.IsOpposite p (C.opposite p) (C.oppositeShift p) :=
  (C.exists_opposite p.1 p.2).choose_spec.choose_spec.choose_spec.2

theorem opposite_ne (p : C.Tet × Fin 4) : C.opposite p ≠ p := fun e =>
  (C.exists_opposite p.1 p.2).choose_spec.choose_spec.choose_spec.1 (congrArg Prod.fst e)

theorem eq_or_eq_opposite {p q : C.Tet × Fin 4} (h : C.triangle q = C.triangle p) :
    q = p ∨ q = C.opposite p := by
  rcases C.eq_or_eq p q (C.opposite p) h.symm (C.isOpposite_opposite p).triangle_eq.symm with
    h₁ | h₁ | h₁
  · exact .inl h₁.symm
  · exact absurd h₁.symm (C.opposite_ne p)
  · exact .inr h₁

/-- The edges: the pairs of vertices of one tetrahedron. -/
abbrev Edge : Type :=
  {e : Sym2 V // ∃ t a b, a ≠ b ∧ s(C.vertex t a, C.vertex t b) = e}

/-- The faces: the triples of vertices of one side. -/
abbrev Face : Type :=
  {T : Finset V // ∃ p, C.triangle p = T}

instance : Finite C.Edge :=
  Finite.of_surjective
    (fun p : {p : C.Tet × Fin 4 × Fin 4 // p.2.1 ≠ p.2.2} =>
      (⟨s(C.vertex p.1.1 p.1.2.1, C.vertex p.1.1 p.1.2.2), _, _, _, p.2, rfl⟩ : C.Edge))
    fun ⟨_, t, a, b, h, he⟩ => ⟨⟨(t, a, b), h⟩, Subtype.ext he⟩

instance : Finite C.Face :=
  Finite.of_surjective (fun p => (⟨C.triangle p, p, rfl⟩ : C.Face))
    fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩

/-- The edge between two different vertices of a tetrahedron. -/
def edgeOf (t : C.Tet) {a b : Fin 4} (h : a ≠ b) : C.Edge :=
  ⟨s(C.vertex t a, C.vertex t b), t, a, b, h, rfl⟩

/-- The first end of an edge in its direction `true`. -/
noncomputable def tail (e : C.Edge) : V :=
  (Quot.out e.1).1

/-- The second end of an edge in its direction `true`. -/
noncomputable def head (e : C.Edge) : V :=
  (Quot.out e.1).2

theorem tail_head (e : C.Edge) : s(C.tail e, C.head e) = e.1 :=
  Quot.out_eq e.1

theorem tail_ne_head (e : C.Edge) : C.tail e ≠ C.head e := by
  obtain ⟨_, t, a, b, h, rfl⟩ := e
  intro hth
  have hd : (s(C.vertex t a, C.vertex t b)).IsDiag := by
    have h' := C.tail_head ⟨_, t, a, b, h, rfl⟩
    dsimp only at h'
    rw [← h']
    exact hth
  exact h (C.vertex_injective t hd)

/-- The dart from a vertex of a tetrahedron to another; from a vertex to itself some dart. -/
noncomputable def dart (t : C.Tet) (a b : Fin 4) : C.Edge × Bool :=
  if h : a ≠ b then (C.edgeOf t h, decide (C.tail (C.edgeOf t h) = C.vertex t a))
  else (C.edgeOf t (show (0 : Fin 4) ≠ 1 by decide), true)

theorem dart_swap (t : C.Tet) {a b : Fin 4} (h : a ≠ b) :
    C.dart t b a = dartRev (C.dart t a b) := by
  have e : C.edgeOf t h.symm = C.edgeOf t h := Subtype.ext Sym2.eq_swap
  rw [dart, dart, dif_pos h, dif_pos h.symm, e, dartRev]
  refine Prod.ext rfl ?_
  have h₁ := C.tail_head (C.edgeOf t h)
  rcases Sym2.eq_iff.1 h₁ with ⟨h₂, -⟩ | ⟨h₂, -⟩
  · simp [h₂, (C.vertex_injective t).ne h]
  · simp [h₂, (C.vertex_injective t).ne h.symm]

/-- Pairs of the same vertices give the same dart. -/
theorem dart_congr {t t' : C.Tet} {a b a' b' : Fin 4} (h : a ≠ b) (h' : a' ≠ b')
    (ha : C.vertex t a = C.vertex t' a') (hb : C.vertex t b = C.vertex t' b') :
    C.dart t a b = C.dart t' a' b' := by
  have e : C.edgeOf t h = C.edgeOf t' h' := Subtype.ext (by simp [edgeOf, ha, hb])
  rw [dart, dart, dif_pos h, dif_pos h', e, ha]

/-- A chosen side at a face. -/
noncomputable def root (T : C.Face) : C.Tet × Fin 4 :=
  T.2.choose

theorem triangle_root (T : C.Face) : C.triangle (C.root T) = T.1 :=
  T.2.choose_spec

theorem triangle_opposite_root (T : C.Face) : C.triangle (C.opposite (C.root T)) = T.1 :=
  (C.isOpposite_opposite _).triangle_eq.trans (C.triangle_root T)

open Classical in
/-- The two sides of the faces. -/
noncomputable def sideEquiv : C.Face × Bool ≃ C.Tet × Fin 4 where
  toFun x := bif x.2 then C.opposite (C.root x.1) else C.root x.1
  invFun p := (⟨C.triangle p, p, rfl⟩, decide (p ≠ C.root ⟨C.triangle p, p, rfl⟩))
  left_inv := by
    rintro ⟨T, b⟩
    cases b
    · have e : (⟨C.triangle (C.root T), C.root T, rfl⟩ : C.Face) = T :=
        Subtype.ext (C.triangle_root T)
      simp [e]
    · have e : (⟨C.triangle (C.opposite (C.root T)), _, rfl⟩ : C.Face) = T :=
        Subtype.ext (C.triangle_opposite_root T)
      simp [e, C.opposite_ne]
  right_inv p := by
    by_cases h : p = C.root ⟨C.triangle p, p, rfl⟩
    · simp [← h]
    · simpa [h] using ((C.eq_or_eq_opposite (C.triangle_root ⟨C.triangle p, p, rfl⟩).symm
        ).resolve_left h).symm

/-- The gluing of the complex. -/
noncomputable def toGluing : Gluing where
  Edge := C.Edge
  Tet := C.Tet
  Face := C.Face
  fintypeEdge := Fintype.ofFinite _
  fintypeFace := Fintype.ofFinite _
  dart := C.dart
  dart_swap t _ _ h := C.dart_swap t h
  side := C.sideEquiv
  shift T := C.oppositeShift (C.root T)
  side_dart T i := by
    have hs := C.isOpposite_opposite (C.root T)
    refine C.dart_congr (fun e => ?_) (fun e => ?_) ?_ (hs i)
    · exact absurd (faceFrame_injective _ e) (by
        generalize C.oppositeShift (C.root T) - i = j
        revert j
        decide)
    · exact absurd (faceFrame_injective _ e) ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i)
    · rw [sub_sub]
      exact hs (i + 1)

/-- An isomorphism of complexes: a map of the vertices, one to one on those that occur, and a
matching of the tetrahedra with even renumberings. -/
structure Hom {V' : Type} [DecidableEq V'] (C : TetComplex V) (C' : TetComplex V') where
  /-- The map of the vertices. -/
  map : V → V'
  /-- It is one to one on the vertices that occur. -/
  map_injective : ∀ {t t' : C.Tet} {a b : Fin 4},
    map (C.vertex t a) = map (C.vertex t' b) → C.vertex t a = C.vertex t' b
  /-- The tetrahedra correspond. -/
  tet : C.Tet ≃ C'.Tet
  /-- The renumberings. -/
  perm : C.Tet → Equiv.Perm (Fin 4)
  /-- The turns of the frames. -/
  turn : C.Tet → Fin 4 → Fin 3
  /-- The renumberings are even. -/
  perm_faceFrame : ∀ t a j, perm t (faceFrame a j) = faceFrame (perm t a) (j + turn t a)
  /-- The vertices correspond. -/
  vertex_eq : ∀ t a, C'.vertex (tet t) (perm t a) = map (C.vertex t a)

namespace Hom

variable {C} {V' : Type} [DecidableEq V'] {C' : TetComplex V'} (g : Hom C C')

theorem triangle_eq (p : C.Tet × Fin 4) :
    C'.triangle (g.tet p.1, g.perm p.1 p.2) = (C.triangle p).image g.map := by
  rw [triangle, triangle, Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - g.turn p.1 p.2, ?_⟩
    rw [← g.vertex_eq, g.perm_faceFrame, sub_add_cancel]
  · rintro ⟨i, rfl⟩
    exact ⟨i + g.turn p.1 p.2, by rw [← g.perm_faceFrame, g.vertex_eq]⟩

theorem isOpposite {p q : C.Tet × Fin 4} {s : Fin 3} (h : C.IsOpposite p q s) :
    C'.IsOpposite (g.tet p.1, g.perm p.1 p.2) (g.tet q.1, g.perm q.1 q.2)
      (s + g.turn p.1 p.2 + g.turn q.1 q.2) := fun i => by
  have e₁ := g.perm_faceFrame p.1 p.2 (i - g.turn p.1 p.2)
  have e₂ := g.perm_faceFrame q.1 q.2 (s - (i - g.turn p.1 p.2))
  rw [sub_add_cancel] at e₁
  rw [show s - (i - g.turn p.1 p.2) + g.turn q.1 q.2 =
    s + g.turn p.1 p.2 + g.turn q.1 q.2 - i by abel] at e₂
  rw [← e₁, ← e₂, g.vertex_eq, g.vertex_eq, h]

/-- The edges correspond. -/
noncomputable def edgeEquiv : C.Edge ≃ C'.Edge :=
  Equiv.ofBijective
    (fun e => ⟨e.1.map g.map, by
      obtain ⟨t, a, b, h, he⟩ := e.2
      exact ⟨g.tet t, g.perm t a, g.perm t b, (g.perm t).injective.ne h, by
        rw [← he, Sym2.map_mk, g.vertex_eq, g.vertex_eq]⟩⟩)
    ⟨fun ⟨e, t, a, b, _, he⟩ ⟨e', t', a', b', _, he'⟩ h => by
      subst he he'
      refine Subtype.ext (Sym2.eq_iff.2 ?_)
      rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨g.map_injective h₁, g.map_injective h₂⟩
      · exact .inr ⟨g.map_injective h₁, g.map_injective h₂⟩,
    fun ⟨e, t', a', b', h, he⟩ => by
      obtain ⟨t, rfl⟩ := g.tet.surjective t'
      obtain ⟨a, rfl⟩ := (g.perm t).surjective a'
      obtain ⟨b, rfl⟩ := (g.perm t).surjective b'
      refine ⟨C.edgeOf t (fun e => h (congrArg _ e)), Subtype.ext ?_⟩
      simp [edgeOf, ← he, g.vertex_eq]⟩

/-- The faces correspond. -/
noncomputable def faceEquiv : C.Face ≃ C'.Face :=
  Equiv.ofBijective
    (fun T => ⟨T.1.image g.map, _, (g.triangle_eq (C.root T)).trans (by rw [C.triangle_root])⟩)
    ⟨fun ⟨_, p, hp⟩ ⟨_, q, hq⟩ h => by
      subst hp hq
      refine Subtype.ext ?_
      have h' := congrArg Subtype.val h
      have key : ∀ (p q : C.Tet × Fin 4), (C.triangle p).image g.map ⊆ (C.triangle q).image g.map →
          C.triangle p ⊆ C.triangle q := by
        intro p q hsub x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem g.map hx))
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        exact g.map_injective hxy ▸ hy
      exact Finset.Subset.antisymm (key p q h'.subset) (key q p h'.symm.subset),
    fun ⟨T, p', hp⟩ => by
      obtain ⟨t', a'⟩ := p'
      obtain ⟨t, rfl⟩ := g.tet.surjective t'
      obtain ⟨a, rfl⟩ := (g.perm t).surjective a'
      refine ⟨⟨C.triangle (t, a), _, rfl⟩, Subtype.ext ?_⟩
      exact (g.triangle_eq (t, a)).symm.trans hp⟩

theorem dart_eq (t : C.Tet) {a b : Fin 4} (h : a ≠ b) :
    C'.dart (g.tet t) (g.perm t a) (g.perm t b) =
      (g.edgeEquiv (C.dart t a b).1,
        decide (C'.tail (g.edgeEquiv (C.dart t a b).1) ≠ g.map (C.tail (C.dart t a b).1)) ^^
          (C.dart t a b).2) := by
  have h' : g.perm t a ≠ g.perm t b := (g.perm t).injective.ne h
  have he : g.edgeEquiv (C.edgeOf t h) = C'.edgeOf (g.tet t) h' :=
    Subtype.ext (by
      change Sym2.map g.map s(C.vertex t a, C.vertex t b) = _
      simp [edgeOf, ← g.vertex_eq])
  simp only [TetComplex.dart, dif_pos h', dif_pos h]
  refine Prod.ext he.symm ?_
  dsimp only
  rw [he, g.vertex_eq]
  have hne : g.map (C.vertex t a) ≠ g.map (C.vertex t b) :=
    fun e => h (C.vertex_injective t (g.map_injective e))
  rcases Sym2.eq_iff.1 (C.tail_head (C.edgeOf t h)) with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
    rcases Sym2.eq_iff.1 ((C'.tail_head (C'.edgeOf (g.tet t) h')).trans
      (show s(C'.vertex (g.tet t) (g.perm t a), C'.vertex (g.tet t) (g.perm t b)) =
        s(g.map (C.vertex t a), g.map (C.vertex t b)) by rw [g.vertex_eq, g.vertex_eq])) with
      ⟨h₂, -⟩ | ⟨h₂, -⟩ <;>
    simp [h₁, h₂, hne, hne.symm, (C.vertex_injective t).ne h.symm]

open Classical in
open Classical in
/-- The sides at corresponding faces correspond. -/
theorem side_eq (T : C.Face) (s : Bool) :
    C'.sideEquiv (g.faceEquiv T, decide (C'.root (g.faceEquiv T) ≠
        (g.tet (C.root T).1, g.perm (C.root T).1 (C.root T).2)) ^^ s) =
      (g.tet (C.sideEquiv (T, s)).1, g.perm (C.sideEquiv (T, s)).1 (C.sideEquiv (T, s)).2) := by
  set p := C.root T
  set p' : C'.Tet × Fin 4 := (g.tet p.1, g.perm p.1 p.2)
  set q' : C'.Tet × Fin 4 :=
    (g.tet (C.opposite p).1, g.perm (C.opposite p).1 (C.opposite p).2)
  have hT : C'.triangle (C'.root (g.faceEquiv T)) = C'.triangle p' := by
    rw [C'.triangle_root, g.triangle_eq, C.triangle_root]
    rfl
  have hq : C'.triangle q' = C'.triangle p' :=
    (g.isOpposite (C.isOpposite_opposite p)).triangle_eq
  have hne : q' ≠ p' := fun e => C.opposite_ne p (by
    have e₁ := g.tet.injective (congrArg Prod.fst e)
    refine Prod.ext e₁ ((g.perm p.1).injective ?_)
    have e₂ : g.perm (C.opposite p).1 (C.opposite p).2 = g.perm p.1 p.2 := congrArg Prod.snd e
    rwa [e₁] at e₂)
  have hq' : q' = C'.opposite p' := (C'.eq_or_eq_opposite hq).resolve_left hne
  have hp' : p' = C'.opposite q' := (C'.eq_or_eq_opposite hq.symm).resolve_left hne.symm
  rcases C'.eq_or_eq_opposite hT with h | h
  · cases s <;> simp [sideEquiv, h, ← hq', p', q', p]
  · have h' : C'.root (g.faceEquiv T) ≠ p' := fun e => C'.opposite_ne p' (h.symm.trans e)
    rw [← hq'] at h
    cases s <;> simp [sideEquiv, h, ← hp', hne, p', q', p]

open Classical in
/-- The matchings at corresponding faces correspond. -/
theorem shift_eq (T : C.Face) :
    C'.oppositeShift (C'.root (g.faceEquiv T)) = C.oppositeShift (C.root T) +
      g.turn (C.sideEquiv (T, false)).1 (C.sideEquiv (T, false)).2 +
        g.turn (C.sideEquiv (T, true)).1 (C.sideEquiv (T, true)).2 := by
  have h₀ := g.side_eq T false
  have h₁ := g.side_eq T true
  have h := g.isOpposite (C.isOpposite_opposite (C.root T))
  have hr := C'.isOpposite_opposite (C'.root (g.faceEquiv T))
  cases hs : decide (C'.root (g.faceEquiv T) ≠
      (g.tet (C.root T).1, g.perm (C.root T).1 (C.root T).2)) <;>
    simp only [hs, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, sideEquiv,
      Equiv.coe_fn_mk, cond_false, cond_true] at h₀ h₁ ⊢
  · rw [h₁, h₀] at hr
    rw [h₀]
    exact hr.unique h
  · rw [h₀, h₁] at hr
    rw [h₁]
    exact hr.unique h.symm

open Classical in
/-- An isomorphism of complexes relabels the gluing. -/
noncomputable def relabelling : Gluing.Relabelling C.toGluing C'.toGluing where
  edge := g.edgeEquiv
  reversed e := decide (C'.tail (g.edgeEquiv e) ≠ g.map (C.tail e))
  tet := g.tet
  perm := g.perm
  turn := g.turn
  perm_faceFrame := g.perm_faceFrame
  face := g.faceEquiv
  swapped T := decide (C'.root (g.faceEquiv T) ≠
    (g.tet (C.root T).1, g.perm (C.root T).1 (C.root T).2))
  dart_eq t _ _ h := g.dart_eq t h
  side_eq T s := g.side_eq T s
  shift_eq T := g.shift_eq T

open Classical in
/-- The two ends of an edge go to the two ends of the corresponding edge. -/
theorem tail_head_eq (e : C.Edge) :
    (C'.tail (g.edgeEquiv e) = g.map (C.tail e) ∧ C'.head (g.edgeEquiv e) = g.map (C.head e)) ∨
      (C'.tail (g.edgeEquiv e) = g.map (C.head e) ∧
        C'.head (g.edgeEquiv e) = g.map (C.tail e)) := by
  refine Sym2.eq_iff.1 ((C'.tail_head _).trans ?_)
  change Sym2.map g.map e.1 = _
  rw [← C.tail_head e, Sym2.map_mk]

theorem map_tail_ne_map_head (e : C.Edge) : g.map (C.tail e) ≠ g.map (C.head e) := by
  obtain ⟨t, a, b, _, he⟩ := e.2
  intro h
  rcases Sym2.eq_iff.1 (he.trans (C.tail_head e).symm) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb] at h
    exact C.tail_ne_head e (ha.symm.trans ((g.map_injective h).trans hb))
  · rw [← ha, ← hb] at h
    exact C.tail_ne_head e (hb.symm.trans ((g.map_injective h).trans ha))

end Hom

end TetComplex

namespace SixJSystem

variable {k : Type w} [Field k] {G : Type w₁} [AddCommGroup G] {X : Set G}
  (S : SixJSystem.{u₁, u₂, w₁, w} k G X) {V V' : Type} [DecidableEq V] [DecidableEq V']
  {C : TetComplex V} {C' : TetComplex V'}

/-- Isomorphic complexes with corresponding colours and weights of the directed pairs of vertices
have the same value. -/
theorem gluingValue_hom (g : C.Hom C') (F : V → V → Finset S.Colour)
    (F' : V' → V' → Finset S.Colour) (W : V → V → S.Colour → k) (W' : V' → V' → S.Colour → k)
    (hF : ∀ x y, F y x = (F x y).map ⟨S.flip, S.flip_flip.injective⟩)
    (hW : ∀ x y j, W y x (S.flip j) = W x y j)
    (hF' : ∀ e : C.Edge, ∀ x y, s(x, y) = e.1 → F' (g.map x) (g.map y) = F x y)
    (hW' : ∀ e : C.Edge, ∀ x y, s(x, y) = e.1 → W' (g.map x) (g.map y) = W x y) :
    S.gluingValue C'.toGluing (fun e => F' (C'.tail e) (C'.head e))
        (fun e => W' (C'.tail e) (C'.head e)) =
      S.gluingValue C.toGluing (fun e => F (C.tail e) (C.head e))
        (fun e => W (C.tail e) (C.head e)) := by
  classical
  refine S.gluingValue_relabel g.relabelling _ _ (fun e => ?_) _ _ fun e x _ => ?_
  · change C.Edge at e
    change F' (C'.tail (g.edgeEquiv e)) (C'.head (g.edgeEquiv e)) =
      bif decide (C'.tail (g.edgeEquiv e) ≠ g.map (C.tail e))
        then (F (C.tail e) (C.head e)).image S.flip else F (C.tail e) (C.head e)
    rcases g.tail_head_eq e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb, hF' e _ _ (C.tail_head e)]
    · simp [ha, hb, hF' e _ _ (Sym2.eq_swap.trans (C.tail_head e)),
        (g.map_tail_ne_map_head e).symm, hF (C.tail e) (C.head e), Finset.map_eq_image]
  · change C.Edge at e
    change W' (C'.tail (g.edgeEquiv e)) (C'.head (g.edgeEquiv e))
      (bif decide (C'.tail (g.edgeEquiv e) ≠ g.map (C.tail e)) then S.flip x else x) =
        W (C.tail e) (C.head e) x
    rcases g.tail_head_eq e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb, hW' e _ _ (C.tail_head e)]
    · simp [ha, hb, hW' e _ _ (Sym2.eq_swap.trans (C.tail_head e)),
        (g.map_tail_ne_map_head e).symm, hW]

end SixJSystem

end RelativeModular
