/-
The corners and the edges of a quasi-regular triangulation.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Sides
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.Data.Sym.Sym2

/-!
# Corners and ends of edges

In a quasi-regular triangulation each corner of a tetrahedron is a point of the space; glued
corners are the same point and the corners of one tetrahedron are distinct. An edge of the
triangulation has two ends, the corners of any of its representatives.

## Main definitions

* `SpineCalculus.cornerPoint`: the point of a corner.
* `SpineCalculus.edgeOf`: the edge between two corners of a tetrahedron.
* `SpineCalculus.edgeEnds`: the two ends of an edge.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)

/-- The point of the space at a corner of a tetrahedron. -/
def cornerPoint (t : T.Tet) (a : Fin 4) : M :=
  T.tetrahedronMap t (simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ a⟩)

/-- The corners of one tetrahedron are distinct. -/
theorem cornerPoint_injective (t : T.Tet) : Function.Injective (cornerPoint hT t) := by
  intro a b h
  by_contra hab
  have h' : (Pi.single a 1 : Fin 4 → ℝ) a = (Pi.single b 1 : Fin 4 → ℝ) a := congrArg
    (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) => (w : Fin 4 → ℝ) a) (hT.2 t h)
  simp [hab] at h'

/-- Glued corners are the same point. -/
theorem cornerPoint_perm (f : T.Face) {b : Fin 4} (hb : b ≠ (T.side (f, false)).2) :
    cornerPoint hT (T.side (f, true)).1 (T.perm f b) =
      cornerPoint hT (T.side (f, false)).1 b := by
  refine congrArg T.homeo (Quot.sound ?_).symm
  refine ⟨f, rfl, ?_, rfl, ?_⟩
  · exact Pi.single_eq_of_ne hb.symm _
  · funext c
    change (Pi.single (T.perm f b) 1 : Fin 4 → ℝ) c =
      (Pi.single b 1 : Fin 4 → ℝ) ((T.perm f).symm c)
    simp [Pi.single_apply, Equiv.symm_apply_eq]

/-- Corners glued across a side are one point. -/
theorem cornerPoint_neighbourSide {t : T.Tet} {a b : Fin 4} (h : b ≠ a) :
    cornerPoint hT (T.neighbourSide t a).1 (T.gluingPerm t a b) = cornerPoint hT t b := by
  obtain ⟨f, i, hs⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = a := by simp [hs]
  cases i
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact cornerPoint_perm hT f h
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true]
    have hne : (T.perm f).symm b ≠ (T.side (f, false)).2 := fun e =>
      h (by rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply])
    simpa using (cornerPoint_perm hT f hne).symm

/-- The edge between two corners of a tetrahedron; for equal corners a fixed edge of it. -/
def edgeOf (T : GluedTetrahedra M) (t : T.Tet) (a b : Fin 4) : T.Edge :=
  if h : a ≠ b then T.edge t ⟨{a, b}, Finset.card_pair h⟩ else T.edge t ⟨{0, 1}, rfl⟩

/-- The edge between two distinct corners. -/
theorem edgeOf_eq {t : T.Tet} {a b : Fin 4} (h : a ≠ b) :
    edgeOf T t a b = T.edge t ⟨{a, b}, Finset.card_pair h⟩ :=
  dif_pos h

/-- An edge does not depend on the order of its two corners. -/
theorem edgeOf_swap (t : T.Tet) (a b : Fin 4) : edgeOf T t b a = edgeOf T t a b := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [edgeOf_eq h, edgeOf_eq h.symm]
    exact congrArg (T.edge t) (Subtype.ext (Finset.pair_comm b a))

/-- Every edge lies between two corners of some tetrahedron. -/
theorem exists_edgeOf_eq (e : T.Edge) :
    ∃ (t : T.Tet) (a b : Fin 4), a ≠ b ∧ edgeOf T t a b = e := by
  obtain ⟨⟨t, s, hs⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
  exact ⟨t, a, b, hab, edgeOf_eq hab⟩

/-- Glued edges are equal. -/
theorem edgeOf_perm (f : T.Face) {a b : Fin 4} (hab : a ≠ b) (ha : a ≠ (T.side (f, false)).2)
    (hb : b ≠ (T.side (f, false)).2) :
    edgeOf T (T.side (f, true)).1 (T.perm f a) (T.perm f b) =
      edgeOf T (T.side (f, false)).1 a b := by
  rw [edgeOf_eq hab, edgeOf_eq ((T.perm f).injective.ne hab)]
  refine (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm
  · simp [ha.symm, hb.symm]
  · simp [Finset.image_insert]

/-- The two corners of an edge of a tetrahedron, as points. -/
def pairEnds (p : T.Tet × TetEdge) : Sym2 M :=
  (Sym2.equivMultiset M).symm
    ⟨p.2.1.val.map (cornerPoint hT p.1), by rw [Multiset.card_map]; exact p.2.2⟩

/-- The two ends of an edge of the triangulation. -/
def edgeEnds : T.Edge → Sym2 M :=
  Quot.lift (pairEnds hT) fun p q ⟨f, h1, h2, h3, h4⟩ => by
    refine congrArg (Sym2.equivMultiset M).symm (Subtype.ext ?_)
    dsimp only
    rw [h4, Finset.image_val_of_injOn (T.perm f).injective.injOn, Multiset.map_map, h3, h1]
    exact Multiset.map_congr rfl fun b hb =>
      (cornerPoint_perm hT f (ne_of_mem_of_not_mem hb h2)).symm

/-- The ends of the edge between two corners. -/
theorem edgeEnds_edgeOf {t : T.Tet} {a b : Fin 4} (h : a ≠ b) :
    edgeEnds hT (edgeOf T t a b) = s(cornerPoint hT t a, cornerPoint hT t b) := by
  rw [edgeOf_eq h]
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  simp [Finset.insert_val, Multiset.ndinsert_of_notMem, h]
  rfl

end SpineCalculus

end
