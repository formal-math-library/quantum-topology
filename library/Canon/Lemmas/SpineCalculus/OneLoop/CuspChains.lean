/-
The cell chains dual to the cusp triangulations.
-/
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Mathlib.LinearAlgebra.Pi

/-!
# Chains of the dual cells of the cusps

The cell structure dual to the cusp triangulations has a point in every truncation triangle, a
segment through every glued pair of sides, oriented from the first side of its face to the second,
and a disc at every vertex, bounded by the circle of crossings around the vertex.  This file has
these chains with coefficients in a ring and their two boundary maps, the second as a family of
circles.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The segments of the dual cells of the cusps: a face and one of the vertices of its first
side. -/
abbrev FaceCorner : Type :=
  {x : T.Face × Fin 4 // x.2 ≠ (T.side (x.1, false)).2}

open Classical in
instance : Fintype (FaceCorner T) :=
  Subtype.fintype _

variable (R : Type*) [CommRing R]

open Classical in
/-- The crossing out of the truncation triangle at the vertex `a` of `t` through the side in the
face opposite to `b`, as a chain; zero for `a = b`. -/
def crossOut (t : T.Tet) (b a : Fin 4) : FaceCorner T → R :=
  if (T.side.symm (t, b)).2 = false then
    if ha : a ≠ (T.side ((T.side.symm (t, b)).1, false)).2 then
      Pi.single ⟨((T.side.symm (t, b)).1, a), ha⟩ 1
    else 0
  else
    if ha : (T.perm (T.side.symm (t, b)).1).symm a ≠ (T.side ((T.side.symm (t, b)).1, false)).2 then
      -Pi.single ⟨((T.side.symm (t, b)).1, (T.perm (T.side.symm (t, b)).1).symm a), ha⟩ 1
    else 0

open Classical in
/-- The boundary of chains of segments. -/
def cornerBoundary : (FaceCorner T → R) →ₗ[R] T.Tet × Fin 4 → R :=
  Fintype.linearCombination R fun x =>
    (Pi.single ((T.side (x.1.1, true)).1, T.perm x.1.1 x.1.2) 1 -
      Pi.single ((T.side (x.1.1, false)).1, x.1.2) 1 : T.Tet × Fin 4 → R)

open Classical in
/-- The circle of crossings around a vertex of the cusp triangulations. -/
def cuspCircle (v : T.CuspVertex) : FaceCorner T → R :=
  ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, crossOut T R s.1 (s.2.1 2) (s.2.1 0)

variable {T R}

open Classical in
/-- The crossing out of the first side of a face. -/
theorem crossOut_side_false (f : T.Face) {a : Fin 4} (ha : a ≠ (T.side (f, false)).2) :
    crossOut T R (T.side (f, false)).1 (T.side (f, false)).2 a = Pi.single ⟨(f, a), ha⟩ 1 := by
  simp [crossOut, ha]

open Classical in
/-- The crossing out of the second side of a face runs backwards. -/
theorem crossOut_side_true (f : T.Face) {a : Fin 4} (ha : a ≠ (T.side (f, false)).2) :
    crossOut T R (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f a) =
      -Pi.single ⟨(f, a), ha⟩ 1 := by
  simp [crossOut, ha]

/-- A vertex is crossed out only through the sides at it. -/
theorem crossOut_self (t : T.Tet) (b : Fin 4) : crossOut T R t b b = 0 := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  have hs : (T.perm f).symm (T.side (f, true)).2 = (T.side (f, false)).2 := by
    rw [Equiv.symm_apply_eq, T.perm_apex]
  cases i <;> simp [crossOut, hs]

/-- Crossing out through a side is crossing back through the side glued to it, reversed. -/
theorem crossOut_neighbourSide (t : T.Tet) (b a : Fin 4) :
    crossOut T R (T.neighbourSide t b).1 (T.neighbourSide t b).2 (T.gluingPerm t b a) =
      -crossOut T R t b a := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · rw [T.gluingPerm_apply_self, crossOut_self, crossOut_self, neg_zero]
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false, crossOut_side_true f hab,
      crossOut_side_false f hab]
  · have ha : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
      hab (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    rw [T.neighbourSide_side_true, T.gluingPerm_side_true, crossOut_side_false f ha]
    conv_rhs => rw [← Equiv.apply_symm_apply (T.perm f) a, crossOut_side_true f ha, neg_neg]

open Classical in
/-- The boundary of a crossing is the triangle entered less the triangle left. -/
theorem cornerBoundary_crossOut {t : T.Tet} {b a : Fin 4} (ha : a ≠ b) :
    cornerBoundary T R (crossOut T R t b a) =
      Pi.single ((T.neighbourSide t b).1, T.gluingPerm t b a) 1 - Pi.single (t, a) 1 := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · rw [crossOut_side_false f ha, cornerBoundary, Fintype.linearCombination_apply_single,
      one_smul, T.neighbourSide_side_false, T.gluingPerm_side_false]
  · have ha' : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e =>
      ha (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    conv_lhs => rw [← Equiv.apply_symm_apply (T.perm f) a, crossOut_side_true f ha', map_neg]
    rw [cornerBoundary, Fintype.linearCombination_apply_single, one_smul, neg_sub,
      T.neighbourSide_side_true, T.gluingPerm_side_true, Equiv.apply_symm_apply]

/-- Turning to the next wedge keeps the vertex. -/
theorem vertexAt_corner_nextWedge (h : T.IsOrientedIdeal) (s : T.Wedge) :
    T.vertexAt (Wedge.corner T (nextWedge h s)) = T.vertexAt (Wedge.corner T s) := by
  have h0 : s.2.1 0 ≠ s.2.1 2 := s.2.1.injective.ne (by decide)
  have h1 : s.2.1 1 ≠ s.2.1 2 := s.2.1.injective.ne (by decide)
  refine Eq.trans ?_ (show T.vertexAt ⟨((T.neighbourSide s.1 (s.2.1 2)).1,
      T.gluingPerm s.1 (s.2.1 2) (s.2.1 0), T.gluingPerm s.1 (s.2.1 2) (s.2.1 1)),
      (T.gluingPerm _ _).injective.ne
        (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))⟩ = _ from ?_)
  · refine congrArg T.vertexAt (Subtype.ext ?_)
    simp [Wedge.corner, nextWedge, Perm.mul_apply,
      show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide]
  · obtain ⟨f, i, hf⟩ := T.exists_side_eq (s.1, s.2.1 2)
    cases i
    · rw [show T.gluingPerm s.1 (s.2.1 2) = T.perm f by
        rw [← T.gluingPerm_side_false f, hf]]
      refine (Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩).symm
      · simp [Wedge.corner, hf]
      · simp [Wedge.corner, hf, h0]
      · simp [Wedge.corner, hf, h1]
      · simp [Wedge.corner, ← T.neighbourSide_side_false f, hf]
    · have hg : T.gluingPerm s.1 (s.2.1 2) = (T.perm f).symm := by
        rw [← T.gluingPerm_side_true f, hf]
      have hn : T.neighbourSide s.1 (s.2.1 2) = T.side (f, false) := by
        rw [← T.neighbourSide_side_true f, hf]
      refine Quot.sound ⟨f, ?_, ?_, ?_, ?_⟩
      · simp [hn]
      · simp only [hg, Ne, Equiv.symm_apply_eq, T.perm_apex, hf]
        exact h0
      · simp only [hg, Ne, Equiv.symm_apply_eq, T.perm_apex, hf]
        exact h1
      · simp [Wedge.corner, hg, hf]

open Classical in
/-- A sum over the wedges at a vertex may be taken at the next wedges. -/
theorem sum_nextWedge {A : Type*} [AddCommMonoid A] (h : T.IsOrientedIdeal) (v : T.CuspVertex)
    (F : T.Wedge → A) :
    ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, F (nextWedge h s) =
      ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, F s :=
  Finset.sum_equiv (nextWedgePerm h)
    (fun s => by simp [nextWedgePerm, vertexAt_corner_nextWedge h s]) fun _ _ => rfl

/-- The circles are cycles. -/
theorem cornerBoundary_cuspCircle (h : T.IsOrientedIdeal) (v : T.CuspVertex) :
    cornerBoundary T R (cuspCircle T R v) = 0 := by
  classical
  have e : ∀ s : T.Wedge,
      cornerBoundary T R (crossOut T R s.1 (s.2.1 2) (s.2.1 0)) =
        Pi.single ((nextWedge h s).1, (nextWedge h s).2.1 0) 1 -
          Pi.single (s.1, s.2.1 0) 1 := fun s => by
    rw [cornerBoundary_crossOut (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 2))]
    simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
  simp only [cuspCircle, map_sum, e, sum_sub_distrib]
  rw [sum_nextWedge h v fun s => (Pi.single (s.1, s.2.1 0) 1 : T.Tet × Fin 4 → R), sub_self]

end SpineCalculus.OneLoop

end
