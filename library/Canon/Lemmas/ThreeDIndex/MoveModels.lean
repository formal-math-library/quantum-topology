/-
Triangulations and multicurves next to the 2–3 and 0–2 moves on the figure-eight triangulation.
-/
import Canon.Lemmas.ThreeDIndex.Curves

/-!
# Models for the 2–3 and 0–2 moves

* `misgluedThree`, `twistedThree`, `slippedThree`: gluings of three tetrahedra that differ from
  `figureEightThree` in one condition of a 2–3 move from `figureEight`.
* `unsplitFour`, `slippedFour`: gluings of four tetrahedra that differ from `figureEightFour` in one
  condition of a 0–2 move from `figureEight`.
* Their edges, and curves of `figureEight` after the two moves.
* `periods_eq_zero_figureEightFour`: the periods of a boundary after the 0–2 move vanish.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples
open FigureEightCusp (ofValues)

/-- The gluing maps of `misgluedThree`. -/
@[reducible] def misgluedThreePerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `misgluedThree`. -/
@[reducible] def misgluedThreeSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(0, 0), (1, 1), (2, 0), (1, 0), (2, 1), (2, 2)] p.1
    else ![(0, 3), (1, 3), (2, 3), (0, 1), (0, 2), (1, 2)] p.1
  invFun q := (![![(0, true), (3, false), (4, false), (0, false)],
    ![(3, true), (1, true), (5, false), (1, false)],
    ![(2, true), (4, true), (5, true), (2, false)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Three tetrahedra around an edge, glued as the outer sides of two tetrahedra of `figureEight` named so that their common triangle is not glued to itself. -/
abbrev misgluedThree :
    GluedTetrahedra (GluedSpace misgluedThreeSide misgluedThreePerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := misgluedThreeSide
  perm := misgluedThreePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of `misgluedThree`. -/
def misgluedThreeEdgeEquiv : misgluedThree.Edge ≃ Fin 2 :=
  quotEquiv (fun x => (![![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0]] : Fin 3 → Fin 6 → Fin 2) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 3}, rfl⟩)]
    (fun x => (![![0, 5, 0, 1, 6, 2],
    ![5, 4, 3, 4, 1, 3],
    ![6, 1, 1, 7, 2, 7]] : Fin 3 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The gluing maps of `twistedThree`. -/
@[reducible] def twistedThreePerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `twistedThree`. -/
@[reducible] def twistedThreeSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(2, 0), (0, 0), (1, 1), (1, 0), (2, 1), (2, 2)] p.1
    else ![(0, 3), (1, 3), (2, 3), (0, 1), (0, 2), (1, 2)] p.1
  invFun q := (![![(1, true), (3, false), (4, false), (0, false)],
    ![(3, true), (2, true), (5, false), (1, false)],
    ![(0, true), (4, true), (5, true), (2, false)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- `figureEightThree` with one outer face glued by another map. -/
abbrev twistedThree :
    GluedTetrahedra (GluedSpace twistedThreeSide twistedThreePerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := twistedThreeSide
  perm := twistedThreePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of `twistedThree`. -/
def twistedThreeEdgeEquiv : twistedThree.Edge ≃ Fin 2 :=
  quotEquiv (fun x => (![![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0]] : Fin 3 → Fin 6 → Fin 2) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 3}, rfl⟩)]
    (fun x => (![![0, 5, 0, 6, 2, 3],
    ![5, 3, 7, 4, 1, 2],
    ![4, 1, 1, 6, 7, 1]] : Fin 3 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The gluing maps of `slippedThree`. -/
@[reducible] def slippedThreePerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `slippedThree`. -/
@[reducible] def slippedThreeSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(2, 0), (0, 0), (1, 1), (1, 0), (2, 1), (2, 2)] p.1
    else ![(0, 3), (1, 3), (2, 3), (0, 1), (0, 2), (1, 2)] p.1
  invFun q := (![![(1, true), (3, false), (4, false), (0, false)],
    ![(3, true), (2, true), (5, false), (1, false)],
    ![(0, true), (4, true), (5, true), (2, false)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- `figureEightThree` with one face at the new edge glued by another map. -/
abbrev slippedThree :
    GluedTetrahedra (GluedSpace slippedThreeSide slippedThreePerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := slippedThreeSide
  perm := slippedThreePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of `slippedThree`. -/
def slippedThreeEdgeEquiv : slippedThree.Edge ≃ Fin 1 :=
  quotEquiv (fun x => (![![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]] : Fin 3 → Fin 6 → Fin 1) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩)]
    (fun x => (![![0, 4, 9, 2, 6, 6],
    ![3, 5, 2, 5, 8, 7],
    ![4, 8, 7, 1, 3, 1]] : Fin 3 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The gluing maps of `unsplitFour`. -/
@[reducible] def unsplitFourPerm : Fin 8 → Equiv.Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide),
    1,
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- The sides of the faces of `unsplitFour`. -/
@[reducible] def unsplitFourSide : Fin 8 × Bool ≃ Fin 4 × Fin 4 where
  toFun p := if p.2 then ![(2, 3), (3, 3), (2, 2), (3, 2), (1, 1), (1, 3), (3, 1), (3, 0)] p.1
    else ![(0, 0), (1, 0), (0, 1), (1, 2), (0, 2), (0, 3), (2, 0), (2, 1)] p.1
  invFun q := (![![(0, false), (2, false), (4, false), (5, false)],
    ![(1, false), (4, true), (3, false), (5, true)],
    ![(6, false), (7, false), (2, true), (0, true)],
    ![(7, true), (6, true), (3, true), (1, true)]] : Fin 4 → Fin 4 → Fin 8 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Two tetrahedra inserted at two faces of `figureEight` with the halves of the books paired wrongly. -/
abbrev unsplitFour :
    GluedTetrahedra (GluedSpace unsplitFourSide unsplitFourPerm fun _ _ => True) where
  Tet := Fin 4
  Face := Fin 8
  side := unsplitFourSide
  perm := unsplitFourPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of `unsplitFour`. -/
def unsplitFourEdgeEquiv : unsplitFour.Edge ≃ Fin 3 :=
  quotEquiv (fun x => (![![0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 0, 1, 0],
    ![1, 0, 1, 0, 0, 2],
    ![1, 0, 0, 0, 1, 2]] : Fin 4 → Fin 6 → Fin 3) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 2}, rfl⟩), (2, ⟨{2, 3}, rfl⟩)]
    (fun x => (![![0, 0, 2, 4, 4, 4],
    ![5, 1, 5, 1, 3, 1],
    ![3, 3, 1, 3, 5, 0],
    ![4, 2, 6, 2, 2, 1]] : Fin 4 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The gluing maps of `slippedFour`. -/
@[reducible] def slippedFourPerm : Fin 8 → Equiv.Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide),
    ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide),
    ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)]

/-- The sides of the faces of `slippedFour`. -/
@[reducible] def slippedFourSide : Fin 8 × Bool ≃ Fin 4 × Fin 4 where
  toFun p := if p.2 then ![(2, 3), (3, 3), (2, 2), (3, 2), (1, 1), (1, 3), (3, 1), (3, 0)] p.1
    else ![(0, 0), (1, 0), (0, 1), (1, 2), (0, 2), (0, 3), (2, 0), (2, 1)] p.1
  invFun q := (![![(0, false), (2, false), (4, false), (5, false)],
    ![(1, false), (4, true), (3, false), (5, true)],
    ![(6, false), (7, false), (2, true), (0, true)],
    ![(7, true), (6, true), (3, true), (1, true)]] : Fin 4 → Fin 4 → Fin 8 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- `figureEightFour` with one face at the edge of valence two glued by another map. -/
abbrev slippedFour :
    GluedTetrahedra (GluedSpace slippedFourSide slippedFourPerm fun _ _ => True) where
  Tet := Fin 4
  Face := Fin 8
  side := slippedFourSide
  perm := slippedFourPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The edges of `slippedFour`. -/
def slippedFourEdgeEquiv : slippedFour.Edge ≃ Fin 2 :=
  quotEquiv (fun x => (![![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]] : Fin 4 → Fin 6 → Fin 2) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (1, ⟨{1, 3}, rfl⟩)]
    (fun x => (![![0, 6, 4, 8, 8, 4],
    ![9, 5, 7, 1, 0, 1],
    ![7, 9, 3, 3, 5, 11],
    ![1, 2, 6, 2, 10, 10]] : Fin 4 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The meridian of `figureEight` after the 2–3 move. -/
abbrev meridianThree : figureEightThree.NormalMulticurve where
  arcs t a c := if (t, a, c) ∈ ([(0, 2, 3), (1, 2, 3)] : List (Fin 3 × Fin 4 × Fin 4)) then [false] else if (t, a, c) ∈ ([(1, 1, 0), (2, 0, 1)] : List (Fin 3 × Fin 4 × Fin 4)) then [true] else []
  arcs_self := by decide +kernel
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The longitude of `figureEight` after the 2–3 move. -/
abbrev longitudeThree : figureEightThree.NormalMulticurve where
  arcs t a c := if (t, a, c) ∈ ([(0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 2, 3), (2, 0, 2), (2, 1, 0), (2, 2, 0)] : List (Fin 3 × Fin 4 × Fin 4)) then [false] else if (t, a, c) ∈ ([(0, 1, 3), (0, 2, 0), (1, 0, 3), (1, 3, 0), (2, 1, 3), (2, 2, 3), (2, 3, 1)] : List (Fin 3 × Fin 4 × Fin 4)) then [true] else []
  arcs_self := by decide +kernel
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- `meridianThree` and a circle around an end of the new edge. -/
abbrev meridianThreeCircle : figureEightThree.NormalMulticurve where
  arcs t a c := if (t, a, c) ∈ ([(0, 2, 3), (1, 2, 3)] : List (Fin 3 × Fin 4 × Fin 4)) then [false] else if (t, a, c) ∈ ([(0, 0, 3), (1, 1, 0), (1, 1, 3), (2, 0, 1), (2, 0, 3)] : List (Fin 3 × Fin 4 × Fin 4)) then [true] else []
  arcs_self := by decide +kernel
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The meridian of `figureEight`, which misses the faces cut by the 0–2 move. -/
abbrev meridianFour : figureEightFour.NormalMulticurve where
  arcs t a c := if (t, a, c) ∈ ([(1, 2, 0)] : List (Fin 4 × Fin 4 × Fin 4)) then [false] else if (t, a, c) ∈ ([(0, 0, 1)] : List (Fin 4 × Fin 4 × Fin 4)) then [true] else []
  arcs_self := by decide +kernel
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- The edges of `figureEightFour`. -/
def figureEightFourEdgeEquiv : figureEightFour.Edge ≃ Fin 4 :=
  quotEquiv (fun x => (![![0, 1, 1, 1, 0, 0],
    ![1, 1, 0, 0, 2, 0],
    ![1, 0, 1, 0, 0, 3],
    ![2, 0, 0, 0, 1, 3]] : Fin 4 → Fin 6 → Fin 4) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 2}, rfl⟩), (1, ⟨{1, 3}, rfl⟩), (2, ⟨{2, 3}, rfl⟩)]
    (fun x => (![![0, 0, 2, 2, 4, 4],
    ![3, 1, 5, 1, 0, 1],
    ![1, 3, 3, 3, 5, 0],
    ![1, 2, 6, 2, 4, 1]] : Fin 4 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The number of the vertex at a corner of `figureEightFour`. -/
@[reducible] def fourVertexNumber (x : Fin 4 × Fin 4 × Fin 4) : Fin 8 :=
  (![![![0, 0, 1, 1], ![2, 0, 1, 2], ![3, 3, 0, 2], ![3, 0, 0, 0]],
    ![![0, 3, 3, 0], ![1, 0, 2, 4], ![1, 0, 0, 0], ![2, 5, 2, 0]],
    ![![0, 1, 2, 1], ![3, 0, 2, 2], ![0, 0, 0, 6], ![3, 0, 7, 0]],
    ![![0, 5, 2, 2], ![4, 0, 2, 1], ![0, 0, 0, 6], ![0, 3, 7, 0]]] : Fin 4 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- The vertices of the cusp triangulation of `figureEightFour`. -/
def fourVertexEquiv : figureEightFour.CuspVertex ≃ Fin 8 :=
  quotEquiv (fun x => fourVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (1, 1, 3), (1, 3, 1), (2, 2, 3), (2, 3, 2)] v, by
      revert v; decide⟩)
    (fun x => (![![![0, 0, 0, 2], ![0, 0, 2, 4], ![0, 2, 0, 4], ![2, 4, 4, 0]],
    ![![0, 3, 1, 5], ![3, 0, 1, 0], ![1, 1, 0, 1], ![5, 0, 1, 0]],
    ![![0, 1, 3, 3], ![1, 0, 3, 5], ![3, 3, 0, 0], ![3, 5, 0, 0]],
    ![![0, 1, 2, 6], ![1, 0, 2, 4], ![2, 2, 0, 1], ![6, 4, 1, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The periods of a boundary after the 0–2 move, on the two old tetrahedra, vanish. -/
theorem periods_eq_zero_figureEightFour (φ : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (h : φ ∈ figureEightFour.peripheralBoundaries) :
    periods (fun t => φ (if t then 1 else 0)) = 0 := by
  obtain ⟨u, rfl⟩ := h
  have hu : ∀ x : figureEightFour.Corner,
      u (figureEightFour.vertexAt x) = u (fourVertexEquiv.symm (fourVertexNumber x.1)) :=
    fun x => congrArg u (fourVertexEquiv.symm_apply_apply _).symm
  have e10 : figureEightFour.sideFlux (figureEightFour.vertexWeight u) (0 : Fin 4) 1 0 =
      u (fourVertexEquiv.symm 2) - u (fourVertexEquiv.symm 1) := by
    refine (sideFlux_eq (T := figureEightFour) _ (0 : Fin 4)
      (ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)) (by decide)).trans ?_
    exact congrArg₂ (· - ·) ((dif_pos (by decide)).trans (hu _))
      ((dif_pos (by decide)).trans (hu _))
  have e20 : figureEightFour.sideFlux (figureEightFour.vertexWeight u) (0 : Fin 4) 2 0 =
      u (fourVertexEquiv.symm 3) - u (fourVertexEquiv.symm 2) := by
    refine (sideFlux_eq (T := figureEightFour) _ (0 : Fin 4)
      (ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)) (by decide)).trans ?_
    exact congrArg₂ (· - ·) ((dif_pos (by decide)).trans (hu _))
      ((dif_pos (by decide)).trans (hu _))
  have e02 : figureEightFour.sideFlux (figureEightFour.vertexWeight u) (0 : Fin 4) 0 2 =
      u (fourVertexEquiv.symm 1) - u (fourVertexEquiv.symm 0) := by
    refine (sideFlux_eq (T := figureEightFour) _ (0 : Fin 4)
      (ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)) (by decide)).trans ?_
    exact congrArg₂ (· - ·) ((dif_pos (by decide)).trans (hu _))
      ((dif_pos (by decide)).trans (hu _))
  have e32 : figureEightFour.sideFlux (figureEightFour.vertexWeight u) (0 : Fin 4) 3 2 =
      u (fourVertexEquiv.symm 0) - u (fourVertexEquiv.symm 3) := by
    refine (sideFlux_eq (T := figureEightFour) _ (0 : Fin 4)
      (ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)) (by decide)).trans ?_
    exact congrArg₂ (· - ·) ((dif_pos (by decide)).trans (hu _))
      ((dif_pos (by decide)).trans (hu _))
  have e30 : figureEightFour.sideFlux (figureEightFour.vertexWeight u) (0 : Fin 4) 3 0 =
      u (fourVertexEquiv.symm 0) - u (fourVertexEquiv.symm 0) := by
    refine (sideFlux_eq (T := figureEightFour) _ (0 : Fin 4)
      (ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)) (by decide)).trans ?_
    exact congrArg₂ (· - ·) ((dif_pos (by decide)).trans (hu _))
      ((dif_pos (by decide)).trans (hu _))
  simp only [periods, e10, e20, e02, e32, e30, Bool.false_eq_true, if_false, Prod.mk_eq_zero]
  constructor <;> ring


end TuraevViro.GluedTetrahedra.IndexExamples

end
