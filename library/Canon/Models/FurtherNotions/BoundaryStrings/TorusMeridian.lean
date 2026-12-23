/-
Closed curves on the surface of a solid torus.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Models.FurtherNotions.BoundaryStrings.TorusLattice
import Canon.Models.FurtherNotions.WalkerWangBoundary.LongString
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorusString
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# Closed curves on the surface of a solid torus

On the surface of the solid torus with three rows of hexagons, a closed curve runs on the outside
between the hexagons, either just above the boundary of a meridian disc or twice round the solid
torus. The meridian does not cut the outside in two.

## Main definitions

* `FurtherNotions.WalkerWang.LongTorus.closedPath`: the paths along these curves.

## Main results

* `FurtherNotions.WalkerWang.LongTorus.isSubsystem_keepPoint`: the curves of the two-cells are among
  those with one of these.
* `FurtherNotions.WalkerWang.LongTorus.natCard_meridian`: the meridian does not separate the surface.
-/

namespace FurtherNotions.WalkerWang.LongTorus

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

/-- The curves of the two-cells of a long solid torus are among those with the longitude. -/
theorem isSubsystem_keepIndex {n : ℕ} : IsSubsystem some (TorusLattice.curves n)
    (ofSystem (discsAndLongitude n)) fun d c top => keepIndex d.2 c top := by
  refine ⟨fun x => ?_, fun x => ?_, fun p => ?_⟩
  · exact congrArg (place x.1.1) (keep_partner (inRow x))
  · refine Eq.trans ?_ ((congrArg (place _) (keep_join (inRow x))).trans
      (joinPoint_place x.1.1 (keep (inRow x))).symm)
    exact congrArg (fun y => place y.1.1 (keep (inRow y))) (joinPoint_place x.1.1 (inRow x))
  · exact congrArg (place p.1) (keep_startPoint p.2)

/-- The edges along which the further curve runs: those of the disc of the row `0`, or all that lead
from row to row and two in each row, such that the curve closes up after two turns. -/
abbrev OnCurve (twice : Bool) (e : ZMod (0 + 3) × Bool × Fin 3) : Prop :=
  if twice then e.2.2 = 2 ∨ e.2.2 = if e.1 = 2 then 1 else 0 else e.1 = 0 ∧ e.2.2 ≠ 2

/-- The points on an edge: in the top sheet those of the two hexagons and that of the further curve
between them, in the bottom sheet that of the disc. -/
abbrev curveMid (twice : Bool) (e : ZMod (0 + 3) × Bool × Fin 3) (top : Bool) : ℕ :=
  bif top then if OnCurve twice e then 3 else 2 else if e.2.2 = 2 then 0 else 1

/-- The dart and the number of the other end of the chord at a point. -/
abbrev curveIndex (twice : Bool) (d : Dart 0) (top : Bool) (i : ℕ) : Dart 0 × ℕ :=
  let r (k : Fin 3) : Dart 0 := (d.1, turn k d.2)
  if top then
    if i + 1 = curveMid twice ((hexagons 0).edge d) true then (r 1, 0)
    else if i = 0 then (r 2, curveMid twice ((hexagons 0).edge (r 2)) true - 1)
    else (if OnCurve twice ((hexagons 0).edge (r 1)) then r 1 else r 2, 1)
  else (r (if d.2.2.2 = 0 then 1 else 2), 0)

/-- The other end of the chord at a point. -/
def curvePartner (twice : Bool) (x : (hexagons 0).SidePoint (curveMid twice) fun _ => 0) :
    (hexagons 0).SidePoint (curveMid twice) fun _ => 0 :=
  ⟨(curveIndex twice x.1 x.2.2.1 x.2.2.2).1, false, x.2.2.1,
    ⟨(curveIndex twice x.1 x.2.2.1 x.2.2.2).2, by revert twice x; decide +kernel⟩⟩

/-- Each point is the other end of the chord at its partner. -/
theorem curvePartner_curvePartner (twice : Bool) :
    ∀ x, curvePartner twice (curvePartner twice x) = x := by
  revert twice
  decide +kernel

set_option synthInstance.maxSize 10000 in
/-- The curves of the two-cells and the further one, `none`. -/
def discsAndCurve (twice : Bool) :
    (hexagons 0).PlaquetteSystem (Option (ZMod (0 + 3) × Fin 3)) where
  trivalent := isTrivalent_hexagons 0
  mid := curveMid twice
  corner := fun _ => 0
  chord := ⟨curvePartner twice, curvePartner twice, curvePartner_curvePartner twice,
    curvePartner_curvePartner twice⟩
  start := fun p =>
    p.elim ⟨(0, false, false, 0), false, true, ⟨1, by revert twice; decide +kernel⟩⟩ fun p =>
      ⟨(p.1, p.2 = 1, false, 0), false, p.2 ≠ 2,
        ⟨curveMid twice (p.1, p.2 = 1, 0) (p.2 ≠ 2) - 1, by revert twice p; decide +kernel⟩⟩
  chord_chord := by revert twice; decide +kernel
  chord_ne := by revert twice; decide +kernel
  chord_vert := by revert twice; decide +kernel
  chord_sheet := by revert twice; decide +kernel
  noncrossing := by revert twice; decide +kernel
  start_mid := by revert twice; decide +kernel
  once := once_of_periodic _ _ 12 (by decide +kernel) (by revert twice; decide +kernel)
    (by revert twice; decide +kernel)
  cover := cover_of_periodic _ _ 12 (by decide +kernel) (by revert twice; decide +kernel)
    (by revert twice; decide +kernel)

/-- The number of a point on an edge when the further curve is there: the first point stays the
first one, the last one the last one. -/
def keepPoint (twice : Bool) (d : Dart 0) (c top : Bool) :
    Fin ((hexagons 0).sidePoints (mid 0 false) (fun _ => 0) d c top) ↪o
      Fin ((hexagons 0).sidePoints (curveMid twice) (fun _ => 0) d c top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) = 0 then 0 else curveMid twice ((hexagons 0).edge d) top - 1, by
      revert twice d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert twice d c top
      decide +kernel)

/-- The curves of the two-cells are among those with the further one. -/
theorem isSubsystem_keepPoint (twice : Bool) : IsSubsystem some (TorusLattice.curves 0)
    (ofSystem (discsAndCurve twice)) (keepPoint twice) := by
  revert twice
  refine fun twice => ⟨?_, ?_, ?_⟩ <;> revert twice <;> decide +kernel

/-- The piece of a gap beside the meridian: a ball, with its row, or the outside, `3`. -/
def pieceAt (g : (discsAndCurve false).Gap) : Fin 4 :=
  if g.2.1 = false ∧ g.2.2.1 = true ∧ 0 < (g.2.2.2 : ℕ) ∧
      (g.2.2.2 : ℕ) < curveMid false ((hexagons 0).edge g.1) true then 3
  else ⟨(g.1.1 + hexagonShift (if g.2.1 = false ∧ (g.2.2.2 : ℕ) = 0 then turn 2 g.1.2 else g.1.2) :
    ZMod (0 + 3)).val, (ZMod.val_lt _).trans (by decide)⟩

/-- The number of a leg in the table of `rankOf`. -/
def legNumber (d : Dart 0) : Fin 36 :=
  ⟨12 * d.1.val + 6 * d.2.1.toNat + 3 * d.2.2.1.toNat + d.2.2.2, by revert d; decide +kernel⟩

/-- Distances of the gaps beside the meridian from one in their piece, in the order of `rankOf`. -/
abbrev meridianRank : Fin 36 → List (List ℕ) :=
  ![[[8, 2], [9, 0, 12, 1], [1], [0]], [[2, 7], [1, 12, 1, 5], [6], [5]], [[6], [4, 1, 8], [7],
    [8]], [[3, 9], [2, 11, 1, 10], [10], [11]], [[9, 4], [10, 2, 11, 7], [5], [6]], [[5], [7,
    10, 3], [4], [3]], [[7, 5], [5, 4, 12, 8], [6], [7]], [[5, 8], [8, 12, 3, 9], [7], [8]],
    [[6], [8, 4, 4], [6], [5]], [[4, 8], [7, 11, 3, 6], [8], [7]], [[8, 3], [6, 2, 11, 2], [4],
    [3]], [[5], [3, 10, 7], [5], [6]], [[8, 2], [9, 8, 1], [1], [0]], [[2, 7], [1, 8, 5], [6],
    [5]], [[6], [4, 9, 8], [7], [8]], [[3, 9], [2, 7, 10], [10], [11]], [[9, 4], [10, 7, 7],
    [5], [6]], [[5], [7, 6, 3], [4], [3]], [[7, 5], [5, 8, 8], [6], [7]], [[5, 8], [8, 8, 9],
    [7], [8]], [[6], [8, 9, 4], [6], [5]], [[4, 8], [7, 7, 6], [8], [7]], [[8, 3], [6, 7, 2],
    [4], [3]], [[5], [3, 6, 7], [5], [6]], [[8, 2], [9, 4, 1], [1], [0]], [[2, 7], [1, 5, 5],
    [6], [5]], [[6], [4, 5, 8], [7], [8]], [[3, 9], [2, 3, 10], [10], [11]], [[9, 4], [10, 3,
    7], [5], [6]], [[5], [7, 2, 3], [4], [3]], [[7, 5], [5, 5, 8], [6], [7]], [[5, 8], [8, 4,
    9], [7], [8]], [[6], [8, 5, 4], [6], [5]], [[4, 8], [7, 6, 6], [8], [7]], [[8, 3], [6, 6,
    2], [4], [3]], [[5], [3, 5, 7], [5], [6]]]

set_option synthInstance.maxSize 10000 in
/-- **The meridian does not separate the surface.** -/
theorem natCard_meridian : Nat.card (Quot (ofSystem (discsAndCurve false)).AreAdjacent) =
    Nat.card (Quot (TorusLattice.curves 0).AreAdjacent) := by
  rw [natCard_pieces_discs, SolidTorus.natCard_pieces_ofSystem]
  exact natCard_quot_areAdjacent (discsAndCurve false) pieceAt
    ![⟨(0, false, false, 0), true, true, ⟨0, by decide +kernel⟩⟩,
      ⟨(1, false, false, 0), true, true, ⟨0, by decide +kernel⟩⟩,
      ⟨(2, false, false, 0), true, true, ⟨0, by decide +kernel⟩⟩,
      ⟨(0, false, false, 0), false, true, ⟨1, by decide +kernel⟩⟩]
    (fun g => rankOf meridianRank (legNumber g.1) g.2.1 g.2.2.1 g.2.2.2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The further curve closes up after twelve steps, or after four. -/
theorem cons_iterate_append (twice : Bool) (K := ofSystem (discsAndCurve twice))
    (hK : K = ofSystem (discsAndCurve twice) := by rfl) : K.start none ::
      (List.iterate K.next (K.next (K.start none)) (bif twice then 11 else 3) ++ [K.start none]) =
      List.iterate K.next (K.start none) ((bif twice then 11 else 3) + 2) := by
  subst hK
  revert twice
  decide +kernel

/-- The path along the whole further curve. -/
def closedPath (twice : Bool) : StringPath (ofSystem (discsAndCurve twice)) where
  start := (ofSystem (discsAndCurve twice)).start none
  inner := List.iterate (ofSystem (discsAndCurve twice)).next
    ((ofSystem (discsAndCurve twice)).next ((ofSystem (discsAndCurve twice)).start none))
    (bif twice then 11 else 3)
  stop := (ofSystem (discsAndCurve twice)).start none
  source := (hexagons 0).vert ((hexagons 0).flip (0, false, false, 0))
  target := (hexagons 0).vert (0, false, false, 0)
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by
    rw [cons_iterate_append twice, List.isChain_iff_getElem]
    intro i hi
    left
    rw [List.getElem_iterate, List.getElem_iterate, Function.iterate_succ_apply']
  once := by revert twice; decide +kernel
  closed_or_open := Or.inl rfl

set_option synthInstance.maxSize 10000 in
/-- The meridian passes the vertices of a meridian disc. -/
theorem vertices_closedPath : (closedPath false).vertices =
    (TorusLattice.curves 0).plaquetteVertices (0, 2) := by
  rw [PlaquetteCurves.plaquetteVertices, PlaquetteCurves.loop_eq_iterate _ _ 4 (by decide)
    (by decide +kernel) (by decide +kernel)]
  decide +kernel

end FurtherNotions.WalkerWang.LongTorus
