/-
Strings on the surface of a solid torus.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SmoothBoundary
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SurfaceString
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Models.FurtherNotions.WalkerWangBoundary.SolidTorus

/-!
# Strings on the surface of a solid torus

The paths of strings just above the surface of the solid torus with six hexagons and a meridian
disc: part of a longitude, between two vertices that no two-cell passes both, the whole longitude,
and a circle round a hexagon.

## Main definitions

* `FurtherNotions.WalkerWang.SolidTorus.openString`, `FurtherNotions.WalkerWang.SolidTorus.closedString`

## Main results

* `FurtherNotions.WalkerWang.SolidTorus.isBoundedCellulation_discs`: the boundary has genus one.
* `FurtherNotions.WalkerWang.SolidTorus.disjoint_openString`: the ends of the open string are apart.
* `FurtherNotions.WalkerWang.SolidTorus.isNonseparating_closedString`: the longitude does not separate
  the surface, the circle does.
-/

namespace FurtherNotions.WalkerWang.SolidTorus

open CombinatorialMapB LatticeConjectures

/-- A regular system and its plaquette curves leave the same pieces. -/
theorem natCard_pieces_ofSystem {D : Type*} [Finite D] [DecidableEq D] {V E F P : Type*}
    {Γ : CombinatorialMapB D V E F} (S : Γ.PlaquetteSystem P) :
    Nat.card (Quot (ofSystem S).AreAdjacent) = Nat.card (Quot S.AreAdjacent) := by
  have hjoin : (ofSystem S).joinGap = S.joinGap := by
    funext ⟨d, c, top, i⟩
    cases c <;> rfl
  have hadj : (ofSystem S).AreAdjacent = S.AreAdjacent := by
    funext a b
    unfold PlaquetteCurves.AreAdjacent PlaquetteSystem.AreAdjacent
    rw [hjoin]
    rfl
  rw [hadj]
  rfl

/-- The hexagons and the meridian disc cellulate a manifold whose boundary has genus one. -/
theorem isBoundedCellulation_discs : IsBoundedCellulation (ofSystem discs) 1 := by
  refine ⟨hasPassage, ?_⟩
  rw [natCard_pieces_ofSystem, natCard_pieces]
  simp

/-- The number of steps of a curve. -/
abbrev period (p : Fin 7) : ℕ := if p = 6 then 4 else 6

/-- The points of the curves. -/
theorem loop_discs (p : Fin 7) : (ofSystem discs).loop p =
    List.iterate (ofSystem discs).next ((ofSystem discs).start p) (period p) :=
  (ofSystem discs).loop_eq_iterate p (period p) (by revert p; decide) (by revert p; decide +kernel)
    (by revert p; decide +kernel)

/-- The two-cells that pass the vertices `(0, 0, 0)`, `(0, 0, 1)` and `(0, 1, 1)`. -/
theorem mem_plaquetteVertices_discs (p : Fin 7) :
    (p ∈ ({0, 1, 3} : Set (Fin 7)) ↔ 0 ∈ (ofSystem discs).plaquetteVertices p) ∧
      (p ∈ ({1, 3, 4} : Set (Fin 7)) ↔ 1 ∈ (ofSystem discs).plaquetteVertices p) ∧
      (p ∈ ({2, 4, 5} : Set (Fin 7)) ↔ 3 ∈ (ofSystem discs).plaquetteVertices p) := by
  simp only [PlaquetteCurves.plaquetteVertices, loop_discs, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert p
  decide +kernel

/-- The number of a point on an edge when there is one more curve: the first point stays the first
one, the last one the last one. -/
def keepIndex (circle : Bool) (d : Fin 36) (c top : Bool) :
    Fin (hexagons.sidePoints (mid none) (fun _ => 0) d c top) ↪o
      Fin (hexagons.sidePoints (mid circle) (fun _ => 0) d c top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) = 0 then 0 else mid circle (edgeOf d) top - 1, by
      revert circle d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert circle d c top
      decide +kernel)

/-- A point of `discs` as a point of `discsAndCurve`. -/
abbrev keep (circle : Bool) (x : hexagons.SidePoint (mid none) fun _ => 0) :
    hexagons.SidePoint (mid circle) fun _ => 0 :=
  ⟨x.1, x.2.1, x.2.2.1, keepIndex circle _ _ _ x.2.2.2⟩

/-- The chords stay the same. -/
theorem keep_partner (circle : Bool) :
    ∀ x, keep circle (partner none x) = partner circle (keep circle x) := by
  revert circle
  decide +kernel

/-- The other sides stay the same. -/
theorem keep_joinPoint (circle : Bool) :
    ∀ x, keep circle (joinPoint x) = joinPoint (keep circle x) := by
  revert circle
  decide +kernel

/-- The starts of the curves stay the same. -/
theorem keep_start (circle : Bool) : ∀ p, keep circle (start none p) = start circle p := by
  revert circle
  decide +kernel

/-- The curves run along an edge at most once. -/
theorem once_discsAndCurve (circle : Bool) (q : Option (Fin 7)) :
    ∀ x ∈ (ofSystem (discsAndCurve circle)).loop q,
      ∀ y ∈ (ofSystem (discsAndCurve circle)).loop q, x.2.1 = false → y.2.1 = false →
        hexagons.edge x.1 = hexagons.edge y.1 → x = y := by
  intro x hx y hy
  obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 hx
  obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hy
  exact (discsAndCurve circle).once q m n

/-- The path along the longitude that passes two vertices, from `(0, 0, 0)` to `(0, 1, 1)`. -/
def openString : SurfaceString (ofSystem discs) where
  curves := ofSystem (discsAndCurve false)
  stop := ⟨11, false, true, ⟨1, by decide +kernel⟩⟩
  source := 0
  target := 3
  sourceCells := {0, 1, 3}
  targetCells := {2, 4, 5}
  isSubsystem := ⟨keepIndex false, keep_partner false, keep_joinPoint false, keep_start false⟩
  once := once_discsAndCurve false
  stop_mem := (ofSystem (discsAndCurve false)).mem_loop_iff_iterate.2 ⟨2, by decide +kernel⟩
  stop_mid := rfl
  source_eq := by decide +kernel
  target_eq := by decide +kernel
  mem_sourceCells := fun p => (mem_plaquetteVertices_discs p).1
  mem_targetCells := fun p => (mem_plaquetteVertices_discs p).2.2

/-- No two-cell passes both ends of the open string. -/
theorem disjoint_openString : Disjoint openString.sourceCells openString.targetCells := by
  simp [openString, Set.disjoint_left]

/-- The path that runs once round the circle or the longitude. -/
def closedString (circle : Bool) : SurfaceString (ofSystem discs) where
  curves := ofSystem (discsAndCurve circle)
  stop := (discsAndCurve circle).start none
  source := hexagons.vert (hexagons.flip ((discsAndCurve circle).start none).1)
  target := hexagons.vert ((discsAndCurve circle).start none).1
  sourceCells := {p | hexagons.vert (hexagons.flip ((discsAndCurve circle).start none).1) ∈
    (ofSystem discs).plaquetteVertices p}
  targetCells := {p | hexagons.vert ((discsAndCurve circle).start none).1 ∈
    (ofSystem discs).plaquetteVertices p}
  isSubsystem := ⟨keepIndex circle, keep_partner circle, keep_joinPoint circle, keep_start circle⟩
  once := once_discsAndCurve circle
  stop_mem := (ofSystem (discsAndCurve circle)).mem_loop_iff_iterate.2 ⟨0, rfl⟩
  stop_mid := (discsAndCurve circle).start_mid none
  source_eq := rfl
  target_eq := rfl
  mem_sourceCells := fun _ => Iff.rfl
  mem_targetCells := fun _ => Iff.rfl

/-- The longitude does not separate the surface, the circle round a hexagon does. -/
theorem isNonseparating_closedString (circle : Bool) :
    (closedString circle).IsNonseparating ↔ circle = false := by
  have h : (closedString circle).IsNonseparating ↔
      Nat.card (Quot (discsAndCurve circle).AreAdjacent) = 2 := by
    rw [← natCard_pieces_ofSystem, ← natCard_pieces, ← natCard_pieces_ofSystem discs]
    exact and_iff_right rfl
  rw [h]
  cases circle
  · exact iff_of_true natCard_pieces_longitude rfl
  · exact iff_of_false two_lt_natCard_pieces_circle.ne' (by simp)

end FurtherNotions.WalkerWang.SolidTorus
