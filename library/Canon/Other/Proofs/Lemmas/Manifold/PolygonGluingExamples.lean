import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialMap.Examples
import Canon.Other.Proofs.Manifold.Surface.PolygonGluing

/-!
# Small gluings of polygons

The sphere from two monogons, from one digon, from two triangles and from a digon around two
monogons, and the torus from a square.
-/

namespace Canon.PolygonGluing.Examples

/-- Two monogons glued along their sides: the sphere with one vertex and one loop. -/
abbrev monogons : PolygonGluing where
  Face := Bool
  Edge := Unit
  numSides _ := 1
  numSides_pos _ := Nat.one_pos
  side :=
    { toFun x := ((), x.1)
      invFun d := ⟨d.2, 0⟩
      left_inv := by decide
      right_inv := by decide }

/-- A digon folded on itself: the sphere with two vertices and one segment. -/
abbrev digon : PolygonGluing where
  Face := Unit
  Edge := Unit
  numSides _ := 2
  numSides_pos _ := Nat.two_pos
  side :=
    { toFun x := ((), decide (x.2 = 0))
      invFun d := ⟨(), if d.2 then 0 else 1⟩
      left_inv := by decide
      right_inv := by decide }

/-- A square with the opposite sides glued, read `a b a⁻¹ b⁻¹`: the torus. -/
abbrev torus : PolygonGluing where
  Face := Unit
  Edge := Bool
  numSides _ := 4
  numSides_pos _ := by decide
  side :=
    { toFun x := ![(true, true), (false, true), (true, false), (false, false)] x.2
      invFun d := ⟨(), if d.2 then (if d.1 then 0 else 1) else (if d.1 then 2 else 3)⟩
      left_inv := by decide
      right_inv := by decide }

/-- Two triangles glued along their boundaries: the sphere with three vertices. -/
abbrev triangles : PolygonGluing where
  Face := Bool
  Edge := Fin 3
  numSides _ := 3
  numSides_pos _ := by decide
  side :=
    { toFun x := (bif x.1 then x.2 else x.2.rev, x.1)
      invFun d := ⟨d.2, bif d.2 then d.1 else d.1.rev⟩
      left_inv := by decide
      right_inv := by decide }

/-- A digon around two monogons that meet: the sphere with one vertex and two loops. -/
abbrev bouquet : PolygonGluing where
  Face := Option Bool
  Edge := Bool
  numSides p := bif p.isSome then 1 else 2
  numSides_pos p := by cases p <;> simp
  side :=
    { toFun x := match x with
        | ⟨none, i⟩ => (decide ((i : ℕ) = 1), true)
        | ⟨some b, _⟩ => (b, false)
      invFun d := bif d.2 then ⟨none, bif d.1 then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.two_pos⟩⟩
        else ⟨some d.1, ⟨0, Nat.one_pos⟩⟩
      left_inv := by decide
      right_inv := by decide }

variable {G : PolygonGluing}

/-- The number of vertices, from a labelling of the orbits around them. -/
theorem natCard_vertex {k : ℕ} {f : G.Edge × Bool → Fin k} {g : Fin k → G.Edge × Bool}
    (h : CombinatorialMap.IsOrbitLabel G.aroundVertex f g) : Nat.card G.Vertex = k := by
  rw [Nat.card_congr (CombinatorialMap.orbitEquiv h), Nat.card_fin]

/-- Two oriented edges start at one vertex exactly when they have one label. -/
theorem origin_eq_iff {k : ℕ} {f : G.Edge × Bool → Fin k} {g : Fin k → G.Edge × Bool}
    (h : CombinatorialMap.IsOrbitLabel G.aroundVertex f g) (a b : G.Edge × Bool) :
    G.origin a = G.origin b ↔ f a = f b :=
  Quotient.eq.trans (CombinatorialMap.sameCycle_iff_label h a b)

theorem monogons_label :
    CombinatorialMap.IsOrbitLabel monogons.aroundVertex (fun _ => (0 : Fin 1))
      (fun _ => ((), true)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem digon_label :
    CombinatorialMap.IsOrbitLabel digon.aroundVertex (fun d => if d.2 then (0 : Fin 2) else 1)
      (fun i => ((), decide (i = 0))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem torus_label :
    CombinatorialMap.IsOrbitLabel torus.aroundVertex (fun _ => (0 : Fin 1))
      (fun _ => (true, true)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem bouquet_label :
    CombinatorialMap.IsOrbitLabel bouquet.aroundVertex (fun _ => (0 : Fin 1))
      (fun _ => (false, true)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem triangles_label :
    CombinatorialMap.IsOrbitLabel triangles.aroundVertex
      (fun d => bif d.2 then d.1 else d.1 + 1) (fun i => (i, true)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Canon.PolygonGluing.Examples
