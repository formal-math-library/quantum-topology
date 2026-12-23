/-
The data of a crushing step.
-/
import Canon.Lemmas.NormalSurface.Gluing.MinimalSphere
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Crushing.Crush
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-!
# The data of a crushing step

Crushing is carried out along the coordinates of a connected normal sphere with a square, on a
gluing which need not be connected.  The step is sound when the edge cocycles of orders two and
three are exact, and then all components are 3-spheres exactly when those of the crushed gluing
are.

## Main definitions

* `NormalSurfaces.IsCrushingSphere`: the coordinates along which one crushes.
* `NormalSurfaces.crushed`: the crushed gluing, its tetrahedra numbered in the old order.
* `NormalSurfaces.HasExactSmallCocycles`: the check before a step.
* `NormalSurfaces.IsSphereUnion`: every component of a space is a 3-sphere.

This file contains lemmas and auxiliary definitions only.
-/

open Metric NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ}

/-- The type of the squares in each tetrahedron, if there is one. -/
def squareTypes (x : Fin n × Fin 10 → ℕ) (t : Fin n) : Option (Fin 3) :=
  (List.finRange 3).find? fun k => x (t, ⟨k.val + 4, by omega⟩) ≠ 0

/-- A tetrahedron survives exactly when it carries no square. -/
theorem squareTypes_eq_none_iff {x : Fin n × Fin 10 → ℕ} {t : Fin n} :
    squareTypes x t = none ↔ ∀ k : Fin 3, x (t, ⟨k.val + 4, by omega⟩) = 0 := by
  simp [squareTypes, List.find?_eq_none]

/-- Connected solutions of Euler characteristic two without octagon and with some square. -/
structure IsCrushingSphere (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ) : Prop where
  /-- The matching equations hold. -/
  solves : SolvesAll g.matchingEquations x
  /-- One type of square at most occurs in a tetrahedron. -/
  compatible : IsCompatible x
  /-- No octagon occurs. -/
  octagon : octagonCount x = 0
  /-- The cells are connected. -/
  connected : g.IsConnectedCoordinates x
  /-- The Euler characteristic is two. -/
  euler : g.HasEulerCharacteristic x 2
  /-- Some tetrahedron carries a square. -/
  exists_square : ∃ t, squareTypes x t ≠ none

/-- The tetrahedra that crushing keeps, as a finite set. -/
def survivors (x : Fin n × Fin 10 → ℕ) : Finset (Fin n) :=
  {t | squareTypes x t = none}

/-- The surviving tetrahedra numbered in their old order. -/
def survivorEquiv (x : Fin n × Fin 10 → ℕ) :
    Survivor (squareTypes x) ≃ Fin (survivors x).card :=
  (Equiv.subtypeEquivRight fun t => by simp [survivors]).trans
    ((survivors x).orderIsoOfFin rfl).toEquiv.symm

/-- The gluing that crushing along `x` leaves. -/
def crushed (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ) :
    TetrahedralGluing (Fin (survivors x).card) :=
  (crush g (squareTypes x)).reindex (survivorEquiv x)

/-- Crushing along a crushing sphere leaves fewer tetrahedra. -/
theorem IsCrushingSphere.card_survivors_lt {g : TetrahedralGluing (Fin n)}
    {x : Fin n × Fin 10 → ℕ} (hx : IsCrushingSphere g x) : (survivors x).card < n := by
  obtain ⟨t, ht⟩ := hx.exists_square
  refine (Finset.card_lt_card ((Finset.subset_univ _).ssubset_of_ne fun h => ht ?_)).trans_eq
    (Finset.card_fin n)
  simpa [survivors] using (h ▸ Finset.mem_univ t : t ∈ survivors x)

/-- Every edge cocycle of order two and every one of order three is exact. -/
def HasExactSmallCocycles (g : TetrahedralGluing (Fin n)) : Prop :=
  (∀ c : Fin n → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c) ∧
    ∀ c : Fin n → Fin 4 → Fin 4 → ZMod 3, IsEdgeCocycle g c → IsExactCocycle g c

/-- Every component of the space is homeomorphic to the 3-sphere.  The empty space qualifies. -/
def IsSphereUnion (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ p : X, Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A connected space is a union of spheres exactly when it is a sphere. -/
theorem isSphereUnion_iff_of_connectedSpace {X : Type*} [TopologicalSpace X] [ConnectedSpace X] :
    IsSphereUnion X ↔ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h : ∀ p : X, Nonempty (connectedComponent p ≃ₜ X) := fun p =>
    ⟨(Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ p)).trans
      (Homeomorph.Set.univ X)⟩
  constructor
  · intro hX
    obtain ⟨p⟩ := (inferInstance : Nonempty X)
    exact ⟨(h p).some.symm.trans (hX p).some⟩
  · rintro ⟨e⟩ p
    exact ⟨(h p).some.trans e⟩

/-- Being a union of spheres is preserved by homeomorphisms. -/
theorem IsSphereUnion.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsSphereUnion X) (e : X ≃ₜ Y) : IsSphereUnion Y := fun p => by
  obtain ⟨f⟩ := h (e.symm p)
  refine ⟨((e.image _).trans (Homeomorph.setCongr ?_)).symm.trans f⟩
  simpa [connectedComponentIn_univ] using
    e.image_connectedComponentIn (Set.mem_univ (e.symm p))

end NormalSurfaces
