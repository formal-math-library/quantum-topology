/-
The surface that a pattern in a patterned complex stands for.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.RimValues
import Canon.Lemmas.Links5.Proofs.FlagPotential
import Canon.Lemmas.Links5.Proofs.FlagTransport

/-!
# The surface of a pattern

A pattern stands for the surface made of one polygon for every closed curve that its arcs draw on
the spheres of the cells, glued along the arcs of glued regions. Flat labellings of the pattern are
path transports on this surface, with the values seen from the centres of the polygons.

## Main definitions

* `Links5.Polygons`, `Links5.PatternSurface`: the polygons and the surface glued from them.
* `Links5.gluePolygons`: the gluing.

## Main results

* `Links5.exists_transport_of_isFlatLabelling`, `Links5.isFlatLabelling_of_isPotentialOn`:
  labellings and path transports.
-/

open Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} (P : C.Pattern)

/-- The changes of the vertex, the side and the polygon of a flag of the surface. -/
def surfaceChanges : Fin 3 → Equiv.Perm (Point P.count) := ![P.arc, P.flipPoint, P.gluePoint]

/-- The changes of the vertex and the side inside a polygon. -/
def polygonChanges : Fin 3 → Equiv.Perm (Point P.count) := ![P.arc, P.flipPoint, 1]

/-- The surface of a pattern. -/
abbrev PatternSurface : Type := FlagSpace (surfaceChanges P)

/-- The polygons of the surface, before gluing. -/
abbrev Polygons : Type := FlagSpace (polygonChanges P)

/-- The gluing of the polygons. -/
def gluePolygons : C(Polygons P, PatternSurface P) :=
  FlagSpace.glueMap fun i x => by fin_cases i <;> simp [polygonChanges, surfaceChanges]

/-- The polygons are glued simplex by simplex. -/
@[simp]
theorem gluePolygons_point (p : Point P.count) (z : stdSimplex ℝ (Fin 3)) :
    gluePolygons P (.point _ p z) = .point _ p z := rfl

variable {P} {G : Type} [Group G]

/-- The other end of a side is not the same end seen from the glued polygon. -/
theorem gluePoint_arc_ne_self (p : Point P.count) : P.gluePoint (P.arc p) ≠ p := by
  by_cases hk : C.kind p.1 = .glued
  · exact gluePoint_arc_ne hk
  · rw [P.gluePoint_eq_self ((P.kind_arc p).trans_ne hk)]
    exact P.arc_ne p

/-- Values in the middles of the sides that make a flat labelling a flat frame. -/
theorem exists_isFlatFrame {ψ : Point P.count → G} (hψ : IsFlatLabelling P ψ) :
    ∃ mid, IsFlatFrame (surfaceChanges P) ![ψ, mid, 1] := by
  -- a first end for every side, the same from both polygons
  let e := Fintype.equivFin (Point P.count)
  let κ : Point P.count → Fin _ := fun p => min (e p) (e (P.gluePoint p))
  have hκg : ∀ p, κ (P.gluePoint p) = κ p := fun p => by
    simp only [κ, P.gluePoint_gluePoint, min_comm]
  have hne : ∀ p, κ (P.arc p) ≠ κ p := fun p h => by
    have h₁ := gluePoint_arc_ne_self p
    have h₂ := gluePoint_arc_ne_self (P.arc p)
    rw [P.arc_arc] at h₂
    simp only [κ, min_def] at h
    split_ifs at h <;> have h := e.injective h
    · exact P.arc_ne p h
    · exact h₂ h.symm
    · exact h₁ h
    · exact P.arc_ne p (P.gluePoint.injective h)
  let mid : Point P.count → G := fun p => if κ p < κ (P.arc p) then ψ p else ψ (P.arc p)
  have harc : ∀ p, mid (P.arc p) = mid p := fun p => by
    simp only [mid, P.arc_arc]
    rcases (hne p).lt_or_gt with h | h
    · rw [if_pos h, if_neg h.not_gt]
    · rw [if_neg h.not_gt, if_pos h]
  have hglue : ∀ p, (ψ (P.gluePoint p))⁻¹ * mid (P.gluePoint p) = (ψ p)⁻¹ * mid p := fun p => by
    simp only [mid, hκg, P.arc_gluePoint]
    split_ifs
    · rw [inv_mul_cancel, inv_mul_cancel]
    · rw [← P.arc_gluePoint]
      exact hψ.2 p
  refine ⟨mid, fun i j l hi hj p => ?_⟩
  have hglue' := fun p => congrArg (·⁻¹) (hglue p)
  simp only [mul_inv_rev, inv_inv] at hglue'
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp_all [surfaceChanges, hψ.1]

/-- **A flat labelling is a path transport**, seen from the centres of the polygons. -/
theorem exists_transport_of_isFlatLabelling {ψ : Point P.count → G} (hψ : IsFlatLabelling P ψ) :
    ∃ (τ : PathTransport (PatternSurface P) G) (u : Polygons P → G),
      (τ.comap (gluePolygons P)).IsPotentialOn univ u ∧
        (∀ p, u (.point _ p (stdSimplex.vertex 2)) = 1) ∧
          ∀ p, u (.point _ p (stdSimplex.vertex 0)) = ψ p := by
  obtain ⟨mid, h⟩ := exists_isFlatFrame hψ
  obtain ⟨τ, hτ⟩ := exists_pathTransport h
  obtain ⟨u, hu, hc⟩ := FlagSpace.exists_isPotentialOn_univ (i := 2) rfl
    (τ.comap (gluePolygons P))
  refine ⟨τ, u, hu, hc, fun p => ?_⟩
  have e := hu ((FlagSpace.wayFrom 2 (stdSimplex.vertex 0)).map
    (FlagSpace.continuous_point (s := polygonChanges P) p)) fun _ => mem_univ _
  rw [hc, inv_one, one_mul] at e
  rw [← e]
  refine (hτ p (FlagSpace.wayFrom 2 (stdSimplex.vertex 0))).trans ?_
  simp

/-- On a shared side the potentials of two polygons differ by one factor. -/
theorem potential_gluePoint {τ : PathTransport (PatternSurface P) G} {u : Polygons P → G}
    (hu : (τ.comap (gluePolygons P)).IsPotentialOn univ u) (p : Point P.count)
    {z : stdSimplex ℝ (Fin 3)} (hz : z.1 2 = 0) :
    u (.point _ (P.gluePoint p) z) =
      u (.point _ (P.gluePoint p) (stdSimplex.vertex 0)) *
        (u (.point _ p (stdSimplex.vertex 0)))⁻¹ * u (.point _ p z) := by
  have key := fun p => hu ((FlagSpace.wayFrom 0 z).map
    (FlagSpace.continuous_point (s := polygonChanges P) p)) fun _ => mem_univ _
  have e : (u (.point _ (P.gluePoint p) (stdSimplex.vertex 0)))⁻¹ *
      u (.point _ (P.gluePoint p) z) =
        (u (.point _ p (stdSimplex.vertex 0)))⁻¹ * u (.point _ p z) := by
    rw [← key, ← key]
    exact τ.toFun_congr _ _ fun c => FlagSpace.point_step (i := 2)
      (FlagSpace.wayFrom_eq_zero (by decide) hz c) p
  rw [mul_assoc, ← e, mul_inv_cancel_left]

/-- **A path transport is a flat labelling**, seen from the centres of the polygons. -/
theorem isFlatLabelling_of_isPotentialOn {τ : PathTransport (PatternSurface P) G}
    {u : Polygons P → G} (hu : (τ.comap (gluePolygons P)).IsPotentialOn univ u) :
    IsFlatLabelling P fun p => u (.point _ p (stdSimplex.vertex 0)) := by
  refine ⟨fun p => congrArg u (FlagSpace.point_step (i := 1) (by simp) p), fun p => ?_⟩
  have harc : ∀ p, u (.point _ (P.arc p) (stdSimplex.vertex 1)) =
      u (.point _ p (stdSimplex.vertex 1)) := fun p =>
    congrArg u (FlagSpace.point_step (i := 0) (by simp) p)
  have h₁ := potential_gluePoint hu p (z := stdSimplex.vertex 1) (by simp)
  have h₂ := potential_gluePoint hu (P.arc p) (z := stdSimplex.vertex 1) (by simp)
  rw [← P.arc_gluePoint, harc, harc, h₁, mul_left_inj] at h₂
  dsimp only
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
  exact h₂.symm

end Links5
