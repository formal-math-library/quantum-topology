import Canon.Published3.Triangulation.LayeringStep
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.LaySteps

/-!
# Layering steps and the gluing map of the sides

The proofs on the 3D index lay a tetrahedron onto exposed sides, where `μ s` is the side glued to
the side `s`.  They do not record the vertices of the polygon.  When the gluing respects the
vertices, a new tetrahedron with four different vertices is laid onto the sides exactly by a
layering step.  The lifts of the tetrahedra of a triangulation are glued in this way, with their
ideal vertices.

## Main results

* `Published3.Links.LayeringStep.isLayStep_iff`: the two notions agree for a gluing that respects
  the vertices.
* `Published3.Links.LayeringStep.isLayStep_nextSide_iff`: the two notions agree for lifts.
* `Published3.Links.LayeringStep.exists_not_isLayeringStep`: they differ if the two covered sides
  have no edge in common.
-/

open Function SpineCalculus SpineCalculus.Realisation TuraevViro
open scoped Manifold

namespace Published3.Links.LayeringStep

section General

variable {α V : Type*} {g : TetrahedralGluing α} {v : α → Fin 4 → V} {X Y : Set (α × Fin 4)} {x : α}

/-- Layering steps are steps of the proofs. -/
theorem isLayStep_of_isLayeringStep (h : IsLayeringStep g v X x Y) : IsLayStep g.partner X x Y := by
  obtain ⟨hx, -, a, a', hne, ha, ha', hY⟩ := h
  exact ⟨a, a', hne, ha.1, ha'.1, fun z hz _ _ hzX => hx z.2 (hz ▸ hzX), hY⟩

/-- **The layering steps** with a new tetrahedron, whose four vertices are different, are the steps
of the proofs, if the gluing respects the vertices. -/
theorem isLayStep_iff (hv : ∀ s b, b ≠ s.2 → v (g.partner s).1 (g.vertexMap s b) = v s.1 b)
    (hx : ∀ a, (x, a) ∉ X) (hi : Injective (v x)) :
    IsLayStep g.partner X x Y ↔ IsLayeringStep g v X x Y := by
  refine ⟨?_, isLayStep_of_isLayeringStep⟩
  rintro ⟨a, a', hne, ha, ha', -, hY⟩
  exact ⟨hx, hi, a, a', hne, ⟨ha, hv _⟩, ⟨ha', hv _⟩, hY⟩

/-- A tetrahedron that is glued to two separate tetrahedra is laid onto two sides in the sense of
the proofs, but this is no layering step. -/
theorem exists_not_isLayeringStep : ∃ (g : TetrahedralGluing (Bool × Bool))
    (v : Bool × Bool → Fin 4 → Bool × Bool × Fin 4) (X Y : Set ((Bool × Bool) × Fin 4)),
    IsLayStep g.partner X (true, true) Y ∧ ¬IsLayeringStep g v X (true, true) Y := by
  refine ⟨⟨fun f => (if f.2 = 0 then (!f.1.1, f.1.2) else (f.1.1, !f.1.2), f.2), fun _ => 1,
    by decide, by decide, fun _ => rfl, fun _ => rfl⟩, fun t b => (t.1, t.2, b),
    {((false, true), 0), ((true, false), 1)}, _,
    ⟨0, 1, by simp, Or.inl rfl, Or.inr rfl, by simp, rfl⟩, ?_⟩
  rintro ⟨-, -, a, -, -, h, -⟩
  have h1 := h.2 (a + 1) (by simp)
  by_cases ha : a = 0 <;> simp [ha] at h1

end General

section Lifts

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] (T : GluedTetrahedra M)
  (S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M))

/-- The gluing of the lifts to hyperbolic space of the tetrahedra of a triangulation. -/
noncomputable def liftGluing : TetrahedralGluing (T.Lift S) where
  partner := nextSide
  vertexMap s := T.gluingPerm s.1.tet s.2
  partner_partner := nextSide_involutive
  partner_ne s e := T.neighbourSide_ne s.1.tet s.2 <| Prod.ext
    ((isGlued_neighbourLift s.1 s.2).1.symm.trans (congrArg (fun p => p.1.tet) e))
    (congrArg (fun p => p.2) e)
  vertexMap_self s := T.gluingPerm_apply_self _ _
  vertexMap_partner s := by
    show T.gluingPerm (neighbourLift s.1 s.2).tet (T.neighbourSide s.1.tet s.2).2 = _
    rw [(isGlued_neighbourLift s.1 s.2).1]
    exact T.gluingPerm_neighbourSide _ _

variable {T S}

/-- **The layering steps** of lifts with their ideal vertices are the steps of the proofs. -/
theorem isLayStep_nextSide_iff {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) {X Y : Set (T.Lift S × Fin 4)} {L : T.Lift S}
    (hX : ∀ a, (L, a) ∉ X) (hL : Injective (v L)) :
    IsLayStep nextSide X L Y ↔ IsLayeringStep (liftGluing T S) v X L Y :=
  isLayStep_iff (g := liftGluing T S)
    (fun s _ hb => vert_eq_of_isGlued hv (isGlued_neighbourLift s.1 s.2) hb) hX hL

end Lifts

end Published3.Links.LayeringStep
