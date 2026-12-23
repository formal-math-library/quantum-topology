import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceCocycle
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Cocycles on listed tetrahedra

`NormalSurfaces.Knottedness.Stage.IsTetraCocycle` asks that values on the pairs of vertices of
listed tetrahedra, in any group, multiply round every tetrahedron. The official
`QuantumHyperbolic.IsCocycle` is about values in `PSL(2, ℂ)` on the edges of the tetrahedra of a
triangulation that agree on glued edges. For a triangulation whose vertices have names, values on
pairs of names form a cocycle of the first kind exactly when they form one of the second kind, and
every official cocycle that is equal on edges with the same ends arises in this way.

## Main results

* `isTetraCocycle_iff_isCocycle`: the two notions agree.
* `exists_isTetraCocycle`: the official cocycles that arise.
-/

namespace Published3.Links.TetraCocycle

open NormalSurfaces.Knottedness QuantumHyperbolic TuraevViro

variable {W V : Type*} [TopologicalSpace W] (T : GluedTetrahedra W) {n : ℕ} (e : Fin n ≃ T.Tet)
  {v : T.Tet → Fin 4 → V}

/-- **The two notions of a cocycle agree** on a triangulation whose tetrahedra are listed by `e` and
whose vertices have names, glued vertices having the same name. -/
theorem isTetraCocycle_iff_isCocycle
    (hv : ∀ f a, a ≠ (T.side (f, false)).2 →
      v (T.side (f, true)).1 (T.perm f a) = v (T.side (f, false)).1 a) (ρ : V → V → PSL2) :
    Stage.IsTetraCocycle (fun i => v (e i)) ρ ↔ IsCocycle T fun t a b => ρ (v t a) (v t b) := by
  refine ⟨fun h => ⟨fun t => ?_, fun f a b ha hb => ?_⟩, fun h i => h.1 (e i)⟩
  · simpa using h (e.symm t)
  · simp only [hv f a ha, hv f b hb]

/-- An official cocycle that is equal on edges with the same ends comes from values on the pairs of
vertices. -/
theorem exists_isTetraCocycle {z : T.Tet → Fin 4 → Fin 4 → PSL2} (hz : IsCocycle T z)
    (h : ∀ t a b u c d, v t a = v u c → v t b = v u d → z t a b = z u c d) :
    ∃ ρ : V → V → PSL2, Stage.IsTetraCocycle (fun i => v (e i)) ρ ∧
      ∀ t a b, z t a b = ρ (v t a) (v t b) := by
  classical
  let ρ : V → V → PSL2 := fun x y =>
    if p : ∃ q : T.Tet × Fin 4 × Fin 4, v q.1 q.2.1 = x ∧ v q.1 q.2.2 = y then
      z p.choose.1 p.choose.2.1 p.choose.2.2 else 1
  have hρ : ∀ t a b, z t a b = ρ (v t a) (v t b) := fun t a b => by
    have p : ∃ q : T.Tet × Fin 4 × Fin 4, v q.1 q.2.1 = v t a ∧ v q.1 q.2.2 = v t b :=
      ⟨(t, a, b), rfl, rfl⟩
    simp only [ρ, dif_pos p]
    exact h _ _ _ _ _ _ p.choose_spec.1.symm p.choose_spec.2.symm
  refine ⟨ρ, fun i a b c => ?_, hρ⟩
  rw [← hρ, ← hρ, ← hρ]
  exact hz.1 (e i) a b c

end Published3.Links.TetraCocycle
