/-
The boundary of a tetrahedron and the skeleton of a sweep stage.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Canon.Lemmas.NormalSurfaces.Sweep.Stage

/-!
# The boundary and the skeleton of a stage

In an attached stage the ends of edges at uncoloured points on the edges of the gluing hang on
coloured points in the faces round them, so that paths on the boundary of a tetrahedron are
chains of regions.  Crossings in one component of the surface of the state are joined through the
skeleton of the stage.  So two coloured points of a tetrahedron that are joined inside it are
joined on its boundary in the state or belong to different components of the surface.

## Main results

* `NormalSurfaces.SweepStage.reachable_skeletonGraph_of_component`: a component lies in one piece
  of the skeleton.
* `NormalSurfaces.SweepStage.conn_or_not_component`: **the dichotomy for bands and fills.**
-/

namespace NormalSurfaces

variable {τ : Type} {V : Type*} {g : TetrahedralGluing τ} {N : ℕ}
  {D : SweptSkeleton g N V}

namespace SweepStage

variable (S : SweepStage D)

/-- Each uncoloured point at which an edge of the stage ends hangs in all its faces on one
coloured point. -/
def IsAttached : Prop :=
  ∀ t (p : Point N) y, (S.cellGraph t).Adj (D.pos t p) y →
    D.proj t (D.pos t p) ∉ S.coloured → ∃ q, D.proj t (D.pos t q) ∈ S.coloured ∧
      ∀ a, p.OnFace a → q.OnFace a ∧ (S.faceGraph (t, a)).Reachable (D.pos t p) (D.pos t q)

variable {S}

/-- Chains of boundary edges between coloured points are chains of regions. -/
theorem IsAttached.conn_of_reachable (hS : S.IsAttached) {t : τ} {p q : Point N}
    (hp : D.proj t (D.pos t p) ∈ S.coloured) (hq : D.proj t (D.pos t q) ∈ S.coloured)
    (h : (S.boundaryGraph t).Reachable (D.pos t p) (D.pos t q)) : S.state.Conn t p q := by
  obtain ⟨W⟩ := h
  -- a point reached from `p` knows a coloured point of the chain in the face of its last edge
  let Good : (Fin 4 → ℝ) → Prop := fun y => ∃ a r, D.proj t (D.pos t r) ∈ S.coloured ∧
    r.OnFace a ∧ y a = 0 ∧ (S.faceGraph (t, a)).Reachable y (D.pos t r) ∧ S.state.Conn t p r
  have step : ∀ {y y'}, (S.boundaryGraph t).Adj y y' → Good y → Good y' := by
    rintro y y' ⟨hadj, c, hc⟩ ⟨a, r, hrC, hra, hya, hyr, hpr⟩
    by_cases hca : c = a
    · subst hca
      exact ⟨c, r, hrC, hra, hc.2,
        (SimpleGraph.Adj.reachable (G := S.faceGraph (t, c)) ⟨hadj.symm, hc.2, hc.1⟩).trans hyr,
        hpr⟩
    obtain ⟨x, rfl⟩ := D.exists_pos t y y' hadj.1 (.inl ⟨a, c, Ne.symm hca, hya, hc.1⟩)
    have hon : ∀ b, D.pos t x b = 0 → x.OnFace b := fun b => (D.pos_eq_zero_iff t x b).1
    obtain ⟨z, hzC, hz⟩ : ∃ z, D.proj t (D.pos t z) ∈ S.coloured ∧ ∀ b, x.OnFace b →
        z.OnFace b ∧ (S.faceGraph (t, b)).Reachable (D.pos t x) (D.pos t z) := by
      by_cases hxC : D.proj t (D.pos t x) ∈ S.coloured
      · exact ⟨x, hxC, fun b hb => ⟨hb, SimpleGraph.Reachable.refl _⟩⟩
      · exact hS t x y' hadj hxC
    obtain ⟨hza, hxza⟩ := hz a (hon a hya)
    obtain ⟨hzc, hxzc⟩ := hz c (hon c hc.1)
    refine ⟨c, z, hzC, hzc, hc.2,
      (SimpleGraph.Adj.reachable (G := S.faceGraph (t, c)) ⟨hadj.symm, hc.2, hc.1⟩).trans hxzc,
      hpr.trans (S.state.conn_of_rel (a := a) ?_)⟩
    exact ⟨hra, hza, hrC, hzC, hyr.symm.trans hxza⟩
  have hgood : Good (D.pos t p) := by
    obtain ⟨a, b, hab⟩ := p.2.2
    have key : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c, hca, hcb⟩ := key a b
    exact ⟨c, p, hp, hab c hca hcb, (D.pos_eq_zero_iff t p c).2 (hab c hca hcb),
      SimpleGraph.Reachable.refl _, S.state.conn_refl hp⟩
  have hend : Good (D.pos t q) := by
    have : ∀ {y y'}, (S.boundaryGraph t).Walk y y' → Good y → Good y' := by
      intro y y' W
      induction W with
      | nil => exact id
      | cons h _ ih => exact fun hy => ih (step h hy)
    exact this W hgood
  obtain ⟨a, r, hrC, hra, hqa, hqr, hpr⟩ := hend
  exact hpr.trans (S.state.conn_of_rel (a := a)
    ⟨hra, (D.pos_eq_zero_iff t q a).1 hqa, hrC, hq, hqr.symm⟩)

/-- The crossings of one component are joined through the skeleton. -/
theorem reachable_skeletonGraph_of_component {φ ψ : S.state.Crossing}
    (h : S.state.componentSetoid φ ψ) : S.skeletonGraph.Reachable
      (D.proj φ.tetrahedron (D.pos φ.tetrahedron φ.near))
      (D.proj ψ.tetrahedron (D.pos ψ.tetrahedron ψ.near)) := by
  let at' : S.state.Crossing → V := fun χ => D.proj χ.tetrahedron (D.pos χ.tetrahedron χ.near)
  suffices FlagSurface.flagSetoid S.state.endPerm S.state.sidePerm S.state.sheetPerm ≤
      Setoid.comap at' S.skeletonGraph.reachableSetoid from this h
  refine FlagSurface.flagSetoid_le (fun χ => ?_) (fun χ => ?_) fun χ => ?_
  · show S.skeletonGraph.Reachable (at' χ) (at' χ.endFlip)
    obtain ⟨-, ht, -, hrel, -⟩ := χ.isOtherEnd_endFlip
    have := hrel.2.2.2.2.map (G' := S.skeletonGraph) ⟨D.proj χ.tetrahedron, fun {y y'} hy =>
      ⟨χ.tetrahedron, y, y', S.faceGraph_le_boundaryGraph _ hy, rfl, rfl⟩⟩
    simp only [at', ht]
    exact this
  · exact SimpleGraph.Reachable.refl (at' χ)
  · show S.skeletonGraph.Reachable (at' χ) (at' χ.sheetFlip)
    rw [show at' χ.sheetFlip = at' χ from
      D.proj_pos_map (χ.tetrahedron, χ.face) χ.near χ.onFace_near]

/-- **The dichotomy.**  Two coloured points of a tetrahedron joined inside it in an exact attached
stage are joined on its boundary, or the crossings at them lie in different components. -/
theorem conn_or_not_component (hex : IsExactGraph S.edges D.Tri) (hS : S.IsAttached) {t : τ}
    {p q : Point N}
    (hp : D.proj t (D.pos t p) ∈ S.coloured) (hq : D.proj t (D.pos t q) ∈ S.coloured)
    (hin : (S.cellGraph t).Reachable (D.pos t p) (D.pos t q)) :
    S.state.Conn t p q ∨ ∀ φ ψ : S.state.Crossing, φ.tetrahedron = t → φ.near = p →
      ψ.tetrahedron = t → ψ.near = q → ¬S.state.componentSetoid φ ψ := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨φ, ψ, hφt, hφ, hψt, hψ, hc⟩ := h
  refine hS.conn_of_reachable hp hq (S.reachable_boundaryGraph hex hin ?_)
  simpa [hφt, hφ, hψt, hψ] using reachable_skeletonGraph_of_component hc

end SweepStage

end NormalSurfaces
