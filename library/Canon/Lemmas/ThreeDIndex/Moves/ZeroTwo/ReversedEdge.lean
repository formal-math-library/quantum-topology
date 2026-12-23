/-
A 0–2 move keeps ideal triangulations.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PullVertex
import Canon.TuraevViro.IdealTriangulation

/-!
# A 0–2 move keeps ideal triangulations

An edge that is glued to itself with its ends exchanged after a 0–2 move is one before it, or the
new edge of valence two, whose two ends are named.

## Main results

* `TuraevViro.GluedTetrahedra.hasReversedEdge_iff_vertexAt`: the edges glued to themselves with
  their ends exchanged, in terms of the ends of the edges.
* `TuraevViro.GluedTetrahedra.ZeroTwoMove.not_hasReversedEdge`: a 0–2 move makes none.
-/

namespace TuraevViro.GluedTetrahedra

open Equiv

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- An edge is glued to itself with its ends exchanged exactly when its two ends are one vertex of
the cusp triangulation. -/
theorem hasReversedEdge_iff_vertexAt (T : GluedTetrahedra M) : T.HasReversedEdge ↔
    ∃ t b c, ∃ h : b ≠ c, T.vertexAt ⟨(t, b, c), h⟩ = T.vertexAt ⟨(t, c, b), h.symm⟩ := by
  classical
  constructor
  · rintro ⟨t, b, c, h, e⟩
    refine ⟨t, b, c, h, ?_⟩
    let g : T.Tet × Fin 4 × Fin 4 → Option T.CuspVertex := fun x =>
      if h : x.2.1 ≠ x.2.2 then some (T.vertexAt ⟨x, h⟩) else none
    have hg : ∀ x y, T.DirectedEdgeStep x y → g x = g y := by
      rintro x _ ⟨f, ht, hb, hc, rfl⟩
      by_cases hx : x.2.1 ≠ x.2.2
      · have hy : T.perm f x.2.1 ≠ T.perm f x.2.2 := (T.perm f).injective.ne hx
        simp only [g, dif_pos hx, dif_pos hy]
        exact congrArg some (Quot.sound ⟨f, ht, hb, hc, rfl⟩)
      · have hy : ¬T.perm f x.2.1 ≠ T.perm f x.2.2 := fun h' => hx fun e => h' (congrArg _ e)
        simp only [g, dif_neg hx, dif_neg hy]
    have e' := congrArg (Quot.lift g hg) (Quot.eqvGen_sound e)
    simpa only [g, dif_pos h, dif_pos h.symm, Option.some.injEq] using e'
  · rintro ⟨t, b, c, h, e⟩
    refine ⟨t, b, c, h, ?_⟩
    have key : ∀ x y : T.Corner, Relation.EqvGen T.CornerStep x y →
        Relation.EqvGen T.DirectedEdgeStep x.1 y.1 := fun x y hxy => by
      induction hxy with
      | rel x y hxy => exact .rel _ _ hxy
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact key _ _ (Quot.eqvGen_exact e)

namespace ZeroTwoMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The ends of the new edge differ. -/
theorem vertexAt_new_ne (p : Fin 2) : T'.vertexAt ⟨(m.pillow p, m.label p 2, m.label p 3),
      (m.label p).injective.ne (by decide)⟩ ≠ T'.vertexAt ⟨(m.pillow p, m.label p 3, m.label p 2),
        (m.label p).injective.ne (by decide)⟩ := by
  let P : T'.Tet × Fin 4 × Fin 4 → Prop := fun x => ∃ p, x = (m.pillow p, m.label p 2, m.label p 3)
  have step : ∀ t b a c, a ≠ b → c ≠ b → P (t, a, c) →
      P ((T'.neighbourSide t b).1, T'.gluingPerm t b a, T'.gluingPerm t b c) := by
    rintro _ b _ _ ha hc ⟨p, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Prod.mk.injEq] using h
    obtain ⟨o, rfl⟩ := (m.label p).surjective b
    have ho : o = 0 ∨ o = 1 := (by decide : ∀ o : Fin 4, 2 ≠ o → 3 ≠ o → o = 0 ∨ o = 1) o
      (fun e => ha (congrArg _ e)) fun e => hc (congrArg _ e)
    obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
    exact ⟨p + 1, by simp [h1, h2]⟩
  obtain ⟨q, hq⟩ := exists_lift_cuspVertex (T := T') (fun x => P x.1) fun t b a c _ ha hc =>
    propext ⟨step t b a c ha hc, fun h => by
      have h' := step _ (T'.neighbourSide t b).2 _ _
        (by rw [← gluingPerm_apply_self]; exact (T'.gluingPerm t b).injective.ne ha)
        (by rw [← gluingPerm_apply_self]; exact (T'.gluingPerm t b).injective.ne hc) h
      simpa [neighbourSide_neighbourSide, gluingPerm_neighbourSide] using h'⟩
  intro e
  have e' := congrArg q e
  rw [hq, hq] at e'
  obtain ⟨p', h⟩ := e'.mp ⟨p, rfl⟩
  obtain ⟨h1, h2, -⟩ := by simpa only [Prod.mk.injEq] using h
  rw [m.pillow_injective h1] at h2
  exact absurd ((m.label p').injective h2) (by decide)

include m in
/-- A 0–2 move glues no edge to itself with its ends exchanged. -/
theorem not_hasReversedEdge (hT : ¬T.HasReversedEdge) : ¬T'.HasReversedEdge := by
  rw [hasReversedEdge_iff_vertexAt] at hT ⊢
  obtain ⟨q, hq, hq'⟩ := m.exists_pullVertex
  rintro ⟨t', b, c, h, e⟩
  obtain ⟨p, rfl⟩ | ⟨t, rfl⟩ := m.tet_cases t'
  · obtain ⟨v, rfl⟩ := (m.label p).surjective b
    obtain ⟨w, rfl⟩ := (m.label p).surjective c
    have hvw : v ≠ w := fun e => h (congrArg _ e)
    by_cases h23 : ({v, w} : Finset (Fin 4)) = {2, 3}
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ v w : Fin 4, v ≠ w →
        ({v, w} : Finset (Fin 4)) = {2, 3} → v = 2 ∧ w = 3 ∨ v = 3 ∧ w = 2) v w hvw h23
      exacts [m.vertexAt_new_ne p e, m.vertexAt_new_ne p e.symm]
    · obtain ⟨hv, hw⟩ := faceOf_spec v w hvw h23
      have e' := congrArg q e
      rw [hq' p v w hvw, hq' p w v hvw.symm, m.pullPillow_eq p _ hvw hv hw,
        m.pullPillow_eq p _ hvw.symm hw hv, Option.some.injEq] at e'
      exact hT ⟨_, _, _, _, e'⟩
  · have e' := congrArg q e
    rw [hq t b c h, hq t c b h.symm, Option.some.injEq] at e'
    exact hT ⟨t, b, c, h, e'⟩

end ZeroTwoMove

end TuraevViro.GluedTetrahedra
