/-
The local invariants of the first stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Start
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateCells

/-!
# The local invariants of the first stage

The first stage of coherently ordered tetrahedra has spheres as boundaries of its cells, no edge
with one region on both sides, steady bridges and no lake meeting a cap inside a cell.  So its
caps are separate, its vertices are regular and their links are discs.
-/

namespace NormalSurfaces.Knottedness

open Equiv PatternedComplex TruncatedTetrahedron Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

namespace TruncatedTetrahedron

/-- Beside a triangle lie hexagons that reach its vertex. -/
theorem hexagon_of_flip_triangle : ∀ (x : Dart) (a : Fin 4), region (flip x) = .triangle a →
    ∃ b, region x = .hexagon b ∧ a ≠ b := by
  decide +kernel

end TruncatedTetrahedron

namespace Stage

/-- A dart along a rim stays in its tetrahedron and region. -/
theorem region_of_sameRegion (h : IsStageData v) {d e : Fin (n * 36)}
    (hde : (stage v h).SameRegion d e) :
    (dartEquiv n e).1 = (dartEquiv n d).1 ∧
      region (dartEquiv n e).2 = region (dartEquiv n d).2 := by
  obtain ⟨k, rfl⟩ := hde.exists_iterate
  clear hde
  have step : ∀ x : Fin (n * 36), (dartEquiv n (turn n (reverse n x))).1 = (dartEquiv n x).1 ∧
      region (dartEquiv n (turn n (reverse n x))).2 = region (dartEquiv n x).2 := fun x => by
    simp only [dartEquiv_lift, region_rot_flip, and_self]
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have e : (stage v h).next^[k + 1] d = turn n (reverse n ((stage v h).next^[k] d)) :=
      Function.iterate_succ_apply' (f := (stage v h).next) k d
    exact ⟨(congrArg (fun y => (dartEquiv n y).1) e).trans ((step _).1.trans ih.1),
      (congrArg (fun y => region (dartEquiv n y).2) e).trans ((step _).2.trans ih.2)⟩

/-- No edge of the stage has one region on both sides. -/
theorem isBridgeless_stage (h : IsStageData v) : (stage v h).IsBridgeless := by
  suffices ∀ d : Fin (n * 36), ¬ (stage v h).SameRegion d (reverse n d) from this
  intro d hd
  have := (region_of_sameRegion h hd).2
  simp only [dartEquiv_lift] at this
  exact region_flip_ne _ this

/-- In the stage no lake meets a cap inside a cell. -/
theorem kindOf_flip_ne_cap {d : Fin n × Dart} (hd : kindOf v d = .lake) :
    kindOf v (d.1, TruncatedTetrahedron.flip d.2) ≠ .cap := by
  intro hc
  cases hr : region (TruncatedTetrahedron.flip d.2) with
  | hexagon a => simp only [kindOf, hr] at hc; split at hc <;> simp at hc
  | triangle a =>
    obtain ⟨b, hb, hab⟩ := hexagon_of_flip_triangle _ _ hr
    simp only [kindOf, hr] at hc
    split at hc
    · simp at hc
    next hn =>
      simp only [kindOf, hb] at hd
      split at hd
      · simp at hd
      next hp =>
        exact hn ⟨(d.1, b), by simpa using hp,
          Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hab, Finset.mem_univ _⟩)⟩

/-- The third region at a truncated bridge is a lake. -/
theorem kindOf_third_of_boundaryBridge (h : IsStageData v) {d : Fin (n * 36)}
    (hd : boundaryBridge v d = true) :
    kindOf v (dartEquiv n (turn n (turn n d))) = .lake := by
  simp only [boundaryBridge, decide_eq_true_eq, dartEquiv_lift] at hd
  obtain ⟨h₁, h₂, p, hp, hm, -⟩ := hd
  simp only [dartEquiv_lift, kindOf, (long_of_glued_glued h h₁ h₂).2]
  rw [if_pos ⟨p, hp, hm⟩]

end Stage

namespace IsStageData

variable (h : IsStageData v)

/-- The cells of the first stage are balls. -/
theorem isSpherical_start : h.start.IsSpherical :=
  (isSpherical_stage h).truncate _

/-- No edge of the first stage has one region on both sides. -/
theorem isBridgeless_start : h.start.IsBridgeless :=
  (isBridgeless_stage h).truncate _

/-- The bridges of the first stage are steady. -/
theorem hasSteadyBridges_start : h.start.HasSteadyBridges :=
  fun _ hd => h.kind_flip_glue_start hd

/-- In the first stage no lake meets a cap inside a cell. -/
theorem kind_flip_ne_cap_start {d : Fin h.start.size} (hd : h.start.kind d = .lake) :
    h.start.kind (h.start.flip d) ≠ .cap := by
  obtain ⟨u, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective d
  rw [show h.start.kind (truncEquiv _ u) = _ from truncate_kind _ u] at hd
  rw [show h.start.flip (truncEquiv _ u) = _ from truncate_flip _ u,
    show h.start.kind (truncEquiv _ _) = _ from truncate_kind _ _]
  rcases u with x | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · revert x
    show ∀ x : Fin (n * 36), _
    intro x hx
    by_cases hb : boundaryBridge v x = true
    · simp [truncFlip, hb, truncKind]
    · simp only [truncFlip, dif_neg hb, truncKind] at hx ⊢
      show kindOf v (dartEquiv n (reverse n x)) ≠ .cap
      rw [dartEquiv_lift]
      exact kindOf_flip_ne_cap hx
  · simp only [truncFlip, truncKind]
    rw [(isTruncatable_boundaryBridge h).kind e he]
    simp
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he _
    show kindOf v (dartEquiv n (turn n (turn n e))) ≠ .cap
    rw [kindOf_third_of_boundaryBridge h he]
    simp
  · simp [truncFlip, truncKind]

/-- In the first stage lakes and caps lie in separate parts of the boundary. -/
theorem hasSeparateCaps_start : h.start.HasSeparateCaps :=
  h.hasSteadyBridges_start.hasSeparateCaps fun _ hd => h.kind_flip_ne_cap_start hd

/-- Each vertex of the first stage is one point of its boundary. -/
theorem hasRegularVertices_start : h.start.HasRegularVertices :=
  h.hasSteadyBridges_start.hasRegularVertices h.isVertexCapped_start

/-- The links of the vertices of the first stage are discs. -/
theorem hasDiscLinks_start : h.start.HasDiscLinks :=
  h.hasSteadyBridges_start.hasDiscLinks h.isVertexCapped_start

/-- The first stage has no marks. -/
theorem mark_start (d : Fin h.start.size) : h.start.mark d = false := by
  obtain ⟨u, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective d
  rw [show h.start.mark (truncEquiv _ u) = _ from truncate_mark _ u]
  rcases u with x | e | e | e <;> rfl

/-- The empty pattern has no loose end. -/
theorem hasClosedMarks_start : h.start.HasClosedMarks :=
  fun d hd => by simp [IsLineDart, h.mark_start d] at hd

end IsStageData

end NormalSurfaces.Knottedness
