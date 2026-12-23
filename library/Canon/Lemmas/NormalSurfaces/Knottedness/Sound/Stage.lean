/-
What a stage must satisfy for a step to be sound.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.EmbeddedRegions
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Invariants
import Canon.Lemmas.NormalSurfaces.Knottedness.Step

/-!
# Sound stages

The verifier only ever sees stages that a start and steps have made. They satisfy a few local
conditions, with no appeal to knottedness: exactness, usefulness and connected boundary are not
among them. Soundness of a step is proved for these stages.

## Main results

* `IsStageData.isSoundStage_start`: every start is such a stage.
* `PatternedComplex.IsSoundStage.of_isPurgedBy`, `PatternedComplex.IsSoundStage.of_isStep`: steps
  keep it.
-/

namespace NormalSurfaces.Knottedness

namespace PatternedComplex

variable {C C' : PatternedComplex}

/-- A stage on which a step is sound. -/
structure IsSoundStage (C : PatternedComplex) : Prop where
  /-- The cells are balls. -/
  spherical : C.IsSpherical
  /-- Every corner of a cell is on a lake or a cap. -/
  capped : C.IsVertexCapped
  /-- No edge has one region on both sides. -/
  bridgeless : C.IsBridgeless
  /-- Bridges are inside the complex. -/
  steady : C.HasSteadyBridges
  /-- Lakes do not meet caps along edges of the boundary. -/
  separateCaps : C.HasSeparateCaps
  /-- The pattern runs along seams only. -/
  marksOnSeams : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake
  /-- The pattern has no loose end. -/
  closedMarks : C.HasClosedMarks
  /-- No glued region meets an edge twice. -/
  embedded : C.HasEmbeddedRegions

/-- The verticals of a product part are no caps, since the ends beside them are lakes. -/
theorem IsProductSet.kind_ne_cap {V : Finset (Fin C.size)} (hV : C.IsProductSet V)
    (hsep : C.HasSeparateCaps) {d : Fin C.size} (hd : d ∈ V) : C.kind d ≠ .cap := fun h => by
  have := hsep.kind_flip_ne_cap (hV.kind_end d hd)
  rw [C.flip_flip, next_apply, C.kind_next, h] at this
  exact this rfl

/-- A purge of a cut of a sound stage is sound. -/
theorem IsSoundStage.of_isPurgedBy (hC : C.IsSoundStage) {P : C.Pattern}
    {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (h : (C.cut P).IsPurgedBy V rs C') : C'.IsSoundStage := by
  classical
  have hs := hC.steady.cut P
  have hsep := hC.separateCaps.cut hC.steady P
  have hseam := marksOnSeams_cut hC.marksOnSeams P
  have hm := hC.closedMarks.cut hC.separateCaps hC.steady P
  have hfit : ∀ D : (C.cut P).PlateData, D.IsPlateOf ((C.cut P).keptDarts rs)
      ((C.cut P).receivedPlates rs) → D.IsFitting ∧ ∀ i, D.succ i ≠ i := fun D hD =>
    ⟨h.2.1.isFitting hs hsep hseam hm h.1 hD, hD.succ_ne fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      simpa using h.2.1.two_le (hC.embedded.cut P) r hr⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -, -, h₈, h₉⟩ := h.invariants (hC.spherical.cut (P := P))
    (hC.capped.cut P) (hC.bridgeless.cut P) hs hsep hseam hm
    (fun _ hd => h.1.kind_ne_cap hsep hd) hfit
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₈, h₉, h.hasEmbeddedRegions (hC.embedded.cut P)⟩

/-- **A step keeps stages sound.** -/
theorem IsSoundStage.of_isStep (hC : C.IsSoundStage) (h : C.IsStep C') : C'.IsSoundStage := by
  obtain ⟨R, w, hw, V, rs, hp⟩ := h
  exact hC.of_isPurgedBy hp

end PatternedComplex

/-- **Every start is a sound stage.** -/
theorem IsStageData.isSoundStage_start {V : Type*} [DecidableEq V] {n : ℕ}
    {v : Fin n → Fin 4 → V} (h : IsStageData v) : h.start.IsSoundStage :=
  ⟨h.isSpherical_start, h.isVertexCapped_start, h.isBridgeless_start, h.hasSteadyBridges_start,
    h.hasSeparateCaps_start, fun d hd => by simp [h.mark_start d] at hd, h.hasClosedMarks_start,
    h.hasEmbeddedRegions_start⟩

end NormalSurfaces.Knottedness
