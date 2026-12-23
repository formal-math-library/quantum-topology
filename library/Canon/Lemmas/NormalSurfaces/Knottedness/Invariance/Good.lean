/-
A step of the hierarchy keeps good stages good.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CutExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.OpsExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.PlateExact
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.SphereCaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Stage

/-!
# Good stages through a step

Cutting along a pattern and purging keep the stages good, as far as this does not depend on the
pattern: usefulness and connected boundary are given separately.

## Main results

* `PatternedComplex.IsGoodStage.of_isPurgedBy`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C C' : PatternedComplex}

/-- **A step keeps good stages good**, given usefulness and connected boundary. -/
theorem IsGoodStage.of_isPurgedBy (hG : C.IsGoodStage) {P : C.Pattern}
    {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (h : (C.cut P).IsPurgedBy V rs C')
    (huseful : C'.IsUseful) (hconn : C'.HasConnectedBoundary) : C'.IsGoodStage := by
  classical
  have hs := hG.steady.cut P
  have hsep := hG.separateCaps.cut hG.steady P
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  have hm := hG.closedMarks.cut hG.separateCaps hG.steady P
  have hV : ∀ d ∈ V, (C.cut P).kind d ≠ .cap := fun _ hd => h.1.kind_ne_cap hsep hd
  have hfit : ∀ D : (C.cut P).PlateData, D.IsPlateOf ((C.cut P).keptDarts rs)
      ((C.cut P).receivedPlates rs) →
        D.IsFitting ∧ ∀ i, D.succ i ≠ i := fun D hD =>
    ⟨h.2.1.isFitting hs hsep hseam hm h.1 hD, hD.succ_ne fun p hp => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      simpa using h.2.1.two_le (hG.embedded.cut P) r hr⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h.invariants (hG.spherical.cut (P := P))
    (hG.capped.cut P) (hG.bridgeless.cut P) hs hsep hseam hm hV hfit
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, hconn, ?_, h₈, h₉, huseful,
    h.hasEmbeddedRegions (hG.embedded.cut P)⟩
  · exact h.hasSphereCaps (hG.spherical.cut (P := P)) (hG.capped.cut P) (hG.bridgeless.cut P) hs
      hsep hseam hm hV hfit (hG.sphereCaps.cut hG.steady hG.separateCaps P)
  · obtain ⟨hprod, hlist, D, W, hW, L, hL, hE, hplates, -, -, -, htable⟩ := h
    obtain rfl := table_injective htable
    exact (((hlist.isExact_plated hs (hG.capped.cut P) hseam hprod hplates
      (hG.exact.cut hG.spherical P)).unglue hW).restrict hL).truncateSeamed hE

end NormalSurfaces.Knottedness.PatternedComplex
