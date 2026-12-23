/-
Gauge transformations between pairs with the same label do not depend on the frame.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Line
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Lines.Following

/-!
# Shifts of labels in two frames

Let two data have the same direction in frames of the same orientation. Then a gauge transformation
changes the degrees for both data by the same number, and it multiplies the spinors by the same unit
quaternions. So labels that see the spinors only have shifts for both data or for none.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.hasShifts_of_direction_eq`
-/

open scoped ContDiff Manifold
open Manifold MonopoleFloer SeibergWitten

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {P : DataPath Y V} {P' : DataPath Y V'} {p : V} {p' : V'} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}

/-- **Labels have shifts for both data** if these have the same direction in frames of the same
orientation, and if the labels of smooth pairs depend on the spinors only. -/
theorem hasShifts_of_direction_eq (hd : P'.direction = P.direction)
    (hdet : ∀ y, 0 < (frameMatrix (P.isLocalFrameOn p) (P'.frame p') y).det)
    (hlab : ∀ {x x' : MonopoleFloer.Field Y}, IsSmoothField x → IsSmoothField x' → x'.2 = x.2 →
      ∀ l, x' ∈ lab l ↔ x ∈ lab l)
    (h : (P.datum p).HasShifts lab) : (P'.datum p').HasShifts lab := by
  have hs (D : SliceDatum) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      {z : MonopoleFloer.Field D.Slice} (hz : IsSmoothField z) :
      IsSmoothField (gaugeField D.isLocalFrameOn D.field g z) :=
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) hg hz
  intro m m' x x' hm hm' hx hx' hmm
  obtain ⟨g, hg, h1⟩ := h hm hm' hx hx' hmm
  refine ⟨g, hg, fun z hz => ⟨fun hzm => (hlab (hs (P.datum p) hg hz) (hs (P'.datum p') hg hz)
    (funext fun y => ?_) m').2 ((h1 z hz).1 hzm), fun k hk => ?_⟩⟩
  · exact congrArg (fun n => spinorSMul n (g y) (z.2 y))
      ((P'.direction_datum p' y).trans (hd ▸ (P.direction_datum p y).symm))
  · obtain ⟨k₀, hk₀⟩ : ∃ n, (P.datum p).HasDegree z n :=
      SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hz)
    obtain ⟨l, hl, -⟩ := SliceDatum.HasDegree.gaugeField (D := P'.datum p') hk hz hg
    have h2 := VortexSurface.sub_eq_sub_of_hasDegree
      (P := P.comp (σ := fun _ : ℝ => p) contDiff_const)
      (P' := P'.comp (σ := fun _ : ℝ => p') contDiff_const) (s := 0) (t := 0) hd hdet hg hz hz hk₀
      ((h1 z hz).2 _ hk₀) hk hl
    rwa [show k + m'.degree - m.degree = l by omega]

end FurtherProofs.MonopoleKnot.DataPath
