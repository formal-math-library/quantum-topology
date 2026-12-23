/-
Flow lines that differ by a gauge transformation and a shift of the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath

/-!
# Flow lines up to gauge transformations

Paths of pairs that differ by a gauge transformation and a shift of the time are considered as the
same. This is an equivalence relation, and the ends of such flow lines differ by gauge
transformations.

## Main results

* `SeibergWitten.VortexSurface.IsSameLine.symm`, `SeibergWitten.VortexSurface.IsSameLine.trans`: the
  relation.
* `SeibergWitten.VortexSurface.IsSameLine.exists_gaugeField_eq`: the ends.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {r : ℝ}
  {y z : ℝ → MonopoleFloer.Field Y} (h : IsSameLine P r y z)
include h

/-- The relation is symmetric. -/
theorem IsSameLine.symm : IsSameLine P r z y := by
  obtain ⟨g, hg, s, h⟩ := h
  refine ⟨_, inv_mem_gaugeGroup hg, -s, fun t => ?_⟩
  rw [h, neg_add_cancel_right]
  exact (gaugeField_inv_gaugeField (P.datum r).field_ne_zero hg _).symm

/-- The relation is transitive. -/
theorem IsSameLine.trans {w : ℝ → MonopoleFloer.Field Y} (h' : IsSameLine P r z w) :
    IsSameLine P r y w := by
  obtain ⟨g, hg, s, h⟩ := h
  obtain ⟨g', hg', s', h'⟩ := h'
  refine ⟨_, mul_mem_gaugeGroup hg' hg, s + s', fun t => ?_⟩
  rw [h, h', ← add_assoc]
  exact gaugeField_gaugeField (P.datum r).field_ne_zero hg hg' _

/-- **The ends of flow lines** that are the same differ by gauge transformations. -/
theorem IsSameLine.exists_gaugeField_eq {p q p' q' : MonopoleFloer.Field Y} {m n : ℤ}
    (hy : IsLineBetween P r p q m y) (hz : IsLineBetween P r p' q' n z) (hp : IsSmoothField p')
    (hq : IsSmoothField q') :
    (∃ g ∈ gaugeGroup Y, gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g p' = p) ∧
      ∃ g ∈ gaugeGroup Y, gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g q' = q := by
  have h0 := (P.datum r).field_ne_zero
  have hu := SeibergWitten.contMDiff_direction (P.datum r).isLocalFrameOn (P.datum r).field
    (P.datum r).contMDiff_field h0
  obtain ⟨g, hg, s, h⟩ := h
  obtain ⟨a, ha, hy, -⟩ := hy
  obtain ⟨b, hb, hz, -⟩ := hz
  have hbq := isSmoothField_gaugeField hu hb hq
  have hs (t : ℝ) := isSmoothField_slice hz.smooth (t + s)
  obtain rfl := funext h
  refine ⟨⟨g, hg, ((hz.tendsto_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id)).gaugeField
    hu hg hs hp).eq hy.tendsto_atBot⟩, ?_⟩
  have h1 := ((hz.tendsto_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id)).gaugeField
    hu hg hs hbq).eq hy.tendsto_atTop
  exact ⟨_, mul_mem_gaugeGroup (mul_mem_gaugeGroup hb hg) (inv_mem_gaugeGroup ha),
    (gaugeField_gaugeField h0 (inv_mem_gaugeGroup ha) (mul_mem_gaugeGroup hb hg) q').symm.trans <|
      (congrArg _ ((gaugeField_gaugeField h0 hg hb q').symm.trans h1)).trans
        (gaugeField_inv_gaugeField h0 ha q)⟩

end SeibergWitten.VortexSurface
