/-
The numbers of a count map come from trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterCycles
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories

/-!
# The trajectories behind count maps

A count map on a still cylinder has a nonzero entry only if some solution of dimension zero in the
region leads from one generator to the other one. It is a trajectory, in some gauge. So labels do
not rise, if the solutions keep the region.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsCountMap.exists_isFlowOn`: the trajectories.
* `FurtherProofs.MonopoleKnot.DataPath.IsCountMap.exists_le`: the labels.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {b : (ℝ → MonopoleFloer.Field Y) → ℝ}
  {f : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}

/-- **The numbers of a count map** come from trajectories in the region, which keep the degree. -/
theorem IsCountMap.exists_isFlowOn (hf : IsCountMap X X' p b f)
    (hb : (P.still s).theory.IsCondition fun (_ : Unit) v => b ((P.datum s).pathEquiv.symm v).2)
    {σ : X.toChange.datum.CriticalClass} {g : X'.toChange.datum.CriticalClass}
    (hg : f (single σ 1) g ≠ 0) {x : MonopoleFloer.Field Y} (hx : σ.IsRepresentedBy x) :
    ∃ z y, IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field p univ z ∧
      TendsToField (P.datum s).frame atBot z x ∧ TendsToField (P.datum s).frame atTop z y ∧
      g.IsRepresentedBy y ∧ b z < 0 ∧
      ∀ {k : ℤ}, X.toChange.datum.HasDegree x k → X'.toChange.datum.HasDegree y k := by
  obtain ⟨r, r', W, F, hF, η, hW, -, hFp, -, rfl⟩ := hf
  have : Finite X'.toChange.datum.CriticalClass := X'.counted.isRegular.finite_criticalClass
  have h0 : W.clockEntries hF (fun _ => ()) (fun v => b ((P.datum s).pathEquiv.symm v).2) σ g ≠ 0 :=
    fun h => hg ((congrArg (η • ·) ((AdmissibleFloer.mapOfMatrix_single_apply _ σ (1 : ℤ) g).trans
      ((one_mul _).trans h))).trans (smul_zero η))
  obtain ⟨v, hv, hvb⟩ := SpincBundle.Continuation.exists_mem_solutions h0
  obtain ⟨z, y, hz, hzx, hzy, hy, hvz, hk⟩ := hW.exists_isFlowOn hF hFp hv.2.1 hv.1 hx
  have h1 : b ((P.datum s).pathEquiv.symm v).2 = b z :=
    (hb.eq_of_isGaugeEquivalent () hv.1.isField hvz).trans
      (congrArg (fun w => b w.2) ((P.datum s).pathEquiv.symm_apply_apply (0, z)))
  exact ⟨z, y, hz, hzx, hzy, hy, h1 ▸ hvb, fun h => by
    simpa using hk (j := 0) (by simpa using hv.2.2) h⟩

/-- **Labels do not rise** along the numbers of a count map, if the solutions keep the region. -/
theorem IsCountMap.exists_le (hf : IsCountMap X X' p b f)
    (hb : (P.still s).theory.IsCondition fun (_ : Unit) v => b ((P.datum s).pathEquiv.symm v).2)
    {l : GradedLabel A} (h : KeepsRegion X X' l p b) {σ : X.toChange.datum.CriticalClass}
    (hσ : ∃ y ∈ lab l, σ.IsRepresentedBy y) {g : X'.toChange.datum.CriticalClass}
    (hg : f (single σ 1) g ≠ 0) : ∃ m ≤ l, ∃ y ∈ lab m, g.IsRepresentedBy y := by
  obtain ⟨x, hxl, hx⟩ := hσ
  obtain ⟨z, y, hz, hzx, hzy, hy, hbz, hk⟩ := hf.exists_isFlowOn hb hg hx
  have hx' := hx.isMonopole.toIsStationary
  have hy' := hy.isMonopole.toIsStationary
  obtain ⟨k, hxk⟩ :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps (D := X.toChange.datum) hx'.smooth)
  obtain ⟨m, hm, hym, -⟩ := h hz hzx hzy hx' hy' hx' hy' le_rfl le_rfl hxk (hk hxk) (by omega)
    le_rfl hxl hbz.le le_rfl hxl
  exact ⟨m, hm, y, hym, hy⟩

end FurtherProofs.MonopoleKnot.DataPath
