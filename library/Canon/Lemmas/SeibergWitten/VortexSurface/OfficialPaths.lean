/-
Official solutions of moving equations as paths of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Solutions on moving cylinders as paths

If the metric does not change, then the counted solutions of the equations on a moving cylinder are,
up to gauge transformations, paths of pairs that solve the equations with the small further terms.
These paths converge to monopoles of the classes of the ends.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isPerturbedLine_of_mem_solutions`
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hP : ∀ t, P.frame t = P.frame 0) {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
  {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
  (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
  (hF : F.IsCylindrical W) {R : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E}
  {ε : E × E} {θ : ℝ → Y → Fin 3 → ℝ} (hs : IsSmallChange P L R ε θ F)
  {a : c.datum.CriticalClass} {a' : c'.datum.CriticalClass}
include hP hW hF hs

/-- **Counted solutions on a moving cylinder are paths** up to gauge transformations, if the metric
does not change. -/
theorem exists_isPerturbedLine_of_mem_solutions {v : ℝ × Y → PairSpace}
    (hv : ((), v) ∈ (F.problem fun _ _ => ()).solutions
      {v | v.2 ∈ withLimits (SpincBundle.Ends.toEnd W) (SpincBundle.Continuation.limits a a')}) :
    ∃ x y z, a.IsRepresentedBy x ∧ a'.IsRepresentedBy y ∧
      IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
        (SliceDatum.smallChange R (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε) x y z ∧
      TendsToField (P.frame 0) atTop z y ∧
      (P.line L).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)) := by
  have h1 {e e' : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y) ≃ (ℝ × Y → PairSpace)} (h : e = e')
      (f : (ℝ → MonopoleFloer.Field Y) → ℝ → MonopoleFloer.Field Y) (v : ℝ × Y → PairSpace) :
      e (0, f (e.symm v).2) = e' (0, f (e'.symm v).2) := by rw [h]
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  obtain ⟨z, y, hz, hzx, hzy, hy, hvz, -⟩ := exists_isFlowOn_of_isShift hP hW
    hs.metric_eq_one hF (fun v hv => (hs.term_eq v hv).trans
      (h1 (P.pathEquiv_datum (Q := P.comp L.contDiff) rfl 0 0).symm (fun z t =>
        SliceDatum.smallChange R (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t (z t)) v))
    hv.2 hv.1 hx
  exact ⟨x, y, z, hx, hy, ⟨hz.1, fun t => hz.2 t trivial, hzx, fun _ => 1,
    ⟨contMDiff_const, fun _ => norm_one⟩,
      (gaugeField_one (he := P.isLocalFrameOn 0) (u := (P.datum 0).field) y).symm ▸ hzy⟩, hzy, hvz⟩

end DataPath

end FurtherProofs.MonopoleKnot
