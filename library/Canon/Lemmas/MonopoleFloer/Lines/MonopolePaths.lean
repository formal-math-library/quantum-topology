/-
Counted monopoles on moving cylinders with a constant metric.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames

/-!
# Monopoles on a moving cylinder as trajectories

The monopoles of a dimension `d` with given limits are trajectories in some gauge.  The trajectory
may begin with any monopole of the first class, and the degree falls by `d`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isFlowOn_of_mem_solutions`
-/

open Filter Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {L : TimeLine s s'} {F : (P.line L).Family Unit}
  (hF : F.metric () = 1) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : ∀ v, (P.line L).theory.IsField v → F.term () v =
    (P.datum 0).pathEquiv (0, fun t => p t (((P.datum 0).pathEquiv.symm v).2 t)))
include hP hF hp

/-- **Monopoles on a moving cylinder** are trajectories, in some gauge, and the degree falls by
their dimension. -/
theorem exists_isFlowOn_of_mem_solutions {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {hr : c.datum.IsRegular} {o : c.datum.OrientationData} {hr' : c'.datum.IsRegular}
    {o' : c'.datum.OrientationData} (hFc : F.IsCylindrical ((P.toLine L).change c c').ends)
    {a : c.datum.CriticalClass} {a' : c'.datum.CriticalClass} {d : ℤ} {v : ℝ × Y → PairSpace}
    (hv : let V : (P.line L).Continuation (hr.counted o) (hr'.counted o') :=
        ((P.toLine L).change c c').ends
      ((), v) ∈ (F.problem fun _ _ => ()).solutions (SpincBundle.Ends.ofDimension V
        (F.problem fun _ _ => ()) (SpincBundle.Continuation.limits a a') d))
    {x : MonopoleFloer.Field Y} (hx : a.IsRepresentedBy x) :
    ∃ z y, IsFlowOn (P.datum 0).isLocalFrameOn (P.datum 0).field p univ z ∧
      TendsToField (P.frame 0) atBot z x ∧ TendsToField (P.frame 0) atTop z y ∧
      a'.IsRepresentedBy y ∧
      (P.line L).theory.IsGaugeEquivalent ((P.datum 0).pathEquiv (0, z)) v ∧
      ∀ k, c.datum.HasDegree x k → c'.datum.HasDegree y (k - d) := by
  have h1 {e e' : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y) ≃ (ℝ × Y → PairSpace)} (h : e = e')
      (v : ℝ × Y → PairSpace) :
      e (0, fun t => p t ((e.symm v).2 t)) = e' (0, fun t => p t ((e'.symm v).2 t)) := by rw [h]
  let V : (P.line L).Continuation (hr.counted o) (hr'.counted o') :=
    ((P.toLine L).change c c').ends
  obtain ⟨z, y, hz, hzx, hzy, hy, hvz, h⟩ := exists_isFlowOn_of_isShift hP (W := V)
    (SpincBundle.Ends.isShift_late _ _) hF hFc (fun v hv => (hp v hv).trans
      (h1 (P.pathEquiv_datum (Q := P.comp L.contDiff) rfl 0 0).symm v)) hv.2.1 hv.1 hx
  exact ⟨z, y, hz, hzx, hzy, hy, (equivalence_isGaugeEquivalent _).symm hvz, fun k hk =>
    h (j := -d) (by rw [neg_neg]; exact hv.2.2) hk⟩

end FurtherProofs.MonopoleKnot.DataPath
