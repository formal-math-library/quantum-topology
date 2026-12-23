/-
Regular monopole equations on moving cylinders near one time of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineFamily

/-!
# Standard equations on moving cylinders

Regular equations on a moving cylinder give a continuation map.  The standard ones have the metric
of the cylinder, and between the perturbations of the ends they are perturbed by a form near those
of the path of data.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsStandard`: these equations.
-/

open MonopoleFloer Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {s s' : V} (L : TimeLine s s')
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Regular equations on the moving cylinder for its own metric.  Their perturbation is near the
one-forms of the path, and besides those of the ends it is a form. -/
structure IsStandard {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
    (hr : ((P.datum s).perturb hq).IsRegular) (d : ((P.datum s).perturb hq).OrientationData)
    (hr' : ((P.datum s').perturb hq').IsRegular) (d' : ((P.datum s').perturb hq').OrientationData)
    (ρ : ℝ) (n : ℕ) (Q : (P.line L).Family Unit) : Prop where
  metric_eq_one : Q.metric () = 1
  isOver : Q.IsOver (P.ends L hr d hr' d')
  exists_eq_endTerm (m : Q.Index) : ∃ k, Q.neckTerm m = (P.ends L hr d hr' d').endTerm k
  time_lt {x : ℝ × Y} : x ∈ Q.core → (P.ends L hr d hr' d').time x < 3
  isRegularOver : Q.IsRegularOver (P.ends L hr d hr' d') (fun _ _ => ()) univ 2
  isNearTerm : P.IsNearTerm L q q' ρ n (Q.term ())

end FurtherProofs.MonopoleKnot.DataPath
