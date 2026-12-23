/-
First lemmas: translates of classes of triangles.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.Surface.TypeCompact

/-!
# Translates of classes of triangles: first lemmas
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
theorem IsAttachingFamily.isCurveFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
theorem IsTransversePair.crosses {g g' : Fin d → Circle → S} (h : IsTransversePair g g') :
    Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

end FloerAnalysis
