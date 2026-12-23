import Canon.Lemmas.Port.Manifold.Torsion.CellularComplex
import Canon.Lemmas.Port.Topology.SingularHomology.ManifoldTop
import Canon.Lemmas.Port.Topology.SingularHomology.RationalCoefficients
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.LocalAtTarget
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible

/-!
# A finite CW complex is semilocally simply connected

Every point has an open neighbourhood whose inclusion in the complex is null-homotopic, and so
paths in it with the same end points are homotopic in the complex. Away from the centres of the
top cells a skeleton is deformed onto the one below, and around a centre an open cell is a chart.
-/

noncomputable section

open Metric Set Topology

/-- The images of two paths with the same end points under a null-homotopic map are homotopic. -/
theorem ContinuousMap.Nullhomotopic.path_map_homotopic' {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.Nullhomotopic) {a b : X} (p q : Path a b) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := by
  obtain ⟨y, ⟨F⟩⟩ := hf
  have h : ∀ r : Path a b, Path.Homotopic.Quotient.mk (r.map f.continuous) =
      ((Path.Homotopic.Quotient.mk (F.evalAt a)).trans
        (Path.Homotopic.Quotient.refl y)).trans
          (Path.Homotopic.Quotient.mk (F.evalAt b)).symm := by
    intro r
    have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F r)
    simp only [Path.Homotopic.Quotient.mk_trans] at e
    replace e : (Path.Homotopic.Quotient.mk (r.map f.continuous)).trans
        (Path.Homotopic.Quotient.mk (F.evalAt b)) =
        (Path.Homotopic.Quotient.mk (F.evalAt a)).trans (Path.Homotopic.Quotient.refl y) := e
    refine Eq.trans ?_ (congrArg
      (fun z ↦ z.trans (Path.Homotopic.Quotient.mk (F.evalAt b)).symm) e)
    exact ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans ((congrArg _
      (Path.Homotopic.Quotient.trans_symm _)).trans (Path.Homotopic.Quotient.trans_refl _))).symm
  exact Path.Homotopic.Quotient.eq.1 ((h p).trans (h q).symm)

end
