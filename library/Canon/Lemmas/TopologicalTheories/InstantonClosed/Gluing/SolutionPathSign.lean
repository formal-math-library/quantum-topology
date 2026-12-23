/-
The sign of a solution of index zero as the sign of its path of operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign

/-!
# Solutions of index zero as paths

The sign of a solution of index zero of the equation of interpolating data is the sign of its path
of operators for a framing without unknowns and equations.

* `FarTopology.InstantonClosed.pathOperator_operatorAt_zero`: the operator without deformation.
* `FarTopology.InstantonClosed.isSolutionSign_of_isPathSign`: the sign of the path is a sign of
  the solution, so it is the sign when that is unique.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- Without deformation the operator of the path of operators of interpolating data along `A` is
the linearised operator. -/
theorem pathOperator_operatorAt_zero (A : ℝ → Form M) :
    pathOperator (fun t => H.operatorAt t (A t)) (fun _ => 0) = H.linearizedOperator A := by
  funext u t
  simp [pathOperator, deformedOperator, Homotopy.linearizedOperator, sub_eq_add_neg]

variable {H}

/-- **The sign of the path of a solution of index zero is a sign of the solution.** -/
theorem isSolutionSign_of_isPathSign {d : OrientationData P π} {d' : OrientationData P' π'}
    {a : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'} {A : ℝ → Form M}
    {g : M → ℍ[ℝ]} (hA : (A, g) ∈ H.indexZeroSolutions d d' a b)
    {bA : Border (PairPath M) (PairPath M)} (hm : bA.m = 0) (hn : bA.n = 0)
    (hb : IsPathFraming e (fun t => H.operatorAt t (A t)) bA) {s : ℤ}
    (hs : IsPathSign e (fun t => H.operatorAt t (A t)) bA (d.framing a)
      ((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) s) :
    H.IsSolutionSign d d' a b A s := by
  obtain ⟨c, hc, R, h⟩ := hs
  obtain ⟨T₀, hT₀⟩ := exists_transportSign_switchTime_of_segments h
  refine ⟨g, hA, bA, c, hm, hn, ?_, ?_, T₀, fun T hT => ?_⟩
  · rw [← pathOperator_operatorAt_zero, ← coe_orientationSubmodule]
    exact hb.2
  · rw [← coe_orientationSubmodule]
    exact hc
  · rw [← coe_orientationSubmodule]
    exact hT₀ T hT

end FarTopology.InstantonClosed

end
