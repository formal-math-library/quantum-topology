/-
The complex orientations of the two complex linear operators along a path of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComplexPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PathsBetween

/-!
# The complex orientations of `pathOperator` and `∂̄_B + ∂̄_B*`

Let `B` be a smooth path of connections over a closed bifold which approaches its limits
exponentially, for example a trajectory.  The complex linear part `C_B` of the linearised operator
along `B` and the operator `∂̄_B + ∂̄_B*` differ by a complex linear term of order zero
(`FarTopology.Excision.exists_isOrderZero_pathOperator_eq`).  Both are complex linear, so their
determinant lines have complex orientations.  These agree: complex linear operators join `C_B` to
`∂̄_B + ∂̄_B*`, and transport along them carries the one orientation to the other.

Over the cylinder the straight line between `C_B` and `∂̄_B + ∂̄_B*` need not consist of Fredholm
operators, because eigenvalues of the limits may cross zero.  So the operators are joined from one
end to the other: `C_B` after an operator of the limit `α`, which changes from `∂̄_α + ∂̄_α*` to the
complex linear part, is carried to `∂̄_B + ∂̄_B*` before the same operator of the limit `β`.

## Main definition

* `FarTopology.Excision.IsPathBetween`: paths of connections with limits.

## Main results

* `FarTopology.Excision.IsPathBetween.exists_isComplexFraming`: the operators have complex framings.
* `FarTopology.Excision.IsPathBetween.transportSign_iff`: **the complex orientations agree.**
-/

open scoped ContDiff Manifold
open Set InstantonWeb
open FarTopology.Excision.TwistedFloerData (slideTime)
open InstantonWeb.Dolbeault (cylinderOperator)
open FurtherProofs.Orbifold.Official
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.Excision

/-- The smooth path `B` of connections approaches the connections `α` and `β` exponentially. -/
structure IsPathBetween {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K} (P : BifoldBundle A)
    (α β : FrameOneForm A) (B : ℝ → FrameOneForm A) : Prop where
  isConnection (t : ℝ) : P.IsConnection (B t)
  isConnection_left : P.IsConnection α
  isConnection_right : P.IsConnection β
  contDiffOn (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)
  isExpSmall_left : IsExpSmall (Iic 0) fun t => ((0 : FrameZeroForm A), B t - α)
  isExpSmall_right : IsExpSmall (Ici 0) fun t => ((0 : FrameZeroForm A), B t - β)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K w : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A} (ξ : OrbifoldField g)
  {π : Perturbation A univ w} {P : BifoldBundle A} {L : SpinLift P (univ \ (K ∪ w))}
  {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}

/-- Trajectories are such paths. -/
theorem _root_.InstantonWeb.IsFlowLine.isPathBetween (h : IsFlowLine g π L α β B)
    (hα : P.IsConnection α) (hβ : P.IsConnection β) : IsPathBetween P α β B :=
  ⟨h.1, hα, hβ, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

namespace IsPathBetween

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (h : IsPathBetween P α β B)

include ho hA h

variable (π L) in
/-- **The complex linear operators** along a path of connections and at its limit have complex
framings. -/
theorem exists_isComplexFraming :
    (∃ b : Border (PairPaths A) (PairPaths A), b.IsComplexFraming (pathOperator ξ π L B fun _ => 1)
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections P)
      (orientingSections P) (pointEvaluations A)) ∧
    (∃ b : Border (PairPaths A) (PairPaths A), b.IsComplexFraming
      (fun u t => restrictToCharts (cylinderOperator g ξ.toFun B u t)) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P)
      (pointEvaluations A)) ∧
    ∃ c : Border (PairPaths A) (PairPaths A), c.IsComplexFraming (dolbeaultSwitch ξ π L α)
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections P)
      (orientingSections P) (pointEvaluations A) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let N : BifoldSlice := ⟨M, K, A, ho, hA, g, P, α, h.isConnection_left⟩
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA π L h.isConnection_left
  exact BifoldSlice.exists_isComplexFraming (N := N) ξ hS h.isConnection_left h.isConnection_right
    h.isConnection (isPathBetween_toForm g ho hA h.isConnection_left h.isConnection_left
      h.isConnection_right h.isConnection h.contDiffOn h.isExpSmall_left h.isExpSmall_right)

/-- **The complex orientations** of the complex linear part of the linearised operator and of
`∂̄_B + ∂̄_B*` **agree**: complex linear operators join the two, and transport along them carries
complex framings to complex framings with the sign one. -/
theorem transportSign_iff {b c b' c' : Border (PairPaths A) (PairPaths A)}
    (hb : b.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hc : c.IsComplexFraming (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hb' : b'.IsComplexFraming (fun u t => restrictToCharts (cylinderOperator g ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections P)
      (orientingSections P) (pointEvaluations A))
    (hc' : c'.IsComplexFraming (dolbeaultSwitch ξ π L β) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    {σ : ℤ} :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
      (fun r => dolbeaultHomotopy ξ π L (fun t => B (slideTime T r t)) (fun _ => 1)
        fun t => Real.smoothTransition (-slideTime (-T) r t))
      (orientingSections P) (orientingSections P) (pointEvaluations A)
      ((b.transport (translate T) (translate (-T))).append
        (c.transport (translate (-T)) (translate T)))
      ((b'.transport (translate (-T)) (translate T)).append
        (c'.transport (translate T) (translate (-T)))) σ) ↔ σ = 1 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let N : BifoldSlice := ⟨M, K, A, ho, hA, g, P, α, h.isConnection_left⟩
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA π L h.isConnection_left
  exact BifoldSlice.transportSign_iff_of_isComplexFraming (N := N) ξ hS h.isConnection_left
    h.isConnection_right h.isConnection (isPathBetween_toForm g ho hA h.isConnection_left
      h.isConnection_left h.isConnection_right h.isConnection h.contDiffOn h.isExpSmall_left
        h.isExpSmall_right) hb hc hb' hc'

end IsPathBetween

end FarTopology.Excision
