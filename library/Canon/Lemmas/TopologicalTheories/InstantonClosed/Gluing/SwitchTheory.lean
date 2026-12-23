/-
What signs of paths between critical points need of the linear theory.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign

/-!
# The switch theory of a perturbed functional

The signs of paths between irreducible critical points are defined, are constant in families and
multiply along spliced paths when the Hessians along every such path have a switchable square,
uniformly along segments, and those along spliced paths are glued.

## Main definitions

* `FarTopology.InstantonClosed.IsEndFraming`: a framing of the operator of a point.
* `FarTopology.InstantonClosed.HasSwitchTheory`: the three requirements.
-/

open scoped Manifold ContDiff Quaternion
open Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The point `α` is an irreducible critical point and `f` a framing of its operator. -/
def IsEndFraming (P : PerturbationFamily e) (π : P.Element) (α : Form M)
    (f : Border (PairPath M) (PairPath M)) : Prop :=
  α ∈ criticalSet P π ∧ IsIrreducible e α ∧ f.IsFraming (endOperator P π α)
    (orientationSubmodule e) (orientationSubmodule e) (evalForms M)

/-- Along paths between irreducible critical points the switch squares are framed, uniformly
along segments, and glue along spliced paths. -/
structure HasSwitchTheory (P : PerturbationFamily e) (π : P.Element) : Prop where
  switchable : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
    IsEndPath e α β A → IsSwitchable e (fun t => hessian P π (A t)) fα fβ
  family : ∀ α β A B fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
    IsEndPath e α β A → IsEndPath e α β B →
      IsSwitchableFamily e (fun σ t => hessian P π ((1 - σ) • A t + σ • B t)) fα fβ
  spliced : ∀ α β γ A B fα fβ fγ, IsEndFraming P π α fα → IsEndFraming P π β fβ →
    IsEndFraming P π γ fγ → IsEndPath e α β A → IsEndPath e β γ B →
      IsGluedPath e atTop (fun t => hessian P π (A t)) (fun t => hessian P π (B t))
        (fun T t => hessian P π (preglue β A B T t)) (fun T : ℝ => -T) id fα fβ fγ

end FarTopology.InstantonClosed

end
