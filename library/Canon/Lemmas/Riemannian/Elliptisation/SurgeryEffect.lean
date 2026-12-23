/-
What a surgery on a closed 3-manifold provides, and flows with such surgeries.
-/
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Riemannian.RicciFlow
import Canon.Riemannian.SphericalSpaceForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Flows with surgeries that collapse onto new components

The effect of a surgery that the induction for elliptisation uses, stated without the widths that
prove extinction, so that the existence of flows with surgery need not depend on them.

## Main definitions

* `Riemannian.Extinct.IsCollapse`, `Riemannian.Extinct.SurgeryEffect`: what a surgery provides.
* `Riemannian.Extinct.CanFlowTo`: flows with such surgeries up to a horizon.
-/

open Bundle Set Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Extinct

open Coord (Space)
open Surgery (ClosedThree)

/-- A smooth map that does not increase lengths and is an open embedding near `y`, with no other
preimage of the image of `y`: the collapse onto a component at a surgery. -/
def IsCollapse {A B : ClosedThree.{0}}
    (gA : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : A.carrier => TangentSpace (𝓡 3) x))
    (gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : B.carrier => TangentSpace (𝓡 3) x))
    (c : A.carrier → B.carrier) (y : A.carrier) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3) ∞ c ∧
    (∀ x v, gB.inner (c x) (mfderiv (𝓡 3) (𝓡 3) c x v) (mfderiv (𝓡 3) (𝓡 3) c x v) ≤
      gA.inner x v v) ∧
    (∀ x, c x = c y → x = y) ∧
    ∃ O : Set A.carrier, IsOpen O ∧ y ∈ O ∧ IsOpenEmbedding (O.domRestrict c)

/-- What a surgery provides: lower bounds of the scalar curvature that are not positive persist,
and a component with finite fundamental group is a spherical space form if each new component
onto which it collapses is one as soon as its fundamental group is finite. -/
structure SurgeryEffect {A B : ClosedThree.{0}}
    (gA : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : A.carrier => TangentSpace (𝓡 3) x))
    (gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : B.carrier => TangentSpace (𝓡 3) x)) : Prop where
  /-- Non-positive lower bounds of the scalar curvature persist. -/
  le_scal : ∀ κ ≤ 0, (∀ x, κ ≤ Global.scal gA x) → ∀ x, κ ≤ Global.scal gB x
  /-- Space forms pass back over the surgery. -/
  isSphericalSpaceForm : ∀ U : TopologicalSpace.Opens A.carrier,
    IsClosed (U : Set A.carrier) → IsConnected (U : Set A.carrier) →
    ∀ q : U, Finite (FundamentalGroup U q) →
    (∀ V : TopologicalSpace.Opens B.carrier,
      IsClosed (V : Set B.carrier) → IsConnected (V : Set B.carrier) →
      (∃ c, ∃ y ∈ U, IsCollapse gA gB c y ∧ c y ∈ V) →
      ∀ p : V, Finite (FundamentalGroup V p) → IsSphericalSpaceForm 3 V) →
    IsSphericalSpaceForm 3 U

/-- A Ricci flow with surgery runs from the metric `g` at time `a` to the horizon `T`. -/
inductive CanFlowTo (T : ℝ) : ∀ A : ClosedThree.{0},
    ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : A.carrier => TangentSpace (𝓡 3) x) →
      ℝ → Prop
  | horizon {A : ClosedThree.{0}} {a : ℝ}
      (G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : A.carrier => TangentSpace (𝓡 3) x))
      (hG : IsRicciFlowOn G (Icc a T)) : CanFlowTo T A (G a) a
  | surgery {A B : ClosedThree.{0}} {a b : ℝ}
      (G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : A.carrier => TangentSpace (𝓡 3) x))
      (gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : B.carrier => TangentSpace (𝓡 3) x))
      (hG : IsRicciFlowOn G (Icc a b)) (heff : SurgeryEffect (G b) gB)
      (next : CanFlowTo T B gB b) : CanFlowTo T A (G a) a

end Riemannian.Extinct

end
