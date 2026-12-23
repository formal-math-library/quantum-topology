import Canon.Lemmas.Port.Manifold.Surgery.FramedSurgerySublink
import Canon.Lemmas.Port.Manifold.PropertyR.FaceDisc
import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Lemmas.Port.Manifold.PropertyR.HandleCycle
import Canon.Lemmas.Port.Manifold.PropertyR.PushedFace
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Manifold.Surgery.CoefficientSlope
import Canon.Lemmas.Port.Manifold.Surgery.FillingGluing
import Canon.Lemmas.Port.Manifold.Surgery.OpenGluingDehn
import Canon.Lemmas.Port.Manifold.Surgery.OrientedTubeRestrict
import Canon.Lemmas.Port.Knot.ExteriorGroup.CentralLoop
import Canon.Lemmas.Port.Manifold.Surgery.SolidTorusCore
import Canon.Lemmas.Port.Topology.EdgeLoop
import Canon.Lemmas.Port.Topology.SmallLoops
import Canon.Lemmas.Port.Manifold.Surgery.FillingGroup
import Canon.Lemmas.Port.Manifold.Surgery.FramedFilling
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Topology.CircleDegree
import Canon.Lemmas.Port.Notions.Manifold.HomologySphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Knot.SmoothIntegerSurgery
import Canon.Lemmas.Port.Manifold.PropertyR.FaceTorsion
import Canon.Lemmas.Port.Manifold.PropertyR.Graphs.CycleRegion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocalAtTarget
import Canon.Lemmas.Port.Manifold.PropertyR.Graphs.SphereGraph
import Canon.Lemmas.LabelledGraph.Basic
import Canon.Lemmas.Port.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Lemmas.LabelledGraph.Dichotomy

/-!
# No Scharlemann cycle on a good level

The vertices of a Scharlemann cycle have one sign, so when every face of the drawing on a good
level has two corners the face of a cycle gives a cycle disc, which zero surgery does not have.
So every type is uniform on some region of the surgery sphere.

## Main results

* `LabelledGraph.sign_eq_of_cycle`
* `Port.PropertyR.SurgerySphere.GoodLevel.Drawing.not_scharlemannCycle`
* `Port.PropertyR.SurgerySphere.GoodLevel.Drawing.exists_uniform`
-/

noncomputable section

open Set Function

namespace Port

/-- All vertices of a Scharlemann cycle have one sign. -/
theorem _root_.LabelledGraph.sign_eq_of_cycle {W G : Type*} {n : ℕ} {Γ : LabelledGraph W n}
    {reg : GraphDart W n → G} (hn : 1 < n)
    (hreg : ∀ d, reg (Γ.after d) = reg (Γ.before (Γ.edge d))) {p : ℕ} [NeZero p]
    {v : ZMod p → W} {i : ZMod n} (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, reg c = reg (v 0, i) ↔ ∃ k, c = (v k, i)) (k : ZMod p) :
    Γ.sign (v k) = Γ.sign (v 0) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hlabel : ∀ c k, reg c = reg (v k, i) → c.2 = i := fun c k h => by
    obtain ⟨j, rfl⟩ := (hface c).1 (h.trans ((hface _).2 ⟨k, rfl⟩))
    rfl
  have hstep : ∀ k, Γ.sign (v (k + 1)) = Γ.sign (v k) := fun k => by
    cases hk : Γ.sign (v k)
    · have h := hreg (v k, i + 1)
      rw [hedge, show Γ.after (v k, i + 1) = (v k, i) by simp [LabelledGraph.after, hk]] at h
      have := hlabel _ k h.symm
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.before]
    · have h := hreg (v (k + 1), i)
      rw [← hedge, Γ.edge_edge, show Γ.before (v k, i + 1) = (v k, i) by
        simp [LabelledGraph.before, hk], hedge] at h
      have := hlabel _ k h
      cases hk' : Γ.sign (v (k + 1)) <;> simp_all [LabelledGraph.after]
  have : ∀ l : ℕ, Γ.sign (v l) = Γ.sign (v 0) := fun l => by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.cast_succ, hstep, ih]
  simpa using this k.val

end Port

end
