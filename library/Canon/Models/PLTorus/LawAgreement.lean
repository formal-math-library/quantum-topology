import Canon.Models.PLTorus.Header
import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw


noncomputable section

namespace PLTorusModel

/-- The two classes of a cycle of paths agree. -/
theorem plKap_eq_kap {X : Type} [TopologicalSpace X] (z : FirstHomology.Zc ℝ X) :
    PLIntersection.kap ℝ X z = FirstHomology.Singular.kap ℝ X z := by
  rw [FirstHomology.Singular.kap_apply]
  rfl

theorem isPLIntersectionForm_iff {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)
    (o : P.complex.Orientation 2) (ω : LinearMap.BilinForm ℝ (realH1 X)) :
    PLIntersection.IsPLIntersectionForm P o ω ↔ IsPLIntersectionForm P o ω :=
  ⟨fun h c hc d hd => by rw [← plKap_eq_kap, ← plKap_eq_kap]; exact h c hc d hd,
    fun h c hc d hd => (congrArg₂ (fun a b => ω a b) (plKap_eq_kap ⟨_, hc⟩)
      (plKap_eq_kap ⟨_, hd⟩)).trans (h c hc d hd)⟩

end PLTorusModel
