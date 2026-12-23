import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms

The exponential is a covering of the punctured plane, so functions without zeros on simply
connected spaces have continuous logarithms.
-/

namespace Port

open Complex

/-- A zero-free function on a simply connected and locally path-connected space has a continuous
logarithm. -/
theorem exists_continuous_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ θ : X → ℂ, Continuous θ ∧ ∀ x, exp (θ x) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (⟨f x, h0 x⟩ : {z : ℂ // z ≠ 0}), hf.subtype_mk _⟩ x₀ (log (f x₀))
    (Subtype.ext (exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

end Port
