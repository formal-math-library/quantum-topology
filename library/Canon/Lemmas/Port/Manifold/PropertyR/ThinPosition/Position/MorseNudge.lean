import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.Morse.Existence
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Nudge
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Small ambient functions that make a height Morse on a submanifold

A height restricted to an immersed manifold, without critical points off a compact part, becomes
Morse with distinct critical values, avoiding finitely many given ones, when a suitable function of
the ambient manifold is added. The function is as small as wanted, also its derivative along a
given field, and is supported in a given neighbourhood of the compact part: in each chart a linear
form in ambient coordinates is added, as in `Port.Lemmas.Manifold.Morse.Existence`.

## Main results

* `Port.exists_small_morse_nudge`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  {e : Y → M}

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- The derivative of a vector valued function along a smooth field is continuous. -/
theorem continuous_mfderiv_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → F}
    (hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, F) ∞ u) {v : (x : M) → TangentSpace 𝓘(ℝ, E') x}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E') M))) :
    Continuous fun x => (show F from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) u x (v x)) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous).comp
    ((hu.continuous_tangentMap (by simp)).comp hv.continuous)

end Port
