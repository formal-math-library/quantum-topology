/-
Derivatives along a frame of functions which are constant near a point.
-/
import Canon.Manifold.FrameCalculus

/-!
# Derivatives along a frame are local

* `Manifold.frameDeriv_eq_zero_of_eqOn`: a function constant on an open set has no derivative
  there.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- A function constant on an open set has no derivative along a frame there. -/
theorem frameDeriv_eq_zero_of_eqOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set M} (hU : IsOpen U) {f : M → W} {w : W} (hf : ∀ y ∈ U, f y = w) {x : M} (hx : x ∈ U)
    (i : ι) : frameDeriv e i f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => w := Filter.mem_of_superset (hU.mem_nhds hx) hf
  rw [frameDeriv, h.mfderiv_eq, mfderiv_const]
  rfl

end Manifold
