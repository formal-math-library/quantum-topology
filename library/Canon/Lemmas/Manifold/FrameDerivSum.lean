/-
The derivative of a finite sum of smooth functions along a vector field of a family.
-/
import Canon.Lemmas.Manifold.Divergence.Frame

/-!
# The frame derivative of a finite sum of smooth functions

* `Manifold.frameDeriv_sum`: the derivative along a vector field of a finite sum of smooth functions
  is the sum of their derivatives.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along a vector field of a finite sum of smooth functions is the sum of their
derivatives. -/
theorem frameDeriv_sum {κ : Type*} (s : Finset κ) (i : ι) {f : κ → M → V}
    (hf : ∀ k ∈ s, ContMDiff I 𝓘(ℝ, V) ∞ (f k)) (x : M) :
    frameDeriv e i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, frameDeriv e i (f k) x :=
  frameDeriv_finsetSum e i s fun k hk => (hf k hk).mdifferentiableAt (by simp)

end Manifold
