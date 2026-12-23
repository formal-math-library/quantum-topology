/-
Maps with a smooth left inverse keep rectangles transverse to the boundary.
-/
import Canon.Lemmas.Skein.Relative.PullBack

/-!
# Images of rectangles transverse to the boundary

Let `f` be a smooth map of manifolds with a smooth left inverse, which near the ends of some
rectangles carries the boundary of one region back into that of another.  Then the images of the
rectangles are transverse to the boundary if the rectangles are.

## Main results

* `Skein.IsTransverseToBoundary.comp_left`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']

/-- **Images of transverse rectangles are transverse.** -/
theorem IsTransverseToBoundary.comp_left {N : Set W} {N' : Set W'} {m : ℕ}
    {a : Fin m → ℝ × ℝ → W} (h : IsTransverseToBoundary I N a)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)) {f : W → W'}
    {g : W' → W} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g) (hgf : LeftInverse g f)
    (hN : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 →
      ∀ᶠ y in 𝓝 (f (a j q)), y ∈ regionBoundary I' N' → g y ∈ regionBoundary I N) :
    IsTransverseToBoundary I' N' fun j p => f (a j p) :=
  h.of_comp (fun j => hf.comp_contMDiffOn (ha j)) (contMDiffOn_univ.2 hg)
    (fun j q _ => ⟨mem_univ _, hgf (a j q)⟩)
    fun j q hq hq1 => (hN j q hq hq1).mono fun _ hy hyb => ⟨mem_univ _, hy hyb⟩

end Skein
