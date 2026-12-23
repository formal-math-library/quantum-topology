/-
The zero section of an `I`-bundle has bounded height in a fibre chart over a compact set.
-/
import Canon.Lemmas.Skein.Fibred.ZeroSection

/-!
# The height of the zero section in a fibre chart

Let `p : M → F` be a smooth `I`-bundle over a surface with zero section `s`, and let `ψ` be a
fibre chart of `p` over a chart `e` of `F`.  Read in the fibre chart, the zero section over the
domain of `e` is the graph of a continuous height function, so over a compact subset of the
domain of `e` its heights are bounded.

The statements are made for a smooth map `p` with a smooth section `s`, both preserving interior
points (`Skein.Fibred.IsSectioned`): the projection and the zero section of a smooth `I`-bundle,
or the first projection of a thickened surface with its section at the height `0`.  The image of
`s` is called the zero section throughout.

## Main results

* `Skein.Fibred.IsFibreChart.exists_forall_section_ne`: over a compact subset of the domain of
  the base chart, the points of the fibre chart above some height are not in the zero section.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The zero section has bounded height over a compact set.**  In a fibre chart
`ψ` of a smooth map with a smooth section over a surface, over a compact subset `K` of the domain
of the base chart, the points of the zero section have bounded third coordinate: above some
height `Z` no point of the chart over `K` lies in the zero section. -/
theorem IsFibreChart.exists_forall_section_ne {o : Manifold.Orientation I M} {p : M → F}
    {s : F → M} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFibreChart o p e ψ)
    (hps : IsSectioned I (𝓡∂ 2) p s) {K : Set F} (hK : IsCompact K)
    (hKe : K ⊆ e.source) :
    ∃ Z : ℝ, ∀ q, p (ψ q) ∈ K → Z < q 2 → ∀ y, s y ≠ ψ q := by
  -- over the domain of the base chart the zero section lies in the image of the fibre chart
  have hr : ∀ y ∈ e.source, s y ∈ range ψ := fun y hy =>
    h.mem_range (s y) (hps.isInteriorPoint_section (h.isInteriorPoint_of_mem_source hps hy))
      (by rw [hps.proj_section]; exact hy)
  -- the height of the zero section, read in the fibre chart, is continuous on `K`
  have hcont : ContinuousOn (fun y => fibreInv ψ (s y) 2) K := by
    intro y hy
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun y => fibreInv ψ (s y)) y :=
      (h.contMDiffAt_fibreInv (hr y (hKe hy))).comp y hps.contMDiff_section.contMDiffAt
    have h2 : ContinuousAt (fun y => fibreInv ψ (s y)) y := h1.continuousAt
    exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp
      h2).continuousWithinAt
  obtain ⟨Z, hZ⟩ := hK.bddAbove_image hcont
  refine ⟨Z, fun q hq hZq y hy => ?_⟩
  -- a point of the zero section over `K` has height at most `Z`
  have hyK : y ∈ K := by
    have h1 : p (s y) = p (ψ q) := congrArg p hy
    rw [hps.proj_section] at h1
    rw [h1]
    exact hq
  have h1 : fibreInv ψ (s y) 2 = q 2 := by rw [hy, h.fibreInv_apply]
  have h2 : q 2 ≤ Z := h1 ▸ hZ (mem_image_of_mem _ hyK)
  exact absurd hZq (not_lt.2 h2)

end Skein.Fibred
