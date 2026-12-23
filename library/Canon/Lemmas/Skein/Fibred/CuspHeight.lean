/-
The height of a core where the velocity of its shadow vanishes.
-/
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.Skein.Fibred.HalfTwist
import Canon.Lemmas.Reidemeister.Smooth.CuspFinger

/-!
# The height at a cusp of the shadow

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  Where the shadow of
an immersed curve of `M` has vanishing velocity the curve is tangent to the fibre, so that its
height in a fibre chart has nonzero derivative there.

## Main results

* `Skein.Fibred.IsFibreChart.deriv_chartHeight_ne_zero`: the height has nonzero derivative where
  the velocity of the shadow of an immersed curve vanishes.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- Where the velocity of the shadow of an immersed curve vanishes, the height of the curve in a
fibre chart has nonzero derivative: the curve is tangent to the fibre there. -/
theorem IsFibreChart.deriv_chartHeight_ne_zero (h : IsFibreChart o p e ψ) {σ : ℝ → M} {s : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ s) (hs : σ s ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ) I σ s))
    (h0 : deriv (fun t => e (p (σ t))) s = 0) :
    deriv (fun t => chartHeight ψ (σ t)) s ≠ 0 := by
  obtain ⟨hΓ, hd⟩ := h.deriv_chart_shadow hσ hs
  set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => fibreInv ψ (σ t) with hΓdef
  have hev : ∀ᶠ t in 𝓝 s, σ t ∈ range ψ :=
    hσ.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hΓd : DifferentiableAt ℝ Γ s := hΓ.differentiableAt (by simp)
  have h1 : σ =ᶠ[𝓝 s] fun t => ψ (Γ t) := by
    filter_upwards [hev] with t ht
    exact (h.apply_fibreInv ht).symm
  have h2 : deriv Γ s ≠ 0 := by
    rw [← h.injective_mfderiv_comp_iff hΓd, ← h1.mfderiv_eq]
    exact hinj
  have h3 : (fun t => chartHeight ψ (σ t)) =ᶠ[𝓝 s] ⇑heightL ∘ Γ := by
    filter_upwards [hev] with t ht
    simp only [Function.comp_apply, heightL_apply]
    exact h.chartHeight_eq ht
  rw [h3.deriv_eq, (heightL.hasFDerivAt.comp_hasDerivAt s hΓd.hasDerivAt).deriv]
  intro h4
  apply h2
  refine eq_of_shadowL_eq_of_heightL_eq ?_ ?_
  · rw [map_zero, ← hd, h0]
  · rw [map_zero, h4]

end Skein.Fibred
