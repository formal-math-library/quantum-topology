/-
`I`-bundles over a surface are smoothly fibred.
-/
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# `I`-bundles over a surface are smoothly fibred

An oriented three-manifold which is a smooth `I`-bundle over a surface is fibred over the
surface by the bundle projection, and the base chart of every fibre chart is a system of smooth
local coordinates of the surface: it is the vertical projection of the fibre chart read along
the zero section.  The second statement holds for every fibred smooth map with a smooth section
(`Skein.Fibred.isSmoothlyFibred_of_isSectioned`).
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : M → F} {s : F → M}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A fibred smooth map with a smooth section is smoothly fibred.**  Let `p : M → F` be a
fibred map from the oriented three-manifold `M` to the surface `F` which is smooth and has a
smooth section `s`, both preserving interior points.  Then the base chart of every fibre chart
of `p` is a system of smooth local coordinates of `F`: it is the vertical projection of the
fibre chart read along the section. -/
theorem isSmoothlyFibred_of_isSectioned {o : Manifold.Orientation I M} (hfib : IsFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) : IsSmoothlyFibred o p := by
  refine ⟨hfib, fun e ψ h => ⟨?_, ?_⟩⟩
  · have hr : ∀ y ∈ e.source, s y ∈ range ψ := fun y hy =>
      h.mem_range (s y) (hps.isInteriorPoint_section (h.isInteriorPoint_of_mem_source hps hy))
        (by rw [hps.proj_section]; exact hy)
    have h1 : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞
        (fun y => Reidemeister.shadowL (fibreInv ψ (s y))) e.source := by
      intro y hy
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y => fibreInv ψ (s y)) y :=
        (h.contMDiffAt_fibreInv (hr y hy)).comp y hps.contMDiff_section.contMDiffAt
      exact (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y h2).contMDiffWithinAt
    refine h1.congr fun y hy => ?_
    rw [← h.chart_proj_fibreInv (hr y hy), hps.proj_section]
  · exact (h.contMDiff_symm hps.contMDiff_proj).contMDiffOn

/-- **`I`-bundles over a surface are smoothly fibred.**  Let the oriented three-manifold `M` be
a smooth `I`-bundle over the surface `F` with projection `p` and zero section `s`.  Then `p` is
fibred, and the base chart of every fibre chart of `p` is a system of smooth local coordinates
of `F`. -/
theorem isSmoothlyFibred_of_isIBundleWithZeroSection (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (o : Manifold.Orientation I M) :
    IsSmoothlyFibred o p :=
  isSmoothlyFibred_of_isSectioned (isFibred_of_isIBundleWithZeroSection hE (by simp) hps o)
    hps.isSectioned

end Skein.Fibred
