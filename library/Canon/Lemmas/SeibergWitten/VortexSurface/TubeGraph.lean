/-
Surfaces and functions in the coordinates of a tube over the line.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Coordinates of a tube over the line

The product of the line with a linear tube has coordinates in the product of the line, the line and
the plane. We compute tangent vectors of surfaces in these coordinates, and extend functions that
vanish near the boundary of the tube.

## Main results

* `SeibergWitten.VortexSurface.mfderiv_tube_graph`: tangent vectors of a graph over the core.
* `SeibergWitten.VortexSurface.contMDiff_extend_tube`: the extension is smooth.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- Tangent vectors in the coordinates of a tube. -/
theorem mfderiv_tube {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius) (a b : ℝ) (c : ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × ℝ × ℂ => (q.1, T q.2)) q
        ((a, b, c) : ℝ × ℝ × ℂ) = tangentVector e (q.1, T q.2)
      ⟨a, b, (c - b * flow (T.rotation q.2.1) (T.shear q.2.1) q.2.2).re,
        (c - b * flow (T.rotation q.2.1) (T.shear q.2.1) q.2.2).im⟩ := by
  set w := flow (T.rotation q.2.1) (T.shear q.2.1) q.2.2 with hw
  set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T q.2 with hL
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℝ × ℂ => T q.2) q
      (L ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)) :=
    ((LinearTube.contMDiffAt hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      hasFDerivAt_snd.hasMFDerivAt
  have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).hasMFDerivAt.prodMk h1).mfderiv
  rw [h2]
  refine Prod.ext rfl ?_
  have h3 : L (1, w) = e 0 (T q.2) := T.mfderiv_line _ hq
  have h4 : L (0, 1) = e 1 (T q.2) := T.mfderiv_one _ hq
  have h5 : L (0, I) = e 2 (T q.2) := T.mfderiv_I _ hq
  show L (b, c) = b • e 0 (T q.2) + (c - b * w).re • e 1 (T q.2) + (c - b * w).im • e 2 (T q.2)
  rw [← h3, ← h4, ← h5]
  change _ = b • L (1, w) + (c - b * w).re • L (0, 1) + (c - b * w).im • L (0, I)
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext (by simp) ?_
  have h6 := re_add_im (c - b * w)
  simp only [Prod.snd_add, Prod.smul_mk, real_smul, mul_one]
  linear_combination -h6

/-- Tangent vectors of a graph over the core of a tube. -/
theorem mfderiv_tube_graph {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hz : ‖g z‖ < T.radius) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => (z.re, T (z.im, g z))) z a =
      tangentVector e (z.re, T (z.im, g z)) ⟨a.re, a.im,
        (fderiv ℝ g z a - a.im * flow (T.rotation z.im) (T.shear z.im) (g z)).re,
        (fderiv ℝ g z a - a.im * flow (T.rotation z.im) (T.shear z.im) (g z)).im⟩ := by
  have h1 : HasFDerivAt (fun z : ℂ => (z.re, z.im, g z))
      (reCLM.prod (imCLM.prod (fderiv ℝ g z))) z :=
    reCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.prodMk hg.hasFDerivAt)
  have h2 := (((contMDiffAt_tube T (q := (z.re, z.im, g z)) hz).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z h1.hasMFDerivAt).mfderiv
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a) h2).trans
    (mfderiv_tube T (q := (z.re, z.im, g z)) hz _ _ _)

/-- **Functions that vanish near the boundary of a tube** extend to the product. -/
theorem contMDiff_extend_tube [T2Space Y] [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → ℝ × ℂ → W}
    (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => f q.1 q.2)
    (hl : ∀ s t z, f s (t + T.period, z) = f s (t, z)) {d : ℝ} (hd : d < T.radius)
    (h0 : ∀ s (p : ℝ × ℂ), d ≤ ‖p.2‖ → f s p = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun q : ℝ × Y => T.extend (f q.1) q.2 := by
  rintro ⟨s, y⟩
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_localInverse (he := he) T hp
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
        (fun q : ℝ × Y => (q.1, Ψ q.2)) (s, T p) :=
      contMDiffAt_fst.prodMk_space (hΨ'.self_of_nhds.1.comp (s, T p) contMDiffAt_snd)
    refine (hf.contMDiff.contMDiffAt.comp (s, T p) h1).congr_of_eventuallyEq ?_
    have h2 : Tendsto Ψ (𝓝 (T p)) (𝓝 p) := by
      simpa only [ContinuousAt, hΨ] using hΨ'.self_of_nhds.1.continuousAt
    filter_upwards [continuousAt_snd.eventually hΨ',
      continuousAt_snd.eventually (h2.eventually (LinearTube.eventually_lt hp))] with q h3 h4
    have h5 := T.extend_apply (hl q.1) h4
    rw [h3.2] at h5
    exact h5
  · obtain ⟨K, h1, h2, h3⟩ := T.exists_isCompact hd
    refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      (h1.isClosed.isOpen_compl.mem_nhds fun h => hy (h2 h))] with q hq
    by_cases h5 : q.2 ∈ T.image T.radius
    · obtain ⟨p, hp, h6⟩ := h5
      rw [← h6, T.extend_apply (hl q.1) hp]
      exact h0 q.1 p (le_of_not_ge fun h => hq (h6 ▸ h3 p h))
    · exact T.extend_eq_zero h5

end SeibergWitten.VortexSurface
