/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Skein.TangleLift

/-!
# Transverse cores cross the wall transversally

Transversality of the cores of a germ of a tangle to a wall `W` is read in the wall charts
(`Skein.KRel.IsCoreTransverse`): the first coordinate of the shadow of the core has nonzero
derivative at the wall points.  Transversality of a curve of the surface to a subset is read
with a local equation of the subset (`Skein.IsTransverseAtB`).  The first coordinate of the base
chart of a wall chart is a local equation of the wall, so the first notion gives the second.

## Main results

* `Skein.KRel.IsWallChart.contMDiffOn_chart_zero`: the first coordinate of the base chart of a
  wall chart is smooth on the domain of the chart.
* `Skein.KRel.IsCoreTransverse.isTransverseAtB`: at a wall point of a core of a germ whose cores
  are transverse to the wall, a curve of the surface which coincides near the parameter with the
  shadow of the core crosses the wall transversally.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The first coordinate of the base chart of a wall chart is smooth on the domain of the
chart. -/
theorem IsWallChart.contMDiffOn_chart_zero (hψ : IsWallChart o W e ψ) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun z => e z 0) e.source := by
  intro x hx
  have hr : ((x, (0 : ℝ)) : S × ℝ) ∈ range ψ := hψ.mem_range_iff.2 hx
  have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : S => Fibred.fibreInv ψ (z, (0 : ℝ))) x :=
    ContMDiffAt.comp (g := Fibred.fibreInv ψ) x (hψ.isFibreChart.contMDiffAt_fibreInv hr)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun z : S => Fibred.fibreInv ψ (z, (0 : ℝ)) 0) x :=
    ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.contMDiffAt).comp x h1
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact hψ.chart_fst_apply_zero (x := (z, 0)) hz

/-- **Transverse cores cross the wall transversally.**  At a wall point of a core of a germ
whose cores are transverse to the wall, a curve of the surface which coincides near the
parameter with the shadow of the core crosses the wall transversally. -/
theorem IsCoreTransverse.isTransverseAtB
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (h : IsCoreTransverse o W c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hW : (core c a k s).1 ∈ W) {γ : ℝ → S}
    (hγ : γ =ᶠ[𝓝 s] fun s' => (core c a k s').1) : IsTransverseAtB I W γ s := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW
  have h0 : e (core c a k s).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW
  have hd := h e ψ hψ k s hs hsrc h0
  have hγs : γ s = (core c a k s).1 := hγ.self_of_nhds
  refine ⟨e.source, ?_, fun z => e z 0, hψ.contMDiffOn_chart_zero, ?_, _, hd, ?_⟩
  · rw [hγs]
    exact e.open_source.mem_nhds hsrc
  · ext z
    exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
      fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩
  · refine (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hγ] with s' hs'
    simp only [Function.comp_apply, hs']

end Skein.KRel
