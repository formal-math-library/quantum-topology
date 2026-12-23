/-
A direction map vanishes near the diagonal only there.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionMap

/-!
# Direction maps near the diagonal

A map of pairs which is zero on the diagonal and whose differential there inverts a framing has
no other zero near it.

## Main results

* `Manifold.eventually_ne_zero_of_mfderiv`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {G : M × M → E₃}

/-- A map of pairs with the inverse of a framing as differential on the diagonal vanishes near a
point of it only there. -/
theorem eventually_ne_zero_of_mfderiv {x : M}
    (hG : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G (x, x))
    (h0 : ∀ᶠ y in 𝓝 x, G (y, y) = 0)
    (hd : ∀ v : E₃, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v) :
    ∀ᶠ p in 𝓝 (x, x), p.1 ≠ p.2 → G p ≠ 0 := by
  set φ := extChartAt (𝓡 3) x with hφ
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hψ : ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hxs))
  have hψx : φ.symm (φ x) = x := φ.left_inv hxs
  have hg : ContDiffAt ℝ ∞ (fun q : E₃ × E₃ => G (φ.symm q.1, φ.symm q.2)) (φ x, φ x) := by
    have hgp : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G (φ.symm (φ x), φ.symm (φ x)) := by
      rw [hψx]
      exact hG
    have hf : ContMDiffAt 𝓘(ℝ, E₃ × E₃) ((𝓡 3).prod (𝓡 3)) ∞
        (fun q : E₃ × E₃ => (φ.symm q.1, φ.symm q.2)) (φ x, φ x) :=
      (hψ.comp (φ x, φ x) contDiffAt_fst.contMDiffAt).prodMk
        (hψ.comp (φ x, φ x) contDiffAt_snd.contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := G) (f := fun q : E₃ × E₃ => (φ.symm q.1, φ.symm q.2))
        (φ x, φ x) hgp hf)
  have hinj := eventually_eq_of_eq_zero_of_fderiv_injective hg
    ((hψ.continuousAt.tendsto.eventually (hψx.symm ▸ h0))) fun u hu => by
      have hd' := fderiv_comp_eq_symm_mfderiv (τ := τ) (G := G) (ψ := φ.symm) (z := φ x)
        (by rw [hψx]; exact hG) (fun v => by rw [hψx]; exact hd v) hψ u
      rw [hu, eq_comm, LinearEquiv.map_eq_zero_iff] at hd'
      have hk := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
        (x₀ := x) (x := x) (by simp)
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, ← hφ] at hk
      rw [hk] at hd'
      exact (tangentCoordChange_self hxs).symm.trans hd'
  have hc : Tendsto (fun p : M × M => (φ p.1, φ p.2)) (𝓝 (x, x)) (𝓝 (φ x, φ x)) :=
    (ContinuousAt.comp (g := φ) (f := Prod.fst) (x := ((x, x) : M × M))
      (continuousAt_extChartAt x) continuousAt_fst).prodMk_nhds
      (ContinuousAt.comp (g := φ) (f := Prod.snd) (x := ((x, x) : M × M))
        (continuousAt_extChartAt x) continuousAt_snd)
  filter_upwards [hc.eventually hinj,
    ((isOpen_extChartAt_source x).prod (isOpen_extChartAt_source x)).mem_nhds
      (show ((x, x) : M × M) ∈ φ.source ×ˢ φ.source from ⟨hxs, hxs⟩)] with p hp hps hne h
  refine hne (φ.injOn hps.1 hps.2 (hp ?_))
  simpa [φ.left_inv hps.1, φ.left_inv hps.2] using h

end Manifold

end
