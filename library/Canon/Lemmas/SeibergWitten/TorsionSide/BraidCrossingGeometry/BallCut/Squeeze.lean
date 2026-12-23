/-
The space squeezed onto the window of a crossing circle.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Canon.Lemmas.Manifold.RadialSqueeze
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The squeeze onto the window

`ℝ × ℂ` is carried onto the window `|u| < 2`, `‖z‖ < 5` by a product of radial squeezes, the
identity on `|u| ≤ 19 / 10`, `‖z‖ ≤ 4`, so that it keeps the two strands `z = ± 1`.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_squeeze`: the squeeze and its inverse.
-/

open Set Filter Metric Function
open scoped ContDiff Topology
open Kirby.CrossingCircle (window)

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- **The squeeze onto the window.**  It is an orientation preserving diffeomorphism, product of
radial ones, and has a smooth inverse `k'` on the window. -/
theorem exists_squeeze : ∃ k k' : ℝ × ℂ → ℝ × ℂ,
    ContDiff ℝ ∞ k ∧ Injective k ∧ range k = window ∧ (∀ p, 0 < (fderiv ℝ k p).det) ∧
      (∀ p, |p.1| ≤ 19 / 10 → ‖p.2‖ ≤ 4 → k p = p) ∧
      (∀ p, ‖p.2‖ ≤ 4 → (k p).2 = p.2) ∧
      (∀ p, ∀ s : ℂ, s = 1 ∨ s = -1 → ((k p).2 = s ↔ p.2 = s)) ∧
      (∀ p, ∃ r : ℝ, 0 < r ∧ (k p).2 = r • p.2) ∧
      ContDiffOn ℝ ∞ k' window ∧ (∀ p, k' (k p) = p) ∧ ∀ q ∈ window, k (k' q) = q := by
  obtain ⟨ν, ν', hν, hν', hνb, hνl, hνr, hνc, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℝ) (show (0 : ℝ) ≤ 19 / 10 by norm_num)
      (show (19 / 10 : ℝ) < 2 by norm_num)
  obtain ⟨ζ, ζ', hζ, hζ', hζb, hζl, hζr, hζc, hζray⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (show (0 : ℝ) ≤ 4 by norm_num)
      (show (4 : ℝ) < 5 by norm_num)
  simp only [Real.norm_eq_abs] at hνb hνr hνc
  have hk : ContDiff ℝ ∞ (Prod.map ν ζ) := hν.prodMap hζ
  have hwin : ∀ p : ℝ × ℂ, Prod.map ν ζ p ∈ window := fun p => ⟨hνb _, hζb _⟩
  have hl : ∀ p : ℝ × ℂ, Prod.map ν' ζ' (Prod.map ν ζ p) = p := fun p =>
    Prod.ext (hνl _) (hζl _)
  have hr : ∀ q ∈ window, Prod.map ν ζ (Prod.map ν' ζ' q) = q := fun q hq =>
    Prod.ext (hνr _ hq.1) (hζr _ hq.2)
  have hk' : ContDiffOn ℝ ∞ (Prod.map ν' ζ') window :=
    (hν'.prodMap hζ').mono fun q hq =>
      ⟨mem_ball_zero_iff.2 (by rw [Real.norm_eq_abs]; exact hq.1), mem_ball_zero_iff.2 hq.2⟩
  have hne : ∀ p, (fderiv ℝ (Prod.map ν ζ) p).det ≠ 0 := fun p h0 => by
    have hd := (hk'.contDiffAt (Kirby.CrossingCircle.isOpen_window.mem_nhds (hwin p))
      ).differentiableAt (by simp)
    have e := fderiv_comp p hd (hk.differentiable (by simp) p)
    rw [show Prod.map ν' ζ' ∘ Prod.map ν ζ = id from funext hl, fderiv_id] at e
    have e' := congrArg (fun A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => LinearMap.det A.toLinearMap) e
    simp only [ContinuousLinearMap.coe_id, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_id, LinearMap.det_comp] at e'
    have h0' : LinearMap.det (fderiv ℝ (Prod.map ν ζ) p).toLinearMap = 0 := h0
    simp [h0'] at e'
  refine ⟨Prod.map ν ζ, Prod.map ν' ζ', hk, Function.LeftInverse.injective hl,
    Subset.antisymm (range_subset_iff.2 hwin) fun q hq => ⟨_, hr q hq⟩, fun p => ?_,
    fun p h1 h2 => Prod.ext (hνc _ h1) (hζc _ h2), fun p => hζc _, fun p s hs => ?_,
    fun p => hζray _, hk', hl, hr⟩
  · by_contra hneg
    have h0 : (fderiv ℝ (Prod.map ν ζ) 0).det = 1 := by
      have hev : Prod.map ν ζ =ᶠ[𝓝 0] id := by
        filter_upwards [prod_mem_nhds (closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 19 / 10 by
          norm_num)) (closedBall_mem_nhds (0 : ℂ) four_pos)] with q hq
        obtain ⟨h1, h2⟩ := mem_prod.1 hq
        rw [mem_closedBall_zero_iff] at h1 h2
        exact Prod.ext (hνc _ h1) (hζc _ h2)
      rw [hev.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    have hcont : Continuous fun q => (fderiv ℝ (Prod.map ν ζ) q).det :=
      ContinuousLinearMap.continuous_det.comp (hk.continuous_fderiv (by simp))
    obtain ⟨q, hq⟩ := intermediate_value_univ p 0 hcont
      ⟨not_lt.1 hneg, by rw [h0]; exact zero_le_one⟩
    exact hne q hq
  · have hs4 : ‖s‖ ≤ 4 := by rcases hs with rfl | rfl <;> simp
    constructor
    · intro h
      have e : ζ p.2 = ζ s := h.trans (hζc _ hs4).symm
      exact (hζl _).symm.trans ((congrArg ζ' e).trans (hζl _))
    · intro h
      show ζ p.2 = s
      rw [h]
      exact hζc _ hs4

end SeibergWitten.TorsionSide.BallCut

end
