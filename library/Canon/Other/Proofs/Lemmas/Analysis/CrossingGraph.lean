import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# A curve across the axis is a graph over the height

Where a smooth plane curve crosses the horizontal axis with a velocity off it, it runs along the
graph of a smooth function of the height.

## Main results

* `Canon.exists_graph_of_transverse`
* `HasDerivAt.eventually_mul_mul_sub_pos`: next to a simple zero the sign changes.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- Next to a simple zero a function has the sign of the derivative times the offset. -/
lemma _root_.HasDerivAt.eventually_mul_mul_sub_pos {f : ℝ → ℝ} {t₀ d : ℝ} (hd : HasDerivAt f d t₀)
    (h0 : f t₀ = 0) (hne : d ≠ 0) : ∀ᶠ t in 𝓝 t₀, t ≠ t₀ → 0 < f t * d * (t - t₀) := by
  have := ((hasDerivAt_iff_tendsto_slope.1 hd).mul_const d).eventually
    (Ioi_mem_nhds (mul_self_pos.2 hne))
  filter_upwards [eventually_nhdsWithin_iff.1 this] with t ht hne'
  have h3 := ht hne'
  simp only [slope_def_field, h0, sub_zero] at h3
  calc 0 < _ := mul_pos h3 (sq_pos_of_ne_zero (sub_ne_zero.2 hne'))
    _ = f t * d * (t - t₀) := by field_simp

/-- A smooth plane curve that meets the axis at `t₀` with velocity off it is, near `t₀`, the graph
of a smooth function over the height, all small heights being taken near `t₀`. -/
theorem exists_graph_of_transverse {h : ℝ → ℝ × ℝ} (hs : ContDiff ℝ ∞ h) {t₀ : ℝ}
    (h0 : (h t₀).2 = 0) (hd : (deriv h t₀).2 ≠ 0) :
    ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g 0 = (h t₀).1 ∧ (∀ᶠ t in 𝓝 t₀, (h t).1 = g (h t).2) ∧
      ∀ U ∈ 𝓝 t₀, ∀ᶠ y in 𝓝 (0 : ℝ), ∃ t ∈ U, h t = (g y, y) := by
  set ν : ℝ → ℝ := fun t => (h t).2
  have hν : ContDiff ℝ ∞ ν := hs.snd
  have hd' : deriv ν t₀ ≠ 0 := by
    have he : deriv ν t₀ = (deriv h t₀).2 :=
      ((hs.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt.snd.hasDerivAt.deriv).trans
        (by simp)
    rwa [he]
  have hst : HasStrictDerivAt ν (deriv ν t₀) t₀ := hν.contDiffAt.hasStrictDerivAt (by simp)
  set P := (hst.hasStrictFDerivAt_equiv hd').toOpenPartialHomeomorph ν
  have hP : ∀ t, P t = ν t := fun _ => rfl
  have ht₀ : t₀ ∈ P.source :=
    (hst.hasStrictFDerivAt_equiv hd').mem_toOpenPartialHomeomorph_source
  have hν0 : ν t₀ = 0 := h0
  have h0' : (0 : ℝ) ∈ P.target := hν0 ▸ P.map_source ht₀
  set W := P.target ∩ P.symm ⁻¹' {t | deriv ν t ≠ 0}
  have hW : IsOpen W := P.symm.isOpen_inter_preimage
    (isOpen_ne_fun (hν.continuous_deriv (by simp)) continuous_const)
  have hsym : P.symm 0 = t₀ := by rw [← hν0]; exact P.left_inv ht₀
  refine ⟨fun y => (h (P.symm y)).1, W, hW, ⟨h0', by simpa [hsym] using hd'⟩, fun y hy => ?_,
    by simp [hsym], ?_, fun U hU => ?_⟩
  · obtain ⟨hyt, hyd⟩ := hy
    have hyd' : deriv ν (P.symm y) ≠ 0 := hyd
    refine (hs.fst.contDiffAt.comp y ?_).contDiffWithinAt
    exact P.contDiffAt_symm_deriv hyd' hyt (hν.differentiable (by simp) _).hasDerivAt hν.contDiffAt
  · filter_upwards [P.open_source.mem_nhds ht₀] with t ht
    rw [show P.symm (h t).2 = t from P.left_inv ht]
  · filter_upwards [P.open_target.mem_nhds h0',
      (P.continuousAt_symm h0').preimage_mem_nhds (hsym.symm ▸ hU)] with y hy hyU
    exact ⟨P.symm y, hyU, Prod.ext rfl (P.right_inv hy)⟩

end Canon

end
