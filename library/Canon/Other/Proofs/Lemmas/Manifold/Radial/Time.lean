import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar

/-!
# The height of a radial motion in a radial collar

A motion along a radius that starts on the sphere of a radial collar and moves into the collar has
near its start a height in the collar, smooth and growing.

## Main results

* `Canon.Manifold.RadialCollar.exists_contDiff_radius_eq`
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Manifold.RadialCollar

/-- A radial motion into the collar is the radius at a smooth growing height. -/
theorem exists_contDiff_radius_eq {σ a : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : f 0 = a) (hd : 0 < σ * deriv f 0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧
      ∀ᶠ u in 𝓝 0, radius σ a (h u) = f u := by
  set g : ℝ → ℝ := fun u ↦ 4 / σ * Real.log (f u / a) with hg
  have hg0 : g 0 = 0 := by simp [hg, h0, ha.ne']
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < f u ∧ g u < 1 / 16 := by
    have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < f u :=
      hf.continuous.continuousAt.eventually (eventually_gt_nhds (by rw [h0]; exact ha))
    refine hpos.and ?_
    have hc : ContinuousAt g 0 :=
      continuousAt_const.mul ((hf.continuous.continuousAt.div_const a).log (by simp [h0, ha.ne']))
    exact hc.eventually (eventually_lt_nhds (by rw [hg0]; norm_num))
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hI : Icc (l / 2) (u / 2) ⊆ Ioo l u := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨h, hh, heq⟩ := exists_contDiff_eqOn_Icc (show l / 2 < u / 2 by linarith)
    (u := g) (contDiffOn_const.mul ((hf.contDiffOn.div_const a).log fun x hx ↦
      (div_pos (hlu (hI hx)).1 ha).ne'))
  have hn : Icc (l / 2) (u / 2) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have heq' : h =ᶠ[𝓝 0] g := eventually_of_mem hn heq
  refine ⟨h, hh, heq'.self_of_nhds.trans hg0, ?_, ?_⟩
  · have hd' : HasDerivAt g (4 / σ * (deriv f 0 / a / (f 0 / a))) 0 :=
      (((hf.differentiable (by simp) 0).hasDerivAt.div_const a).log
        (by simp [h0, ha.ne'])).const_mul _
    rw [heq'.deriv_eq, hd'.deriv, h0, div_self ha.ne', div_one]
    have e : 4 / σ * (deriv f 0 / a) = 4 / a * (σ * deriv f 0) / (σ * σ) := by field_simp
    rw [e]
    exact div_pos (mul_pos (by positivity) hd) (mul_self_pos.2 hσ)
  · filter_upwards [heq', hev] with x hx hx'
    rw [hx, radius, collarProfile_of_le hx'.2.le,
      show σ * g x / 4 = Real.log (f x / a) by simp only [hg]; field_simp,
      Real.exp_log (div_pos hx'.1 ha), mul_div_cancel₀ _ ha.ne']

end Canon.Manifold.RadialCollar

end
