import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Smooth compressions of the line

For every `a > 0` a smooth increasing map of the line fixes the points below some positive height,
moves no point up, and sends the unit interval below `a`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- A smooth strictly increasing map of the line that fixes a neighbourhood of `(-∞, 0]`, moves no
point up and sends `(-∞, 1]` below `a`. -/
theorem exists_compression {a : ℝ} (ha : 0 < a) :
    ∃ (φ : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ φ ∧ 0 < δ ∧ (∀ t ≤ δ, φ t = t) ∧ (∀ t, φ t ≤ t) ∧
      (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ 1 → φ t < a) ∧ ∀ t, 0 < t → 0 < φ t := by
  set e : ℝ → ℝ := fun y => expNegInvGlue (y - a / 3) with he
  have hec : ContDiff ℝ ∞ e := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hem : Monotone e := fun x y h => expNegInvGlue.monotone (by simpa using h)
  set M : ℝ := (e (2 * a / 3))⁻¹ with hM
  have hpos : 0 < e (2 * a / 3) := expNegInvGlue.pos_of_pos (by linarith)
  have hMpos : 0 < M := inv_pos.2 hpos
  let g : ℝ → ℝ := fun y => y + M * e y
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul hec)
  have hd : ∀ y, HasDerivAt g (1 + M * deriv e y) y := fun y =>
    (hasDerivAt_id y).add ((hec.differentiable (by simp) y).hasDerivAt.const_mul M)
  have hd1 : ∀ y, 1 ≤ 1 + M * deriv e y := fun y => by
    have := mul_nonneg hMpos.le (hem.deriv_nonneg (x := y))
    linarith
  have hge : ∀ y, y ≤ g y := fun y => by
    have := mul_nonneg hMpos.le (expNegInvGlue.nonneg (y - a / 3))
    simp only [g, he]; linarith
  have hid : ∀ y ≤ a / 3, g y = y := fun y hy => by
    simp [g, he, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hy)]
  have hmono : StrictMono g := strictMono_of_hasDerivAt_pos hd fun y => by linarith [hd1 y]
  have hsurj : Function.Surjective g := by
    refine hg.continuous.surjective ?_ ?_
    · exact Filter.tendsto_atTop_mono hge Filter.tendsto_id
    · refine Filter.Tendsto.congr' ?_ Filter.tendsto_id
      filter_upwards [Filter.eventually_le_atBot (a / 3)] with y hy using (hid y hy).symm
  let f : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective g hmono hsurj).toHomeomorph
  have hfg : ∀ y, f y = g y := fun _ => rfl
  have hgf : ∀ t, g (f.symm t) = t := f.apply_symm_apply
  have hs : ContDiff ℝ ∞ f.symm :=
    f.contDiff_symm_deriv (fun y => by linarith [hd1 y] : ∀ y, 1 + M * deriv e y ≠ 0) hd hg
  refine ⟨f.symm, a / 3, hs, by linarith, fun t ht => ?_, fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact f.injective (by rw [f.apply_symm_apply, hfg, hid t ht])
  · exact (hge _).trans (hgf t).le
  · have h := (hd (f.symm t)).comp t (hs.differentiable (by simp) t).hasDerivAt
    rw [show g ∘ f.symm = id from funext hgf] at h
    have := h.unique (hasDerivAt_id t)
    by_contra hn
    nlinarith [hd1 (f.symm t), not_lt.1 hn]
  · by_contra hn
    have h2 : g (2 * a / 3) < g (f.symm t) := hmono (by linarith [not_lt.1 hn])
    have h1 : g (2 * a / 3) = 2 * a / 3 + 1 := by
      simp only [g, hM]; rw [inv_mul_cancel₀ hpos.ne']
    rw [hgf] at h2
    linarith
  · by_contra hn
    have := hmono.monotone (not_lt.1 hn)
    rw [hgf, hid 0 (by linarith)] at this
    linarith

end Canon
