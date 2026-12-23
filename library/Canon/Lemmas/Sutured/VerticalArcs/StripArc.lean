/-
Arcs across a strip and their ends.
-/
import Canon.Lemmas.Port.Manifold.PlaneCurves.GermStraightening
import Canon.Lemmas.Sutured.VerticalArcs.GraphShift

/-!
# Arcs across a strip

An arc across the strip between the heights `-1` and `1` is smooth, embedded modulo turns, and
leaves both edges transversally.  Strip motions carry arcs to arcs, and one of them makes an arc
vertical near one of its ends.

## Main definitions

* `Sutured.IsStripArc u`, `Sutured.IsStraightArc u`

## Main results

* `Sutured.IsStripArc.map`
* `Sutured.IsStripArc.exists_motion_end`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

/-- A smooth arc, parametrised by the unit interval, from the bottom edge of the strip to the top
edge through the open strip, transversal to both, which meets none of its translates by turns. -/
structure IsStripArc (u : ℝ → ℂ) : Prop where
  smooth : ∃ U, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ u U
  deriv_ne : ∀ s ∈ Icc (0 : ℝ) 1, deriv u s ≠ 0
  inj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
    u s = u t + k * (2 * π : ℝ) → s = t ∧ k = 0
  abs_im_lt : ∀ s ∈ Ioo (0 : ℝ) 1, |(u s).im| < 1
  im_zero : (u 0).im = -1
  im_one : (u 1).im = 1
  transverse_zero : (deriv u 0).im ≠ 0
  transverse_one : (deriv u 1).im ≠ 0

/-- The arc is a vertical segment. -/
def IsStraightArc (u : ℝ → ℂ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, (u s).re = (u 0).re

namespace IsStripArc

variable {u : ℝ → ℂ}

/-- An arc is smooth at its parameters. -/
theorem contDiffAt (h : IsStripArc u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ u s := by
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  exact hu.contDiffAt (hU.mem_nhds (hsub hs))

/-- An arc has its velocity as derivative. -/
theorem hasDerivAt (h : IsStripArc u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt u (deriv u s) s :=
  ((h.contDiffAt hs).differentiableAt (by simp)).hasDerivAt

/-- An arc is continuous. -/
theorem continuousOn (h : IsStripArc u) : ContinuousOn u (Icc 0 1) :=
  fun _ hs => (h.contDiffAt hs).continuousAt.continuousWithinAt

/-- An arc is in the closed strip. -/
theorem abs_im_le (h : IsStripArc u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |(u s).im| ≤ 1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simp [h.im_zero]
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · simp [h.im_one]
  exact (h.abs_im_lt s ⟨h0, h1⟩).le

/-- A straight arc fills its vertical segment. -/
theorem image_eq (h : IsStripArc u) (hs : IsStraightArc u) :
    u '' Icc 0 1 = {z | z.re = (u 0).re ∧ |z.im| ≤ 1} := by
  refine Subset.antisymm (image_subset_iff.2 fun s hm => ⟨hs s hm, h.abs_im_le hm⟩) fun z hz => ?_
  obtain ⟨s, hm, hsz⟩ := intermediate_value_Icc zero_le_one
    (continuous_im.comp_continuousOn h.continuousOn)
    (show z.im ∈ Icc (u 0).im (u 1).im by rw [h.im_zero, h.im_one]; exact abs_le.1 hz.2)
  exact ⟨s, hm, Complex.ext ((hs s hm).trans hz.1.symm) hsz⟩

/-- A strip motion carries arcs to arcs. -/
theorem map (h : IsStripArc u) {G : ℝ → ℂ → ℂ} (hG : IsStripMotion G) (τ : ℝ) :
    IsStripArc (G τ ∘ u) := by
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, deriv (G τ ∘ u) s = fderiv ℝ (G τ) (u s) (deriv u s) :=
    fun s hs =>
      (((hG.contDiff_stage τ).differentiable (by simp) (u s)).hasFDerivAt.comp_hasDerivAt s
      (h.hasDerivAt hs)).deriv
  -- vectors that are not horizontal stay so on the edges
  have hkeep : ∀ e ∈ ({-1, 1} : Set ℝ), ∀ z : ℂ, z.im = e → ∀ v : ℂ, v.im ≠ 0 →
      (fderiv ℝ (G τ) z v).im ≠ 0 := fun e he z hz v hv hv0 => by
    set A := fderiv ℝ (G τ) z with hA
    have hAd : HasFDerivAt (G τ) A z :=
      ((hG.contDiff_stage τ).differentiable (by simp) z).hasFDerivAt
    have h1 : HasDerivAt (fun x : ℝ => (G τ (z + x)).im) (A 1).im 0 := by
      have hc : HasDerivAt (fun x : ℝ => z + (x : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z)
      have := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((show HasFDerivAt (G τ) A (z + ((0 : ℝ) : ℂ)) by simpa using hAd).comp_hasDerivAt
          (0 : ℝ) hc)
      simpa [comp_def] using this
    have hA1 : (A 1).im = 0 := h1.unique (by
      simp only [(hG.edge e he τ (z + (_ : ℝ))).2 (by simpa using hz)]
      exact hasDerivAt_const _ _)
    obtain ⟨w, hw⟩ := (hG.bijective_fderiv τ z).2 I
    have hlin : ∀ v : ℂ, (A v).im = v.im * (A I).im := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp, map_add, map_smul, map_smul]
      simp [hA1]
    have hI : (A I).im ≠ 0 := fun hI => by
      have := hlin w
      rw [hw, hI, mul_zero, I_im] at this
      exact one_ne_zero this
    rw [hlin] at hv0
    exact (mul_ne_zero hv hI) hv0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨⟨U, hU, hsub, (hG.contDiff_stage τ).comp_contDiffOn hu⟩, fun s hs => ?_,
    fun s hs t ht k hk => ?_, fun s hs => ?_, (hG.edge _ (by simp) τ _).2 h.im_zero,
    (hG.edge _ (by simp) τ _).2 h.im_one, ?_, ?_⟩
  · rw [hd s hs]
    exact fun h0 => h.deriv_ne s hs ((hG.bijective_fderiv τ _).1 (h0.trans (map_zero _).symm))
  · rw [comp_apply, comp_apply, ← hG.periodic_int] at hk
    exact h.inj s hs t ht k ((hG.bijective τ).1 hk)
  · have hlt := abs_lt.1 (h.abs_im_lt s hs)
    refine abs_lt.2 ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
    · exact not_le.2 hlt.1 ((hG.im_le_iff (e := -1) (by simp) τ _).1 hle)
    · exact not_le.2 hlt.2 ((hG.le_im_iff (e := 1) (by simp) τ _).1 hle)
  · rw [hd 0 h0]
    exact hkeep _ (by simp) _ h.im_zero _ h.transverse_zero
  · rw [hd 1 h1]
    exact hkeep _ (by simp) _ h.im_one _ h.transverse_one

/-- An arc is made vertical near one of its ends by a motion that keeps the heights and rests
outside the turns of a window about this end. -/
theorem exists_motion_end (h : IsStripArc u) {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = 1) {a b : ℝ}
    (hb : b ≤ a + 2 * π) (hx : (u s₀).re ∈ Ioo a b) :
    ∃ G, IsStripMotion G ∧ (∀ τ z, (G τ z).im = z.im) ∧
      (∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo a b) → G τ z = z) ∧
      (∀ τ z, 1 ≤ |z.im - (u s₀).im| → G τ z = z) ∧
      ∀ᶠ s in 𝓝 s₀, (G 1 (u s)).re = (u s₀).re := by
  have hmem : s₀ ∈ Icc (0 : ℝ) 1 := by rcases hs₀ with rfl | rfl <;> simp
  have htr : (deriv u s₀).im ≠ 0 := by
    rcases hs₀ with rfl | rfl
    exacts [h.transverse_zero, h.transverse_one]
  obtain ⟨U, hU, hsub, hu⟩ := h.smooth
  set e := (u s₀).im with he
  obtain ⟨g, W, hW, hW0, hg, hg0, hev⟩ := Port.PlaneCurves.exists_graph_of_transverse
    (u := fun t => u t - e * I) hU (hsub hmem) (hu.sub contDiffOn_const) (by simp [he]) (by
      rw [deriv_sub_const]
      exact htr)
  simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self,
    sub_zero] at hg0
  have hgc : ContinuousAt (fun y => g (y - e)) e := by
    have hc : ContinuousAt g (e - e) := by
      rw [sub_self]
      exact hg.continuousOn.continuousAt (hW.mem_nhds hW0)
    exact hc.comp (f := fun y => y - e) (continuousAt_id.sub continuousAt_const)
  obtain ⟨δ, hδ, hδW, hδg⟩ : ∃ δ > 0, (∀ y ∈ Icc (e - δ) (e + δ), y - e ∈ W ∩ Ioo (-1) 1) ∧
      ∀ y ∈ Icc (e - δ) (e + δ), g (y - e) ∈ Ioo a b := by
    have h1 : ∀ᶠ y in 𝓝 e, y - e ∈ W ∩ Ioo (-1) 1 ∧ g (y - e) ∈ Ioo a b :=
      ((continuousAt_id.sub continuousAt_const).eventually_mem
        ((hW.inter isOpen_Ioo).mem_nhds (by simp [he, hW0]))).and
        (hgc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [sub_self, hg0]; exact hx)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ / 2, half_pos hδ, fun y hy => (hball ?_).1, fun y hy => (hball ?_).2⟩ <;>
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  obtain ⟨G, hG, him, hfix, hfixW, hgraph⟩ := exists_stripMotion_graph (g := fun y => g (y - e))
    (W := (fun y => y - e) ⁻¹' (W ∩ Ioo (-1) 1)) (K := Icc (e - δ) (e + δ))
    ((hW.inter isOpen_Ioo).preimage (by fun_prop)) isCompact_Icc hδW
    (hg.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy => hy.1) hb hx hδg
  refine ⟨G, hG, him, hfix, fun τ z hz => hfixW τ z fun hm => ?_, ?_⟩
  · exact not_lt.2 hz (abs_lt.2 ⟨hm.2.1, hm.2.2⟩)
  have hnear : ∀ᶠ s in 𝓝 s₀, (u s).im ∈ Icc (e - δ) (e + δ) :=
    (continuous_im.continuousAt.comp (h.contDiffAt hmem).continuousAt).eventually_mem
      (Icc_mem_nhds (by simp [he, hδ]) (by simp [he, hδ]))
  filter_upwards [hev, hnear] with s hs hsm
  have hus : u s = g ((u s).im - e) + (u s).im * I := by
    refine Complex.ext ?_ ?_
    · have := congrArg Complex.re hs
      simpa using this
    · simp
  rw [hus, hgraph _ hsm]
  simp

end IsStripArc

end Sutured
