/-
Heights in the collar of one annulus changed by a preserving isotopy.
-/
import Canon.Lemmas.Port.Manifold.Surface.Twists.Displacement
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.BoundaryMotion
import Canon.Lemmas.Sutured.VerticalArcs.CollarMotion

/-!
# Squeezing the collar of an annulus

An increasing change of height that fixes `±1` and rests far out is switched on by convex
combination with the identity.  This is a strip motion, so over the collar of an annulus it is
the boundary value of an isotopy that keeps `R₊`, `R₋` and the annuli.

## Main results

* `Sutured.GoodSurface.isStripMotion_heightChange`: the strip motion.
* `Sutured.GoodSurface.exists_squeeze`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Complex

noncomputable section

namespace Sutured.GoodSurface

/-- The height `t` after the stage `s` of switching on the change of height `φ`. -/
def heightStage (φ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  t + Real.smoothTransition s * (φ t - t)

theorem heightStage_one (φ : ℝ → ℝ) (t : ℝ) : heightStage φ 1 t = φ t := by
  rw [heightStage, Real.smoothTransition.one_of_one_le le_rfl, one_mul, add_sub_cancel]

/-- Switching on an increasing change of height which fixes `±1` and rests far out, over every
angle alike, is a strip motion. -/
theorem isStripMotion_heightChange {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (h1 : φ 1 = 1) (hm1 : φ (-1) = -1) {R : ℝ} (hfar : ∀ t, R ≤ |t| → φ t = t) :
    IsStripMotion fun s z => ⟨z.re, heightStage φ s z.im⟩ := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => heightStage φ p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hφ.comp contDiff_snd).sub contDiff_snd))
  have hD : ∀ s t, HasDerivAt (heightStage φ s)
      (1 + Real.smoothTransition s * (deriv φ t - 1)) t := fun s t =>
    (hasDerivAt_id t).add (((hφ.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul _)
  have hpos : ∀ s t, 0 < 1 + Real.smoothTransition s * (deriv φ t - 1) := fun s t => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    nlinarith [hd t, mul_nonneg h0 (hd t).le]
  have hmono : ∀ s, StrictMono (heightStage φ s) := fun s =>
    strictMono_of_deriv_pos fun t => by
      rw [(hD s t).deriv]
      exact hpos s t
  have hrest : ∀ s t, R ≤ |t| → heightStage φ s t = t := fun s t ht => by
    rw [heightStage, hfar t ht, sub_self, mul_zero, add_zero]
  have hsurj : ∀ s, Surjective (heightStage φ s) := fun s => by
    have hc : Continuous (heightStage φ s) :=
      (hs.comp (contDiff_const.prodMk contDiff_id)).continuous
    refine hc.surjective (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop R] with t ht
      exact (hrest s t (ht.trans (le_abs_self t))).symm
    · filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (hrest s t (by linarith [neg_le_abs t])).symm
  obtain ⟨η, hη, hηl, hηr⟩ := Port.exists_inverse_family (φ := heightStage φ) hs
    (fun s => ⟨(hmono s).injective, hsurj s⟩) fun s t u v huv => by
      rw [(hD s t).hasFDerivAt.fderiv] at huv
      exact mul_right_cancel₀ (hpos s t).ne' huv
  have hz : ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) →
      ContDiff ℝ ∞ (uncurry fun s (z : ℂ) => (⟨z.re, g s z.im⟩ : ℂ)) := fun g hg => by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.2.re : ℂ) + (g p.1 p.2.im : ℂ) * I) :=
      (ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).add
        ((ofRealCLM.contDiff.comp (hg.comp (contDiff_fst.prodMk
          (imCLM.contDiff.comp contDiff_snd)))).mul contDiff_const)
    refine (congrArg (ContDiff ℝ ∞) (funext fun p => ?_)).mp h
    exact Complex.ext (by simp [uncurry]) (by simp [uncurry])
  refine ⟨hz _ hs, ⟨fun s z => ⟨z.re, η s z.im⟩, hz _ hη, fun s z => ⟨?_, ?_⟩⟩, fun z => ?_,
    fun s z => ?_, ⟨R, fun s z hzR => ?_⟩, fun e he s z => ?_⟩
  · exact Complex.ext rfl (hηl s z.im)
  · exact Complex.ext rfl (hηr s z.im)
  · refine Complex.ext rfl ?_
    show heightStage φ 0 z.im = z.im
    rw [heightStage, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]
  · exact Complex.ext (by simp) (by simp)
  · exact Complex.ext rfl (hrest s z.im hzR)
  · have hfix : heightStage φ s e = e := by
      rcases he with rfl | rfl <;> simp [heightStage, h1, hm1]
    show heightStage φ s z.im = e ↔ z.im = e
    conv_lhs => rw [← hfix]
    exact (hmono s).injective.eq_iff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- **Squeezing.**  An increasing change of height which fixes `±1` and rests far out is carried
out in the collar of one annulus by a preserving isotopy which fixes the rest of the boundary. -/
theorem exists_squeeze (i : Fin γ.numAnnuli) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (h1 : φ 1 = 1) (hm1 : φ (-1) = -1) {R : ℝ}
    (hfar : ∀ t, R ≤ |t| → φ t = t) :
    ∃ G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, γ.IsPreservingIsotopy G ∧
      (∀ s w t, G s (γ.collar i (w, t)) = γ.collar i (w, heightStage φ s t)) ∧
      (∀ w t, G 1 (γ.collar i (w, t)) = γ.collar i (w, φ t)) ∧
      ∀ s, ∀ x ∈ (𝓡∂ 3).boundary M, x ∉ range (γ.collar i) → G s x = x := by
  have hg := isStripMotion_heightChange hφ hd h1 hm1 hfar
  obtain ⟨G, hGs, hGi, hG0, hon, hoff⟩ := γ.exists_collarMotion i hg
  have hcol : ∀ s w t, G s (γ.collar i (w, t)) = γ.collar i (w, heightStage φ s t) :=
      fun s w t => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact hon s ⟨θ, t⟩
  refine ⟨G, γ.isPreservingIsotopy_of_boundary hGs hGi hG0 fun s x hx => ?_, hcol,
    fun w t => by rw [hcol, heightStage_one], hoff⟩
  by_cases hxi : x ∈ range (γ.collar i)
  · obtain ⟨⟨w, t⟩, rfl⟩ := hxi
    simp only [hcol, γ.mem_rPlus_iff, γ.mem_rMinus_iff, SuturedManifold.collar_mem_annuli_iff,
      mem_Icc]
    have hp := hg.le_im_iff (e := 1) (by simp) s ⟨0, t⟩
    have hm := hg.im_le_iff (e := -1) (by simp) s ⟨0, t⟩
    have hp' := hg.im_le_iff (e := 1) (by simp) s ⟨0, t⟩
    have hm' := hg.le_im_iff (e := -1) (by simp) s ⟨0, t⟩
    exact ⟨hp, hm, and_congr hm' hp'⟩
  · rw [hoff s x hx hxi]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end Sutured.GoodSurface
