/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Splice
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Tubes

/-!
# Functions of knots invariant under isotopy off cores and turns

A function of knots in a normed space that is invariant under isotopy in the complement of the
cores of open tubes and under turns takes the same value on two graphs in a box that are joined
by a family of graphs off the cores; in particular in a box which meets no core.

## Main results

* `SkeinStructure.NullType.IsTurnInvariant`: the invariance.
* `SkeinStructure.NullType.IsTurnInvariant.eq_of_forall_box_notMem`: boxes without cores.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

variable {ι E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `F` of knots is invariant under isotopy off the cores and under turns. -/
structure IsTurnInvariant (μ : ι → ℝ × ℂ → E) (F : Knot.Link 𝓘(ℝ, E) E 1 → α) : Prop where
  /-- It is constant along smooth families of knots off the cores. -/
  isotopy : ∀ G : ℝ → Knot.Link 𝓘(ℝ, E) E 1, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 0 p.2) →
    (∀ u t, G u 0 t ∉ Clasper.GraphClasper.tubeCores μ) → F (G 0) = F (G 1)
  /-- It is unchanged by turns. -/
  turn : ∀ K K', (∀ t, K 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
    (∀ t, K' 0 t ∉ Clasper.GraphClasper.tubeCores μ) → IsTurn μ (K 0) (K' 0) → F K = F K'

/-- A property of the points of one period of a knot holds for all its points. -/
theorem forall_apply_of_forall_Ico {K : Knot.Link 𝓘(ℝ, E) E 1} {a : ℝ} {P : E → Prop}
    (h : ∀ t ∈ Ico a (a + 2 * π), P (K 0 t)) (t : ℝ) : P (K 0 t) := by
  have h1 := h _ (toIcoMod_mem_Ico Real.two_pi_pos a t)
  rwa [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, (K.periodic 0).sub_int_mul_eq] at h1

variable {q : ℝ × ℂ → E} {lo hi R a b : ℝ} {X X' : ℝ → ℝ} {V V' : ℝ → ℂ}
  {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α}

/-- A family of graphs off the cores between two knots that agree outside the window. -/
theorem IsTurnInvariant.eq_of_family (hF : IsTurnInvariant μ F) {K K' : Knot.Link 𝓘(ℝ, E) E 1}
    (hK : IsGraph q lo hi R a b X V (K 0)) (hK' : IsGraph q lo hi R a b X' V' (K' 0))
    (hq : IsChartBox q lo hi R) (hab : a < b) (hb : b < a + 2 * π) {δ : ℝ} (hδ : 0 < δ)
    {U : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℂ} (hU : ContDiff ℝ ∞ fun p : ℝ × ℝ => U p.1 p.2)
    (hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W p.1 p.2)
    (hends : ∀ u, ∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → U u t = X t ∧ W u t = V t)
    (hpos : ∀ u, ∀ t ∈ Icc a b, 0 < deriv (U u) t)
    (hnorm : ∀ u, ∀ t ∈ Icc a b, ‖W u t‖ < R)
    (hoff : ∀ u, ∀ t ∈ Icc a b, q (U u t, W u t) ∉ Clasper.GraphClasper.tubeCores μ)
    (h0 : ∀ t ∈ Icc a b, U 0 t = X t ∧ W 0 t = V t)
    (h1 : ∀ t ∈ Icc a b, U 1 t = X' t ∧ W 1 t = V' t)
    (hout : ∀ t ∈ Ioo b (a + 2 * π), K' 0 t = K 0 t ∧
      K 0 t ∉ Clasper.GraphClasper.tubeCores μ) :
    F K = F K' := by
  obtain ⟨G, hG, hGu⟩ := hK.exists_family hq hab hb hδ hU hW hends hpos hnorm
  have hsplit : ∀ t ∈ Ico a (a + 2 * π), t ∈ Icc a b ∨ t ∈ Ioo b (a + 2 * π) := fun t ht =>
    (le_or_gt t b).imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩
  have hG0 : G 0 = K := eq_of_eqOn_Ico fun t ht => (hsplit t ht).elim
    (fun h => by rw [(hGu 0).1.eq t h, hK.eq t h, (h0 t h).1, (h0 t h).2])
    fun h => (hGu 0).2 t h
  have hG1 : G 1 = K' := eq_of_eqOn_Ico fun t ht => (hsplit t ht).elim
    (fun h => by rw [(hGu 1).1.eq t h, hK'.eq t h, (h1 t h).1, (h1 t h).2])
    fun h => ((hGu 1).2 t h).trans (hout t h).1.symm
  rw [← hG0, ← hG1]
  refine hF.isotopy G hG fun u => forall_apply_of_forall_Ico
    (a := a) (P := fun p => p ∉ Clasper.GraphClasper.tubeCores μ) fun t ht => ?_
  rcases hsplit t ht with h | h
  · rw [(hGu u).1.eq t h]
    exact hoff u t h
  · rw [(hGu u).2 t h]
    exact (hout t h).2

/-- The convex combination of two increasing heights is increasing. -/
theorem deriv_convexComb_pos {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {t s : ℝ}
    (hft : 0 < deriv f t) (hgt : 0 < deriv g t) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < deriv (fun t => (1 - s) * f t + s * g t) t := by
  rw [(((hf.differentiable (by simp) t).hasDerivAt.const_mul (1 - s)).fun_add
    ((hg.differentiable (by simp) t).hasDerivAt.const_mul s)).deriv]
  exact (convex_Ioi (0 : ℝ)) hft hgt (by linarith [hs.2]) hs.1 (by ring)

/-- **Boxes without cores.** Two knots that are graphs in a box which meets no core, equal near
the ends of the window and outside it, have the same value. -/
theorem IsTurnInvariant.eq_of_forall_box_notMem (hF : IsTurnInvariant μ F)
    {K K' : Knot.Link 𝓘(ℝ, E) E 1}
    (hK : IsGraph q lo hi R a b X V (K 0)) (hK' : IsGraph q lo hi R a b X' V' (K' 0))
    (hq : IsChartBox q lo hi R) (hab : a < b) (hb : b < a + 2 * π) {δ : ℝ} (hδ : 0 < δ)
    (hno : ∀ p ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R, q p ∉ Clasper.GraphClasper.tubeCores μ)
    (hends : ∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → X' t = X t ∧ V' t = V t)
    (hout : ∀ t ∈ Ioo b (a + 2 * π), K' 0 t = K 0 t ∧
      K 0 t ∉ Clasper.GraphClasper.tubeCores μ) :
    F K = F K' := by
  have hs : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hsT : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hX := hK.contDiff_height
  have hX' := hK'.contDiff_height
  refine hF.eq_of_family hK hK' hq hab hb hδ
    (U := fun u t => (1 - smoothTransition u) * X t + smoothTransition u * X' t)
    (W := fun u t => (1 - smoothTransition u) • V t + smoothTransition u • V' t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hout
  · exact ((contDiff_const.sub hsT).mul (hX.comp contDiff_snd)).add
      (hsT.mul (hX'.comp contDiff_snd))
  · exact ((contDiff_const.sub hsT).smul (hK.contDiff_coord.comp contDiff_snd)).add
      (hsT.smul (hK'.contDiff_coord.comp contDiff_snd))
  · intro u t ht h
    rw [(hends t ht h).1, (hends t ht h).2, ← add_smul, ← add_mul]
    simp
  · exact fun u t ht => deriv_convexComb_pos hX hX' (hK.deriv_pos t ht) (hK'.deriv_pos t ht) (hs u)
  · exact fun u t ht => mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) R) (hK.mem t ht).2
      (hK'.mem t ht).2 (by linarith [(hs u).2]) (hs u).1 (by ring))
  · exact fun u t ht => hno _ ⟨(convex_Ioo lo hi) (hK.mem t ht).1 (hK'.mem t ht).1
      (by linarith [(hs u).2]) (hs u).1 (by ring), (convex_ball (0 : ℂ) R) (hK.mem t ht).2
      (hK'.mem t ht).2 (by linarith [(hs u).2]) (hs u).1 (by ring)⟩
  · intro t _
    simp [smoothTransition.zero]
  · intro t _
    simp [smoothTransition.one]

end SkeinStructure.NullType

end
