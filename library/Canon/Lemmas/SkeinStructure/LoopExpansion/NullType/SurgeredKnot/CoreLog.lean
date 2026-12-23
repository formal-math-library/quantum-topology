/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Interpolate
import Canon.Lemmas.Tangle.FramingClass
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Graphs in a box round a core

The box round a core is that of the solid torus, with the angle tilted by a linear function of
the disc coordinate.  A graph off the core has a logarithm of its disc coordinate, and two graphs
whose logarithms have the same ends are joined by graphs off the core.

## Main results

* `SkeinStructure.NullType.exists_contDiff_log_Icc`: the logarithm.
* `SkeinStructure.NullType.IsTurnInvariant.eq_of_log`: the same ends give the same value.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- A smooth complex function without zeros on an interval has a smooth logarithm there. -/
theorem exists_contDiff_log_Icc {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) {a b : ℝ} (hab : a < b)
    (h0 : ∀ t ∈ Icc a b, v t ≠ 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ ∀ t ∈ Icc a b, Complex.exp (L t) = v t := by
  set w : ℝ → ℂ := fun s => v (a + (b - a) * s) with hw
  have hwc : ContDiff ℝ ∞ w := hv.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  obtain ⟨δ, hδ, hsub⟩ := TangleB.Curve.exists_pos_Icc_subset_of_isOpen
    (isOpen_ne_fun hwc.continuous (continuous_const (y := (0 : ℂ))))
    fun s hs => h0 _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨ρ, hρc, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  obtain ⟨L, hL, -, hLexp⟩ := TangleB.Curve.exists_contDiff_log (z := w ∘ ρ) (hwc.comp hρc)
    fun s => hsub (hρmem s)
  refine ⟨fun t => Complex.log ((w ∘ ρ) 0) + L ((t - a) / (b - a)),
    contDiff_const.add (hL.comp ((contDiff_id.sub contDiff_const).div_const _)), fun t ht => ?_⟩
  have hmem : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
  have hval : (w ∘ ρ) ((t - a) / (b - a)) = v t := by
    simp only [Function.comp, hρid _ hmem, hw, mul_div_cancel₀ (t - a) (sub_ne_zero.2 hab.ne')]
    rw [add_sub_cancel]
  have hne : (w ∘ ρ) 0 ≠ 0 := hsub (hρmem 0)
  rw [Complex.exp_add, Complex.exp_log hne, ← hLexp, hval]

variable {ι E α : Type*}

/-- The box round the core of `μ i`: the height is `a` times the angle plus the inner product of
`c` with the disc coordinate. -/
def coreChart (μ : ι → ℝ × ℂ → E) (i : ι) (c : ℂ) (a : ℝ) (p : ℝ × ℂ) : E :=
  μ i ((p.1 - inner ℝ c p.2) / a, p.2)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A box round a core, on which the angle varies by less than `π`. -/
structure IsCoreBox (μ : ι → ℝ × ℂ → E) (i : ι) (c : ℂ) (a lo hi R : ℝ) : Prop where
  /-- The height depends on the angle. -/
  ne_zero : a ≠ 0
  /-- The box is short. -/
  width : hi - lo < π * |a|
  /-- The radius is positive. -/
  pos : 0 < R
  /-- The box lies in the solid torus. -/
  le_one : R ≤ 1
  /-- The map is a chart on the box. -/
  box : IsChartBox (coreChart μ i c a) lo hi R

variable {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α} {i : ι} {c : ℂ}
  {σ lo hi R a b : ℝ}

/-- In a box round a core the points off the axis are off the cores. -/
theorem IsCoreBox.notMem_tubeCores (hC : IsCoreBox μ i c σ lo hi R) (hμ : IsOpenTubes μ)
    {x : ℝ} {v : ℂ} (hv : v ≠ 0) (hvR : ‖v‖ < R) :
    coreChart μ i c σ (x, v) ∉ Clasper.GraphClasper.tubeCores μ :=
  hμ.notMem_tubeCores i hv (hvR.trans_le hC.le_one)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The disc coordinate of a graph off the cores does not vanish. -/
theorem IsGraph.coord_ne_zero {X : ℝ → ℝ} {V : ℝ → ℂ}
    {K : ℝ → E} (hK : IsGraph (coreChart μ i c σ) lo hi R a b X V K)
    (hoff : ∀ t, K t ∉ Clasper.GraphClasper.tubeCores μ) {t : ℝ} (ht : t ∈ Icc a b) :
    V t ≠ 0 := by
  intro h0
  apply hoff t
  rw [hK.eq t ht, h0]
  exact mem_iUnion.2 ⟨i, (X t - inner ℝ c 0) / σ, rfl⟩

/-- **Logarithms with the same ends.** Two knots that are graphs off a core, agree outside the
window and have heights and logarithms equal near the ends have the same value. -/
theorem IsTurnInvariant.eq_of_log (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hC : IsCoreBox μ i c σ lo hi R) {K K' : Knot.Link 𝓘(ℝ, E) E 1} {X X' : ℝ → ℝ}
    {V V' L L' : ℝ → ℂ} (hK : IsGraph (coreChart μ i c σ) lo hi R a b X V (K 0))
    (hK' : IsGraph (coreChart μ i c σ) lo hi R a b X' V' (K' 0))
    (hab : a < b) (hb : b < a + 2 * π) {δ : ℝ} (hδ : 0 < δ)
    (hL : ContDiff ℝ ∞ L) (hexp : ∀ t ∈ Icc a b, Complex.exp (L t) = V t)
    (hL' : ContDiff ℝ ∞ L') (hexp' : ∀ t ∈ Icc a b, Complex.exp (L' t) = V' t)
    (hends : ∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → X' t = X t ∧ L' t = L t)
    (hout : ∀ t ∈ Ioo b (a + 2 * π), K' 0 t = K 0 t ∧
      K 0 t ∉ Clasper.GraphClasper.tubeCores μ) :
    F K = F K' := by
  have hs : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hsT : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hnorm : ∀ u, ∀ t ∈ Icc a b,
      ‖Complex.exp ((1 - smoothTransition u) • L t + smoothTransition u • L' t)‖ < R := by
    intro u t ht
    rw [Complex.norm_exp, ← Real.exp_log hC.pos, Real.exp_lt_exp, Complex.add_re,
      Complex.smul_re, Complex.smul_re]
    have h1 : (L t).re < log R := by
      rw [← Real.exp_lt_exp, Real.exp_log hC.pos, ← Complex.norm_exp, hexp t ht]
      exact mem_ball_zero_iff.1 (hK.mem t ht).2
    have h2 : (L' t).re < log R := by
      rw [← Real.exp_lt_exp, Real.exp_log hC.pos, ← Complex.norm_exp, hexp' t ht]
      exact mem_ball_zero_iff.1 (hK'.mem t ht).2
    exact (convex_Iio (log R)) h1 h2 (by linarith [(hs u).2]) (hs u).1 (by ring)
  refine hF.eq_of_family hK hK' hC.box hab hb hδ
    (U := fun u t => (1 - smoothTransition u) * X t + smoothTransition u * X' t)
    (W := fun u t => Complex.exp ((1 - smoothTransition u) • L t + smoothTransition u • L' t))
    ?_ ?_ ?_ ?_ hnorm ?_ ?_ ?_ hout
  · exact ((contDiff_const.sub hsT).mul (hK.contDiff_height.comp contDiff_snd)).add
      (hsT.mul (hK'.contDiff_height.comp contDiff_snd))
  · exact Complex.contDiff_exp.comp (((contDiff_const.sub hsT).smul (hL.comp contDiff_snd)).add
      (hsT.smul (hL'.comp contDiff_snd)))
  · intro u t ht h
    rw [(hends t ht h).1, (hends t ht h).2, ← add_smul, ← add_mul, sub_add_cancel, one_smul,
      one_mul, hexp t ht]
    simp
  · exact fun u t ht => deriv_convexComb_pos hK.contDiff_height hK'.contDiff_height
      (hK.deriv_pos t ht) (hK'.deriv_pos t ht) (hs u)
  · exact fun u t ht => hC.notMem_tubeCores hμ (Complex.exp_ne_zero _) (hnorm u t ht)
  · intro t ht
    simp [smoothTransition.zero, hexp t ht]
  · intro t ht
    simp [smoothTransition.one, hexp' t ht]

end SkeinStructure.NullType

end
