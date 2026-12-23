/-
Flat functions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FlatComposition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat functions

`exp (-1 / x)`, continued by zero, has all derivatives bounded by every power less than one of
itself.  The property is kept by composition with smooth maps and by multiplication with positive
smooth functions.  These give the height maps which squash a strip onto a seam.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isFlat_expNegInvGlue`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsFlat.comp`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsFlat.mul_pos`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Polynomial
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Set E} {V' : Set F} {f : E → ℝ}

/-- A polynomial in `1 / x` times `exp (-1 / x)` decays of order one in the latter. -/
theorem decays_polynomial_mul_expNegInvGlue :
    ∀ (r : ℕ) (p : ℝ[X]), Decays (fun _ : Unit => expNegInvGlue) univ r 1
      fun x => p.eval x⁻¹ * expNegInvGlue x
  | 0, p => decays_zero.2 fun y _ δ hδ => by
    set q : ℝ[X] := p.comp (Polynomial.C δ⁻¹ * Polynomial.X)
    have hc : Continuous fun x : ℝ => |q.eval (x / δ)⁻¹ * expNegInvGlue (x / δ)| :=
      ((expNegInvGlue.continuous_polynomial_eval_inv_mul q).comp (continuous_id.div_const δ)).abs
    refine ⟨|q.eval (y / δ)⁻¹ * expNegInvGlue (y / δ)| + 1, ?_⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with x hx hpos
    have hx0 : 0 < x := by
      by_contra h
      exact (hpos ()).ne' (expNegInvGlue.zero_of_nonpos (not_lt.1 h))
    have he : ∀ {a : ℝ}, 0 < a → expNegInvGlue a = Real.exp (-a⁻¹) := fun ha => by
      simp [expNegInvGlue, not_le.2 ha]
    have hkey : p.eval x⁻¹ * expNegInvGlue x =
        q.eval (x / δ)⁻¹ * expNegInvGlue (x / δ) * expNegInvGlue x ^ (1 - δ) := by
      rw [he hx0, he (div_pos hx0 hδ), ← Real.exp_mul, mul_assoc, ← Real.exp_add]
      simp only [q, eval_comp, eval_mul, eval_C, eval_X]
      congr 2
      · field_simp
      · field_simp
        ring
    simp only [Finset.univ_unique, Finset.prod_singleton, Pi.one_apply]
    rw [hkey, abs_mul, abs_of_nonneg (Real.rpow_nonneg (expNegInvGlue.nonneg x) _)]
    exact mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg (expNegInvGlue.nonneg x) _)
  | r + 1, p => decays_succ.2 ⟨decays_polynomial_mul_expNegInvGlue 0 p, fun v => by
      have hmul : (fun x => fderiv ℝ (fun x => p.eval x⁻¹ * expNegInvGlue x) x v) =
          fun x => ((Polynomial.C v * (X ^ 2 * (p - derivative (R := ℝ) p))).eval x⁻¹) *
            expNegInvGlue x := by
        funext x
        rw [(expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).hasFDerivAt.fderiv]
        simp [mul_assoc]
      rw [hmul]
      exact decays_polynomial_mul_expNegInvGlue r _⟩

/-- **`exp (-1 / x)` is flat.** -/
theorem isFlat_expNegInvGlue : IsFlat univ expNegInvGlue :=
  ⟨expNegInvGlue.contDiff.contDiffOn, fun x _ => expNegInvGlue.nonneg x, fun r => by
    simpa using decays_polynomial_mul_expNegInvGlue r 1⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The precomposition of a bound with a continuous map. -/
theorem decays_zero_comp {ι : Type*} [Fintype ι] {g : ι → F → ℝ} {m : F → ℝ} {l : ι → ℝ}
    {φ : E → F} (hV : IsOpen V) (hφ : ContinuousOn φ V) (hmap : MapsTo φ V V')
    (h : Decays g V' 0 l m) : Decays (fun i => g i ∘ φ) V 0 l (m ∘ φ) :=
  decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h (φ y) (hmap hy) δ hδ
    exact ⟨C, (hφ.continuousAt (hV.mem_nhds hy)).eventually hC⟩

omit [FiniteDimensional ℝ E] in
/-- A finite sum of functions decaying of one order decays of that order. -/
theorem decays_sum {ι κ : Type*} [Fintype ι] {g : ι → E → ℝ} {l : ι → ℝ} {r : ℕ} (hV : IsOpen V)
    (s : Finset κ) {m : κ → E → ℝ}
    (hm : ∀ a ∈ s, ContDiffOn ℝ ∞ (m a) V) (h : ∀ a ∈ s, Decays g V r l (m a))
    (h0 : Decays g V r l 0) : Decays g V r l (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (h a (Finset.mem_insert_self a t)).add hV (hm a (Finset.mem_insert_self a t)) ?_
      (ih (fun b hb => hm b (Finset.mem_insert_of_mem hb))
        fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact (ContDiffOn.sum fun b hb => hm b (Finset.mem_insert_of_mem hb)).congr fun z _ =>
      Finset.sum_apply z t m

omit [FiniteDimensional ℝ E] in
/-- Zero decays of every order. -/
theorem decays_const_zero {ι : Type*} [Fintype ι] {g : ι → E → ℝ} {l : ι → ℝ} :
    ∀ r, Decays g V r l 0
  | 0 => decays_zero.2 fun y _ δ _ => ⟨0, Eventually.of_forall fun z _ => by simp⟩
  | r + 1 => decays_succ.2 ⟨decays_const_zero 0, fun v => by
      have h : Decays g V r l 0 := decays_const_zero r
      simpa [Pi.zero_def] using h⟩

omit [FiniteDimensional ℝ E] in
/-- Decay is kept by precomposition with a smooth map. -/
theorem Decays.comp {ι : Type*} [Fintype ι] {g : ι → F → ℝ} {φ : E → F} (hV : IsOpen V)
    (hV' : IsOpen V') (hg : ∀ i, ContinuousOn (g i) V') (hφ : ContDiffOn ℝ ∞ φ V)
    (hmap : MapsTo φ V V') :
    ∀ {r : ℕ} {l : ι → ℝ} {m : F → ℝ}, ContDiffOn ℝ ∞ m V' → Decays g V' r l m →
      Decays (fun i => g i ∘ φ) V r l (m ∘ φ)
  | 0, _, _, _, h => decays_zero_comp hV hφ.continuousOn hmap h
  | r + 1, l, m, hm, h => decays_succ.2
    ⟨decays_zero_comp hV hφ.continuousOn hmap h.zero, fun v => by
      classical
      set b := finBasis ℝ F
      have hgc : ∀ i, ContinuousOn (g i ∘ φ) V := fun i => (hg i).comp hφ.continuousOn hmap
      have hdm : ∀ a, ContDiffOn ℝ ∞ (fun w => fderiv ℝ m w (b a)) V' := fun a =>
        (hm.fderiv_of_isOpen hV' le_rfl).clm_apply contDiffOn_const
      have hq : ∀ a, ContDiffOn ℝ ∞ (fun z => b.repr (fderiv ℝ φ z v) a) V := fun a =>
        (LinearMap.toContinuousLinearMap (b.coord a)).contDiff.comp_contDiffOn
          ((hφ.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const)
      have hterm : ∀ a, Decays (fun i => g i ∘ φ) V r l
          ((fun z => b.repr (fderiv ℝ φ z v) a) * ((fun w => fderiv ℝ m w (b a)) ∘ φ)) :=
        fun a => by
        simpa using (decays_of_contDiffOn hV hgc (hq a)).mul hV (hq a) ((hdm a).comp hφ hmap)
          (Decays.comp hV hV' hg hφ hmap (hdm a) ((decays_succ.1 h).2 (b a)))
      refine (decays_sum hV Finset.univ (fun a _ => (hq a).mul ((hdm a).comp hφ hmap))
        (fun a _ => hterm a) (decays_const_zero r)).congr hV fun z hz => ?_
      rw [Finset.sum_apply, fderiv_comp z
        ((hm.contDiffAt (hV'.mem_nhds (hmap hz))).differentiableAt (by simp))
        ((hφ.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))]
      conv_rhs => rw [ContinuousLinearMap.comp_apply, ← b.sum_repr (fderiv ℝ φ z v), map_sum]
      simp⟩

omit [FiniteDimensional ℝ E] in
/-- **Flat functions composed with smooth maps are flat.** -/
theorem IsFlat.comp {h : F → ℝ} {φ : E → F} (hh : IsFlat V' h) (hV : IsOpen V) (hV' : IsOpen V')
    (hφ : ContDiffOn ℝ ∞ φ V) (hmap : MapsTo φ V V') : IsFlat V (h ∘ φ) :=
  ⟨hh.1.comp hφ hmap, fun _ hz => hh.2.1 _ (hmap hz), fun r =>
    Decays.comp hV hV' (fun _ => hh.1.continuousOn) hφ hmap hh.1 (hh.2.2 r)⟩

omit [FiniteDimensional ℝ E] in
/-- Decay in `f` is decay in a positive multiple of `f`. -/
theorem Decays.mul_pos (hV : IsOpen V) {q : E → ℝ} (hq : ContinuousOn q V)
    (hq0 : ∀ z ∈ V, 0 < q z) :
    ∀ {r : ℕ} {a : ℝ} {m : E → ℝ}, Decays (fun _ : Unit => f) V r (fun _ => a) m →
      Decays (fun _ : Unit => q * f) V r (fun _ => a) m
  | 0, a, m, h => decays_zero.2 fun y hy δ hδ => by
    obtain ⟨C, hC⟩ := decays_zero.1 h y hy δ hδ
    have hqy := hq.continuousAt (hV.mem_nhds hy)
    set K := |C| * (|(q y) ^ (-(a - δ))| + 1)
    refine ⟨K, ?_⟩
    filter_upwards [hC, hV.eventually_mem hy,
      ((hqy.rpow_const (p := -(a - δ)) (Or.inl (hq0 y hy).ne')).abs).eventually
        (gt_mem_nhds (lt_add_one _))] with z hz hzV hzq hpos
    have hq' := hq0 z hzV
    have hf : 0 < f z := pos_of_mul_pos_right (hpos ()) hq'.le
    have hb := hz fun _ => hf
    simp only [Finset.univ_unique, Finset.prod_singleton, Pi.mul_apply] at hb ⊢
    refine hb.trans ?_
    have he : f z ^ (a - δ) = q z ^ (-(a - δ)) * (q z * f z) ^ (a - δ) := by
      rw [Real.mul_rpow hq'.le hf.le, ← mul_assoc, ← Real.rpow_add hq', neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [he, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (_root_.mul_pos hq' hf).le _)
    exact mul_le_mul (le_abs_self C) ((le_abs_self _).trans hzq.le) (Real.rpow_nonneg hq'.le _)
      (abs_nonneg C)
  | r + 1, a, m, h => decays_succ.2 ⟨Decays.mul_pos hV hq hq0 h.zero,
      fun v => Decays.mul_pos hV hq hq0 ((decays_succ.1 h).2 v)⟩

omit [FiniteDimensional ℝ E] in
/-- A flat function times a smooth function decays like the flat one. -/
theorem IsFlat.decays_mul {q : E → ℝ} (hf : IsFlat V f) (hV : IsOpen V) (hq : ContDiffOn ℝ ∞ q V)
    (r : ℕ) : Decays (fun _ : Unit => f) V r 1 (q * f) := by
  simpa using (decays_of_contDiffOn hV (fun _ => hf.1.continuousOn) hq).mul hV hq hf.1 (hf.2.2 r)

omit [FiniteDimensional ℝ E] in
/-- **A flat function times a positive smooth one is flat.** -/
theorem IsFlat.mul_pos {q : E → ℝ} (hf : IsFlat V f) (hV : IsOpen V) (hq : ContDiffOn ℝ ∞ q V)
    (hq0 : ∀ z ∈ V, 0 < q z) : IsFlat V (q * f) :=
  ⟨hq.mul hf.1, fun z hz => mul_nonneg (hq0 z hz).le (hf.2.1 z hz), fun r =>
    Decays.mul_pos hV hq.continuousOn hq0 (hf.decays_mul hV hq r)⟩

end QuantisationTheory.BVBFV.SeamRegularisation
