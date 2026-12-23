/-
Finite parts of integrands with an odd primitive.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Finite parts and odd primitives

The finite part of an integral is the value of the primitive at the end point if the primitive is an
odd function of the coordinate at the other one.

## Main results

* `FurtherTheory.hasFinitePart_of_odd`
* `FurtherTheory.HasFinitePart.add_eq_of_odd`: two integrands whose sum has such a primitive.
* `FurtherTheory.HasFinitePart.add_eq_of_primitive`: a form over a path and its image.
-/

noncomputable section

open Filter Set TopologicalRecursion MeasureTheory
open scoped Topology Manifold

namespace FurtherTheory

variable {z f f' : ℝ → ℂ} {G : ℂ → ℂ} {c c' d k : ℂ}

/-- A function that is odd up to a constant has one half of it as its constant term. -/
theorem apply_zero_eq_of_odd {N : ℕ} {a : ℕ → ℂ} {h : ℂ → ℂ} (hh : ContinuousAt h 0)
    (hG : ∀ᶠ w in 𝓝[≠] 0, G w = (∑ j ∈ Finset.range N, a j * (w ^ (j + 1))⁻¹) + h w)
    (hodd : ∀ᶠ w in 𝓝[≠] 0, G w + G (-w) = k) : h 0 = k / 2 := by
  let y : ℝ → ℂ := fun s => s
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hy1 : ∀ᶠ s in 𝓝[>] 0, y s ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun s hs => Complex.ofReal_ne_zero.2 (ne_of_gt hs)
  have hy : Tendsto y (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hy0, hy1⟩
  have hn0 : Tendsto (fun s => -y s) (𝓝[>] 0) (𝓝 0) := by simpa using hy0.neg
  have hn : Tendsto (fun s => -y s) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hn0, hy1.mono fun s hs => neg_ne_zero.2 hs⟩
  let P : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (a j * (1 + (-1) ^ (j + 1))) * Polynomial.X ^ (j + 1)
  have hP (w : ℂ) : P.eval w⁻¹ = (∑ j ∈ Finset.range N, a j * (w ^ (j + 1))⁻¹) +
      ∑ j ∈ Finset.range N, a j * ((-w) ^ (j + 1))⁻¹ := by
    rw [Polynomial.eval_finsetSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_pow,
      neg_pow w, mul_inv, ← inv_pow (-1 : ℂ), inv_neg_one]
    ring
  have h1 : HasPolarPart y 0 (P - Polynomial.C (k - 2 * h 0)) := by
    have h2 : Tendsto (fun s => h (y s) + h (-y s) - 2 * h 0) (𝓝[>] 0) (𝓝 0) := by
      have := ((hh.tendsto.comp hy0).add (hh.tendsto.comp hn0)).sub_const (2 * h 0)
      rwa [show h 0 + h 0 - 2 * h 0 = 0 by ring] at this
    refine h2.congr' ?_
    filter_upwards [hy.eventually hG, hn.eventually hG, hy.eventually hodd] with s h3 h4 h5
    simp only [Pi.zero_apply, intervalIntegral.integral_zero, Polynomial.eval_sub,
      Polynomial.eval_C, hP]
    linear_combination h5 - h3 - h4
  have h2 : HasPolarPart y 0 0 := by simp [HasPolarPart]
  have h3 := congrArg (Polynomial.coeff · 0) (h1.unique hy h2)
  have h4 : P.coeff 0 = 0 := by simp [P, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_sub, h4, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h3
  linear_combination h3 / 2

/-- **The finite part with an odd primitive.**  The integral from `s` is `d` less the value of `G`
at the coordinate `z s`, and `G` is odd up to the constant `k`. -/
theorem hasFinitePart_of_odd (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hf : ∀ s ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f volume s 1) (hG : MeromorphicAt G 0)
    (hodd : ∀ᶠ w in 𝓝[≠] 0, G w + G (-w) = k)
    (h : ∀ᶠ s in 𝓝[>] 0, ∫ t in s..1, f t = d - G (z s)) : HasFinitePart z f (d - k / 2) := by
  obtain ⟨N, a, r, hr, h1⟩ := exists_eq_sum_add_analyticAt hG
  simp only [sub_zero] at h1
  rw [← apply_zero_eq_of_odd hr.continuousAt h1 hodd]
  have h2 : Tendsto (fun s => r (z s)) (𝓝[>] 0) (𝓝 (r 0)) :=
    hr.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  refine ⟨hz, hf, -∑ j ∈ Finset.range N, Polynomial.C (a j) * Polynomial.X ^ (j + 1), by
    simp [Polynomial.finsetSum_coeff], (h2.const_sub d).congr' ?_⟩
  filter_upwards [h, hz.eventually h1] with s h3 h4
  rw [h3, h4]
  simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  ring

/-- Two integrands whose sum has an odd primitive. -/
theorem HasFinitePart.add_eq_of_odd (hc : HasFinitePart z f c) (hc' : HasFinitePart z f' c')
    (hG : MeromorphicAt G 0) (hodd : ∀ᶠ w in 𝓝[≠] 0, G w + G (-w) = k)
    (h : ∀ᶠ s in 𝓝[>] 0, (∫ t in s..1, f t) + ∫ t in s..1, f' t = d - G (z s)) :
    c + c' = d - k / 2 := by
  have h1 := hasFinitePart_sum ![1, 1] hc.1 (f := ![f, f']) (c := ![c, c'])
    (Fin.forall_fin_two.2 ⟨hc, hc'⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
  refine h1.unique (hasFinitePart_of_odd hc.1 h1.2.1 hG hodd ?_)
  filter_upwards [h, Ioc_mem_nhdsGT zero_lt_one] with s hs h2
  rw [intervalIntegral.integral_add (hc.2.1 s h2) (hc'.2.1 s h2), hs]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A form along a part of a path. -/
theorem formAlong_comp_affine (φ : X → ℂ) (γ : ℝ → X) (s r t : ℝ) :
    formAlong φ (fun t => γ (s + r * t)) t = r * formAlong φ γ (s + r * t) := by
  have h : velocity (fun t => γ (s + r * t)) t = r * velocity γ (s + r * t) := by
    have := deriv_comp_mul_left r (fun u => (extChartAt 𝓘(ℂ) (γ (s + r * t)) ∘ γ) (s + u)) t
    rw [deriv_comp_const_add] at this
    exact this
  rw [formAlong, h, formAlong]
  ring

/-- Its integral. -/
theorem integralAlong_comp_affine (φ : X → ℂ) (γ : ℝ → X) (s : ℝ) :
    integralAlong φ (fun t => γ (s + (1 - s) * t)) = ∫ t in s..1, formAlong φ γ t := by
  have h := intervalIntegral.smul_integral_comp_add_mul (formAlong φ γ) (1 - s) s (a := 0) (b := 1)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, ← intervalIntegral.integral_smul] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => formAlong_comp_affine φ γ s (1 - s) t

/-- **The finite part of a form over a path and its image.**  Off `R` the function `Φ` is a
primitive of the form `φ` plus its pull-back under `σ`.  Along the path `γ`, which meets `R` at its
start only, it is a function `G` of the coordinate `z`, odd up to the constant `k`. -/
theorem HasFinitePart.add_eq_of_primitive {φ Φ : X → ℂ} {σ : X → X} {γ : ℝ → X} {R : Set X}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hR : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ R)
    (hΦ : ∀ δ : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ → (∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ R) →
      integralAlong φ δ + integralAlong φ (σ ∘ δ) = Φ (δ 1) - Φ (δ 0))
    (hc : HasFinitePart z (formAlong φ γ) c) (hc' : HasFinitePart z (formAlong φ (σ ∘ γ)) c')
    (hG : MeromorphicAt G 0) (hodd : ∀ᶠ w in 𝓝[≠] 0, G w + G (-w) = k)
    (h : ∀ᶠ s in 𝓝[>] 0, Φ (γ s) = G (z s)) : c + c' = Φ (γ 1) - k / 2 := by
  refine hc.add_eq_of_odd hc' hG hodd ?_
  filter_upwards [h, Ioc_mem_nhdsGT zero_lt_one] with s hs h1
  rw [← integralAlong_comp_affine, ← integralAlong_comp_affine, ← hs]
  refine (hΦ (fun t => γ (s + (1 - s) * t)) (hγ.comp ?_) fun t ht => hR _ ⟨?_, ?_⟩).trans ?_
  · exact ContDiff.contMDiff (by fun_prop)
  · nlinarith [h1.1, h1.2, ht.1]
  · nlinarith [h1.1, h1.2, ht.2]
  · simp

end FurtherTheory

end
