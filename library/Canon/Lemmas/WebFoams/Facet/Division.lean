/-
Functions that vanish where two coordinates do.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.InstantonFloer.Webs.Bifold

/-!
# Division by two coordinates

Hadamard's lemma with parameters: a smooth function that vanishes where the first two coordinates do
is a sum of multiples of these coordinates, with smooth factors.

## Main result

* `WebFoams.exists_eq_mul_add_mul`.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ}

/-- A function that vanishes where the first two coordinates do is a combination of them. -/
theorem exists_eq_mul_add_mul {g : Coord (n + 2) → ℝ} (hg : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v)
    (h0 : ∀ᶠ v in 𝓝 0, v 0 = 0 → v 1 = 0 → g v = 0) :
    ∃ a b : Coord (n + 2) → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ᶠ v in 𝓝 0, g v = v 0 * a v + v 1 * b v := by
  obtain ⟨f, hf, hfg⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hg
  let e : Fin 2 → Coord (n + 2) := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  let y : Coord (n + 2) → Coord (n + 2) := fun v => v 0 • e 0 + v 1 • e 1
  let π : Coord (n + 2) → ℝ → Coord (n + 2) := fun v r => v - y v + r • y v
  have hy : ContDiff ℝ ∞ y := by fun_prop
  have hπ : ContDiff ℝ ∞ (Function.uncurry π) :=
    ((contDiff_fst.sub (hy.comp contDiff_fst)).add (contDiff_snd.smul (hy.comp contDiff_fst)))
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have ha (i : Fin 2) : ContDiff ℝ ∞ fun v => ∫ r in (0 : ℝ)..1, fderiv ℝ f (π v r) (e i) :=
    contDiff_intervalIntegral_of_contDiff (ψ := fun v r => fderiv ℝ f (π v r) (e i))
      ((hd.comp hπ).clm_apply contDiff_const)
  refine ⟨_, _, ha 0, ha 1, ?_⟩
  have h1 : Tendsto (fun v => v - y v) (𝓝 0) (𝓝 0) := by
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp [y])
  filter_upwards [hfg, h1.eventually hfg, h1.eventually h0] with v h2 h3 h4
  have h5 : f (v - y v) = 0 := by
    rw [h3]
    exact h4 (by simp [y, e]) (by simp [y, e])
  have h6 (r : ℝ) : HasDerivAt (fun r => f (π v r))
      (v 0 * fderiv ℝ f (π v r) (e 0) + v 1 * fderiv ℝ f (π v r) (e 1)) r := by
    have k1 : HasDerivAt (π v) (y v) r := by
      exact (((hasDerivAt_id r).smul_const (y v)).const_add (v - y v)).congr_deriv (one_smul ℝ _)
    have k2 := (hf.differentiable (by simp) (π v r)).hasFDerivAt.comp_hasDerivAt r k1
    refine k2.congr_deriv ?_
    simp [y]
  have hc (i : Fin 2) : Continuous fun r => fderiv ℝ f (π v r) (e i) :=
    ((hd.comp hπ).continuous.comp (Continuous.prodMk_right v)).clm_apply continuous_const
  have hi (k : ℝ) (i : Fin 2) : IntervalIntegrable (fun r => k * fderiv ℝ f (π v r) (e i))
      MeasureTheory.volume 0 1 := (continuous_const.mul (hc i)).intervalIntegrable _ _
  have h7 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h6 r)
    ((hi (v 0) 0).add (hi (v 1) 1))
  rw [intervalIntegral.integral_add (hi _ 0) (hi _ 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h7
  rw [← h2, h7]
  simp [π, h5]

end WebFoams
