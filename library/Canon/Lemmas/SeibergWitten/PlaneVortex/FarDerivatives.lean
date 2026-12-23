/-
The size of the derivatives of functions on the plane near infinity.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives near infinity

Bounds for the derivatives of products, and of a function whose Wirtinger derivatives are known.

## Main results

* `SeibergWitten.PlaneVortex.isBigO_iteratedFDeriv_mul`: products with functions that are bounded
  with their derivatives.
* `SeibergWitten.PlaneVortex.isBigO_iteratedFDeriv_succ`,
  `SeibergWitten.PlaneVortex.isBigO_iteratedFDeriv_wirtinger`: the Wirtinger derivatives.
-/

open Asymptotics Complex Filter StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l : Filter ℂ} {e : ℂ → ℝ} {n : ℕ}

/-- The derivatives of the image under a linear map. -/
theorem isBigO_iteratedFDeriv_clm {f : ℂ → E} (L : E →L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (h : iteratedFDeriv ℝ n f =O[l] e) : iteratedFDeriv ℝ n (fun z => L (f z)) =O[l] e :=
  (IsBigO.of_bound ‖L‖ (.of_forall fun _ =>
    L.norm_iteratedFDeriv_comp_left hf.contDiffAt (mod_cast le_top))).trans h

variable {f g : ℂ → ℂ}

/-- The derivatives of a product. -/
theorem isBigO_iteratedFDeriv_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ k ≤ n, iteratedFDeriv ℝ k f =O[l] fun _ => (1 : ℝ))
    (h' : ∀ k ≤ n, iteratedFDeriv ℝ k g =O[l] e) :
    iteratedFDeriv ℝ n (fun z => f z * g z) =O[l] e := by
  refine IsBigO.trans (IsBigO.of_norm_le fun z =>
    norm_iteratedFDeriv_mul_le hf hg z (mod_cast le_top)) (IsBigO.fun_sum fun i hi => ?_)
  have h1 := ((h i (by simp at hi; lia)).norm_left.const_mul_left (n.choose i)).mul
    (h' (n - i) (n.sub_le i)).norm_left
  simpa using h1

/-- **The derivatives of a function** from those of its Wirtinger derivatives. -/
theorem isBigO_iteratedFDeriv_succ (hf : ContDiff ℝ ∞ f)
    (h : iteratedFDeriv ℝ n (wirtinger f) =O[l] e)
    (h' : iteratedFDeriv ℝ n (wirtingerBar f) =O[l] e) :
    iteratedFDeriv ℝ (n + 1) f =O[l] e := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := .mul ℝ ℂ
  let L' : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := L.bilinearComp (.id ℝ ℂ) (conjCLE : ℂ →L[ℝ] ℂ)
  have h1 : fderiv ℝ f = fun z => L (wirtinger f z) + L' (wirtingerBar f z) := funext fun z =>
    ContinuousLinearMap.ext fun v => fderiv_apply_eq f z v
  have h2 := contDiff_wirtinger hf
  have h3 : ContDiff ℝ ∞ fun z => L (wirtinger f z) := L.contDiff.comp h2.1
  have h4 : ContDiff ℝ ∞ fun z => L' (wirtingerBar f z) := L'.contDiff.comp h2.2
  refine (isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.ge).trans ?_
  rw [h1, fun_iteratedFDeriv_add (h3.of_le (mod_cast le_top)) (h4.of_le (mod_cast le_top))]
  exact (isBigO_iteratedFDeriv_clm L h2.1 h).add (isBigO_iteratedFDeriv_clm L' h2.2 h')

/-- **The derivatives of the Wirtinger derivatives.** -/
theorem isBigO_iteratedFDeriv_wirtinger (hf : ContDiff ℝ ∞ f)
    (h : iteratedFDeriv ℝ (n + 1) f =O[l] e) :
    iteratedFDeriv ℝ n (wirtinger f) =O[l] e ∧ iteratedFDeriv ℝ n (wirtingerBar f) =O[l] e := by
  let L (a : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2⁻¹ : ℂ) • (.apply ℝ ℂ (1 : ℂ) + a • .apply ℝ ℂ I)
  have h1 (a : ℂ) : iteratedFDeriv ℝ n (fun z => L a (fderiv ℝ f z)) =O[l] e :=
    isBigO_iteratedFDeriv_clm (L a) (hf.fderiv_right le_rfl)
      ((isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.le).trans h)
  have h2 (a z : ℂ) : L a (fderiv ℝ f z) = (fderiv ℝ f z 1 + a * fderiv ℝ f z I) / 2 :=
    (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨?_, ?_⟩
  · convert h1 (-I) using 2
    funext z
    rw [h2, wirtinger, neg_mul, sub_eq_add_neg]
  · convert h1 I using 2
    funext z
    rw [h2, wirtingerBar]

end SeibergWitten.PlaneVortex
