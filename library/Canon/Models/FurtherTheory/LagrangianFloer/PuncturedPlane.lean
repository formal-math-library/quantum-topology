/-
Square roots and logarithms on the punctured plane.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Homotopy.Lifting

/-!
# Square roots and logarithms on the punctured plane

## Main results

* `FurtherTheory.LagrangianFloer.not_sq_eq_zpow`: odd powers of the coordinate have no continuous
  square root.
* `FurtherTheory.LagrangianFloer.not_eq_zpow_mul`: no power of the coordinate with an exponent other
  than zero is a quotient of functions without zeros on the affine lines of the projective line.
-/

open Complex Set

namespace FurtherTheory.LagrangianFloer

/-- No odd power of the coordinate has a continuous square root on the punctured plane. -/
theorem not_sq_eq_zpow {g : {z : ℂ // z ≠ 0} → ℂ} (hg : Continuous g) {m : ℤ} (hm : Odd m)
    {c : ℂ} (hc : c ≠ 0) : ¬ ∀ z, g z ^ 2 = c * (z : ℂ) ^ m := fun h => by
  let e : ℂ → {z : ℂ // z ≠ 0} := fun u => ⟨exp u, exp_ne_zero u⟩
  let f : ℂ → ℂ := fun u => g (e u) * exp (-(m * u) / 2)
  have hf : Continuous f :=
    (hg.comp (Continuous.subtype_mk (by fun_prop) _)).mul (by fun_prop)
  have hsq : ∀ u, f u ^ 2 = c := fun u => by
    show (g (e u) * exp (-(m * u) / 2)) ^ 2 = c
    rw [mul_pow, h, ← exp_int_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
    simp [mul_div_cancel₀]
  have h0 : f 0 ≠ 0 := fun h0 => hc (by rw [← hsq 0, h0]; simp)
  have key : EqOn f (fun _ => f 0) univ := by
    refine ((convex_univ (𝕜 := ℝ)).isPreconnected.eq_or_eq_neg_of_sq_eq hf.continuousOn continuousOn_const
      (fun u _ => by simp [hsq]) fun _ => h0).resolve_right fun h1 => h0 ?_
    have h2 : f 0 = -f 0 := h1 (mem_univ 0)
    linear_combination h2 / 2
  have h1 : g (e (2 * Real.pi * I)) = g (e 0) := congrArg g (Subtype.ext (by simp [e, exp_two_pi_mul_I]))
  have h2 : exp (-(m * (2 * Real.pi * I)) / 2) = -1 := by
    obtain ⟨k, rfl⟩ := hm
    rw [show -(((2 * k + 1 : ℤ) : ℂ) * (2 * Real.pi * I)) / 2 =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * I) + -(Real.pi * I) by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, exp_neg, exp_pi_mul_I]
    norm_num
  have h3 := key (mem_univ (2 * Real.pi * I))
  simp only [f, h1, h2] at h3 h0
  simp only [mul_neg, mul_one, mul_zero, neg_zero, zero_div, exp_zero] at h3 h0
  exact h0 (by linear_combination -h3 / 2)

/-- A continuous function without zeros on the complex plane has a continuous logarithm. -/
theorem exists_exp_eq {f : ℂ → ℂ} (hf : Continuous f) (h0 : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z, exp (g z) = f z := by
  obtain ⟨g, ⟨-, hg⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => ⟨f z, h0 z⟩, hf.subtype_mk _⟩ : C(ℂ, {z : ℂ // z ≠ 0})) 0 (log (f 0))
    (Subtype.ext (exp_log (h0 0)))
  exact ⟨g, g.continuous, fun z => congrArg Subtype.val (congrFun hg z)⟩

/-- For `m ≠ 0` the function `c zᵐ` on the punctured plane is no quotient of continuous functions
without zeros on the two affine lines of the projective line. -/
theorem not_eq_zpow_mul {f₀ f₁ : ℂ → ℂ} (h₀ : Continuous f₀) (h₀' : ∀ z, f₀ z ≠ 0)
    (h₁ : Continuous f₁) (h₁' : ∀ z, f₁ z ≠ 0) {m : ℤ} (hm : m ≠ 0) {c : ℂ} :
    ¬ ∀ z ≠ 0, f₀ z = c * z ^ m * f₁ z⁻¹ := fun h => by
  obtain ⟨a, ha, ha'⟩ := exists_exp_eq h₀ h₀'
  obtain ⟨b, hb, hb'⟩ := exists_exp_eq h₁ h₁'
  have hk : ∀ u : ℂ, exp (a (exp u) - m * u - b (exp (-u))) = c := fun u => by
    rw [exp_sub, exp_sub, ha', hb', h _ (exp_ne_zero u), exp_int_mul, exp_neg]
    field_simp [h₁' (exp u)⁻¹, exp_ne_zero u]
  have h1 := isCoveringMap_exp.const_of_comp (g := fun u => a (exp u) - m * u - b (exp (-u)))
    (by fun_prop) (fun u v => Subtype.ext ((hk u).trans (hk v).symm)) (2 * Real.pi * I) 0
  simp only [exp_neg, exp_two_pi_mul_I, exp_zero, mul_zero] at h1
  have h2 : (m : ℂ) * (2 * Real.pi * I) = 0 := by linear_combination -h1
  simp [hm, Real.pi_ne_zero] at h2

end FurtherTheory.LagrangianFloer
