/-
The scale on which solutions for a moving perturbation change.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# The local scale

Solutions of the Seiberg-Witten equations for a large perturbation `w` change on lengths that depend
on the size of `w`. The inverse of this length is a smooth function, and it changes slowly in
comparison with this length.

## Main results

* `SeibergWitten.VortexSurface.contMDiff_localScale`: the scale is smooth.
* `SeibergWitten.VortexSurface.localScale_mul_abs_pathDeriv_le`,
  `SeibergWitten.VortexSurface.abs_pathDeriv_localScale_le`: it changes slowly.
-/

open Manifold
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {w : ℝ → Y → Fin 3 → ℝ} {r K t : ℝ} {y : Y}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem localScale_pow_four (hr : 0 ≤ r) :
    localScale w r t y ^ 4 = w t y ⬝ᵥ w t y + r ^ (4 / 3 : ℝ) := by
  have h1 : 0 ≤ w t y ⬝ᵥ w t y + r ^ (4 / 3 : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)
  rw [localScale, ← Real.rpow_natCast, ← Real.rpow_mul h1]
  norm_num

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem rpow_le_localScale (hr : 0 ≤ r) : r ^ (1 / 3 : ℝ) ≤ localScale w r t y := by
  have h1 : 0 ≤ w t y ⬝ᵥ w t y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  calc r ^ (1 / 3 : ℝ) = (r ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul hr]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left h1) (by norm_num)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem localScale_pos (hr : 0 < r) : 0 < localScale w r t y :=
  (Real.rpow_pos_of_pos hr _).trans_le (rpow_le_localScale hr.le)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The least value of the scale. -/
theorem le_localScale_pow_three (hr : 0 ≤ r) : r ≤ localScale w r t y ^ 3 := by
  have h1 := pow_le_pow_left₀ (by positivity)
    (rpow_le_localScale (w := w) (t := t) (y := y) hr) 3
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hr, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one] at h1

/-- The function whose fourth root is the scale. -/
private theorem contDiff_dotProduct_add (r : ℝ) :
    ContDiff ℝ ∞ fun a : Fin 3 → ℝ => a ⬝ᵥ a + r ^ (4 / 3 : ℝ) := by
  simp only [dotProduct]
  fun_prop

private theorem pos_of_pos (hr : 0 < r) (a : Fin 3 → ℝ) : 0 < a ⬝ᵥ a + r ^ (4 / 3 : ℝ) :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Real.rpow_pos_of_pos hr _)

theorem contMDiff_localScale (hr : 0 < r)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => localScale w r p.1 p.2 :=
  ((contDiff_dotProduct_add r).rpow_const_of_ne fun a => (pos_of_pos hr a).ne').comp_contMDiff hw

/-- **The scale changes slowly**, with one constant at all points. -/
theorem localScale_mul_abs_pathDeriv_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {h : ℍ[ℝ]}
    (hr : 0 < r)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (hK : ‖pathDeriv e w t y h‖ ≤ K * r) :
    localScale w r t y * |pathDeriv e (localScale w r) t y h| ≤ 2 * K * r := by
  set s := localScale w r t y with hs
  have hs0 : 0 < s := localScale_pos hr
  set a := w t y with ha
  set b := pathDeriv e w t y h with hb
  have h1 := pathDeriv_comp (e := e) (hw.mdifferentiableAt (x := (t, y)) (by simp))
    ((contDiff_dotProduct_add r).differentiable (by simp) a) h
  have h2 := pathDeriv_comp (e := e) (g := fun x : ℝ => x ^ 4)
    ((contMDiff_localScale hr hw).mdifferentiableAt (x := (t, y)) (by simp)) (by fun_prop) h
  have h3 : fderiv ℝ (fun a : Fin 3 → ℝ => a ⬝ᵥ a + r ^ (4 / 3 : ℝ)) a b = 2 * a ⬝ᵥ b := by
    have h4 (i : Fin 3) : HasFDerivAt (fun a : Fin 3 → ℝ => a i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) a := hasFDerivAt_apply i a
    have h5 := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h4 i).mul (h4 i)).add_const
      (r ^ (4 / 3 : ℝ))).fderiv
    refine (congrArg (· b) h5).trans ?_
    simp [dotProduct, Finset.mul_sum, two_mul]
  have h4 : 4 * s ^ 3 * pathDeriv e (localScale w r) t y h = 2 * a ⬝ᵥ b := by
    simp only [localScale_pow_four hr.le] at h2
    rw [← h3, ← h1, h2]
    simp
    ring
  have h5 (i : Fin 3) : |a i| ≤ s ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h6 := Finset.single_le_sum (f := fun i => a i * a i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have h7 := localScale_pow_four (w := w) (t := t) (y := y) hr.le
    have h8 : 0 ≤ r ^ (4 / 3 : ℝ) := by positivity
    simp only [dotProduct] at h7
    nlinarith
  have h6 : |a ⬝ᵥ b| ≤ 3 * (s ^ 2 * (K * r)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [abs_mul]
    exact mul_le_mul (h5 i) ((norm_le_pi_norm b i).trans hK) (abs_nonneg _) (by positivity)
  have h7 : 0 ≤ K * r := (norm_nonneg b).trans hK
  have h8 : 4 * s ^ 3 * |pathDeriv e (localScale w r) t y h| = 2 * |a ⬝ᵥ b| := by
    rw [← abs_of_pos (show 0 < 4 * s ^ 3 by positivity), ← abs_mul, h4, abs_mul, abs_two]
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * s ^ 2 by positivity)
  linarith [mul_nonneg (sq_nonneg s) h7]

/-- **The scale changes slowly.** -/
theorem abs_pathDeriv_localScale_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {h : ℍ[ℝ]}
    (hr : 0 < r)
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (hK : ‖pathDeriv e w t y h‖ ≤ K * r) :
    |pathDeriv e (localScale w r) t y h| ≤ 2 * K * localScale w r t y ^ 2 := by
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hK) hr
  refine le_of_mul_le_mul_left ((localScale_mul_abs_pathDeriv_le hr hw hK).trans ?_)
    (localScale_pos (w := w) (t := t) (y := y) hr)
  calc 2 * K * r ≤ 2 * K * localScale w r t y ^ 3 := by
        gcongr
        exact le_localScale_pow_three hr.le
    _ = _ := by ring

end SeibergWitten.VortexSurface
