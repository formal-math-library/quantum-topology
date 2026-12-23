/-
Slow changes of the frame along a surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Slow changes of the frame

The frame of the normal planes of a surface depends on the field that the surface follows, and on
the velocity of its curve. If these change slowly, then the frame is near that of a constant field,
and its shear changes slowly.

## Main definition

* `SeibergWitten.HeegaardPlug.IsSlow`: slow changes.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {σ C μ t u' : ℝ} {v' x' : ℂ} {u : ℝ → ℝ} {v x : ℝ → ℂ}

/-- The field `v` and the velocity `x` of the curve change slowly: either the field is small, or the
velocity is small and the field is real. -/
structure IsSlow (C μ : ℝ) (v x : ℂ) (u' : ℝ) (v' x' : ℂ) : Prop where
  norm_mul_le : ‖v‖ * ‖x‖ ≤ C * μ
  norm_deriv_mul_le : ‖v'‖ * ‖x‖ ≤ C
  norm_mul_deriv_le : ‖v‖ * ‖x'‖ ≤ C
  norm_le : ‖x‖ ≤ C
  norm_deriv_le : ‖x'‖ ≤ C / μ
  abs_le : |u'| ≤ C / μ
  small_or_real : ‖v‖ ≤ C * μ ∧ ‖v'‖ ≤ C ∨ v.im = 0 ∧ v'.im = 0

/-- The factor changes slowly. -/
theorem exists_hasDerivAt_graphScale (hσ : |σ| = 1) (hC : 1 ≤ C) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hx : HasDerivAt x x' t) (hu1 : |u t| ≤ 1)
    (h : 1 / 4 ≤ u t - σ * (conj (v t) * x t).im) (H : IsSlow C μ (v t) (x t) u' v' x') :
    ∃ k, HasDerivAt (fun s => graphScale σ (u s) (v s) (x s)) k t ∧
      |k| ≤ 160 * C ^ 3 / μ ∧ |graphScale σ (u t) (v t) (x t)| ≤ 8 * C ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := H
  have e1 : HasDerivAt (fun s => (conj (v s) * x s).im) (conj v' * x t + conj (v t) * x').im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (hv.star.mul hx)
  have e2 := hu.sub (e1.const_mul σ)
  have e3 := (hx.norm_sq).const_add 1
  set g := u t - σ * (conj (v t) * x t).im with hg
  have h7 : C ≤ C / μ := le_div_self (by linarith) hμ hμ1
  have h8 (a : ℂ) : |σ * a.im| ≤ ‖a‖ := by
    rw [abs_mul, hσ, one_mul]
    exact abs_im_le_norm a
  have h9 : |g| ≤ 2 * C := by
    refine (abs_sub _ _).trans ((add_le_add hu1 ((h8 _).trans (?_ : _ ≤ C * μ))).trans ?_)
    · simpa using h1
    linarith [mul_le_of_le_one_right (by linarith : 0 ≤ C) hμ1]
  have h10 : 1 + ‖x t‖ ^ 2 ≤ 2 * C ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2]
  have h11 : 1 / 16 ≤ g ^ 2 := by nlinarith
  refine ⟨_, e3.div e2 (by linarith), ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < g ^ 2), div_le_iff₀ (by linarith)]
    have h12 : |2 * inner ℝ (x t) x' * g| ≤ 2 * (C * (C / μ)) * (2 * C) := by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h13 : |(1 + ‖x t‖ ^ 2) * (u' - σ * (conj v' * x t + conj (v t) * x').im)| ≤
        2 * C ^ 2 * (3 * (C / μ)) := by
      have h14 : ‖conj v' * x t + conj (v t) * x'‖ ≤ C + C :=
        norm_add_le_of_le (by simpa using h2) (by simpa using h3)
      rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      refine (abs_sub _ _).trans ((add_le_add h6 ((h8 _).trans h14)).trans ?_)
      linarith
    refine (abs_sub _ _).trans ((add_le_add h12 h13).trans ?_)
    calc _ = 160 * C ^ 3 / μ * (1 / 16) := by ring
      _ ≤ _ := by gcongr
  · rw [graphScale, abs_div, ← hg, abs_of_pos (by linarith : 0 < g), div_le_iff₀ (by linarith),
      abs_of_pos (by positivity)]
    nlinarith

/-- The shear of the frame is small and changes slowly. -/
theorem exists_hasDerivAt_graphShear (hσ : |σ| = 1) (hC : 1 ≤ C) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hx : HasDerivAt x x' t)
    (hu1 : u t ∈ Set.Icc (1 / 2) 1)
    (h : 1 / 4 ≤ u t - σ * (conj (v t) * x t).im) (H : IsSlow C μ (v t) (x t) u' v' x') :
    ∃ k, HasDerivAt (fun s => graphShear σ (u s) (v s) (x s)) k t ∧
      ‖k‖ ≤ 800 * C ^ 5 ∧ ‖graphShear σ (u t) (v t) (x t)‖ ≤ 18 * C ^ 4 * μ := by
  have hu2 : |u t| ≤ 1 := by rw [abs_of_pos] <;> linarith [hu1.1, hu1.2]
  obtain ⟨k, h8, h9, h10⟩ := exists_hasDerivAt_graphScale hσ hC hμ hμ1 hu hv hx hu2 h H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have e1 : HasDerivAt (fun s => (v s).im) v'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hv
  have e2 := (((h8.mul e1).ofReal_comp.mul hv).sub ((hv.mul hx).const_mul (σ : ℂ))).div
    hu.ofReal_comp (ofReal_ne_zero.2 (by linarith [hu1.1]))
  set K := graphScale σ (u t) (v t) (x t)
  have hσ' : ‖(σ : ℂ)‖ = 1 := by rw [norm_real, Real.norm_eq_abs, hσ]
  have hC45 : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  have hC14 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have a1 : ‖((K * (v t).im : ℝ) : ℂ) * v t‖ ≤ 8 * C ^ 4 * μ := by
    obtain h7 | h7 := h7
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
      calc _ ≤ 8 * C ^ 2 * (C * μ) * (C * μ) := by
            gcongr
            exacts [(abs_im_le_norm _).trans h7.1, h7.1]
        _ = 8 * C ^ 4 * μ * μ := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hμ1
    · rw [h7.1, mul_zero, ofReal_zero, zero_mul, norm_zero]
      positivity
  have a2 : ‖((k * (v t).im + K * v'.im : ℝ) : ℂ) * v t + ((K * (v t).im : ℝ) : ℂ) * v'‖ ≤
      176 * C ^ 5 := by
    obtain h7 | h7 := h7
    · have c1 : |k * (v t).im + K * v'.im| ≤ 160 * C ^ 3 / μ * (C * μ) + 8 * C ^ 2 * C := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        exacts [(abs_im_le_norm _).trans h7.1, (abs_im_le_norm _).trans h7.2]
      have c2 : |K * (v t).im| ≤ 8 * C ^ 2 * (C * μ) := by
        rw [abs_mul]
        gcongr
        exact (abs_im_le_norm _).trans h7.1
      refine (norm_add_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le c1) h7.1)
        (norm_mul_le_of_le ((norm_real _).trans_le c2) h7.2)).trans ?_
      calc _ = (160 * C ^ 5 + 16 * C ^ 4) * μ := by field_simp; ring
        _ ≤ (160 * C ^ 5 + 16 * C ^ 5) * 1 := by gcongr
        _ = _ := by ring
    · rw [h7.1, h7.2]
      simp
      positivity
  have b1 : ‖(σ : ℂ) * (v t * x t)‖ ≤ C * μ := by rwa [norm_mul, hσ', one_mul, norm_mul]
  have b2 : ‖(σ : ℂ) * (v' * x t + v t * x')‖ ≤ C + C := by
    rw [norm_mul, hσ', one_mul]
    exact norm_add_le_of_le (by rwa [norm_mul]) (by rwa [norm_mul])
  have c1 := norm_sub_le_of_le a1 b1
  have c2 := norm_sub_le_of_le a2 b2
  have hu3 : ‖(u t : ℂ)‖ ≤ 1 := by rwa [norm_real]
  refine ⟨_, e2.congr_of_eventuallyEq (.of_forall fun s => by simp [graphShear]), ?_, ?_⟩
  · rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ (by nlinarith [hu1.1])]
    refine (norm_sub_le_of_le (norm_mul_le_of_le c2 hu3)
      (norm_mul_le_of_le c1 ((norm_real _).trans_le h6))).trans ?_
    calc _ = 176 * C ^ 5 + 2 * C + 8 * C ^ 5 + C ^ 2 := by field_simp; ring
      _ ≤ 800 * C ^ 5 * (1 / 4) := by linarith [pow_le_pow_right₀ hC (by norm_num : 2 ≤ 5)]
      _ ≤ 800 * C ^ 5 * u t ^ 2 := by gcongr; nlinarith [hu1.1]
  · rw [graphShear, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu1.1]),
      div_le_iff₀ (by linarith [hu1.1]), ← ofReal_mul]
    refine c1.trans ?_
    calc _ = (8 * C ^ 4 + C) * μ := by ring
      _ ≤ 18 * C ^ 4 * μ * (1 / 2) := by nlinarith
      _ ≤ _ := by gcongr; exact hu1.1

end SeibergWitten.HeegaardPlug
