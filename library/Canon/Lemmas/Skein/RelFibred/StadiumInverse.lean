/-
A smooth left inverse of the first coordinate of the centre line of the stadium.
-/
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Analysis.Stadium
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A left inverse of the centre line of the stadium

## Main results

* `Real.exists_contDiff_leftInverse_stadiumLam`: the first coordinate of the centre line of the
  stadium has a smooth left inverse on the first half of the period.
-/

open scoped ContDiff
open Set

namespace Real

/-- The first coordinate of the centre line of the stadium has a smooth left inverse on the
first half of the period. -/
theorem exists_contDiff_leftInverse_stadiumLam {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ ι : ℝ → ℝ, ContDiff ℝ ∞ ι ∧ ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (stadiumLam δ σ) = σ := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => stadiumLam δ (t / 2) :=
    (contDiff_stadiumLam δ).comp (contDiff_id.div_const 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => stadiumLam δ (t / 2))
      (deriv (stadiumLam δ) (t / 2) * (1 / 2)) t := fun t _ => by
    have h1 : HasDerivAt (stadiumLam δ) (deriv (stadiumLam δ) (t / 2)) (t / 2) :=
      ((contDiff_stadiumLam δ).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    exact h1.comp t h2
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t : ℝ => stadiumLam δ (t / 2)) t :=
    fun t ht => by
      rw [(hd t ht).deriv]
      exact mul_pos (deriv_stadiumLam_pos hδ hδ' (hmem t ht)) (by norm_num)
  have hmono : StrictMonoOn (fun t : ℝ => stadiumLam δ (t / 2)) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuous.continuousOn
      fun t ht => hpos t (interior_subset ht)
  obtain ⟨σ, hσ, hσc⟩ := ArcInverse.exists_contDiff_leftInverse hc hmono.injOn
    fun t ht => (hpos t ht).ne'
  refine ⟨fun y => σ y / 2, hσ.div_const 2, fun t ht => ?_⟩
  have h2 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := hσc (2 * t) h2
  simp only [mul_div_cancel_left₀ t (two_ne_zero' ℝ)] at h3
  change σ (stadiumLam δ t) / 2 = t
  rw [h3]
  ring

end Real
