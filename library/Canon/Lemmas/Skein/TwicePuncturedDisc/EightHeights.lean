/-
Threading along a vertical band over the figure-eight curve: the heights and the width may be
changed.
-/
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops

/-!
# Vertical bands over the figure-eight curve

A vertical band over the figure-eight curve of the twice-punctured disc is determined, as far as
threading is concerned, by which of the two branches is the upper one at the double point.  If
the band has half-height `ρ` and heights `g`, and the branch of parameter `0` is more than `2ρ`
above the branch of parameter `1 / 2`, then threading a polynomial along the band gives the same
element of the skein module as threading it along the figure-eight knot `eightLoop`, whose
heights are `cos 2πt` and whose half-height is `1 / 4`.

## Main results

* `Skein.TwicePuncturedDisc.thread_verticalBand_eightCurve`: threading along a vertical band
  over the figure-eight curve with the branch `t = 0` on top.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Vertical bands over the figure-eight curve.**  Let `g` be a smooth height of period `1`
and `ρ > 0` a half-height such that `g t - g t'` exceeds `2ρ` whenever `cos 2πt = 1` and
`cos 2πt' = -1`, that is, at the double point the branch through `t = 0` lies above the branch
through `t = 1 / 2` and their bands are disjoint.  Then threading a polynomial along the vertical
band over the figure-eight curve with heights `g` and half-height `ρ` gives the same element of
the skein module as threading it along the figure-eight knot `eightLoop`. -/
theorem thread_verticalBand_eightCurve {g : ℝ → ℝ} {ρ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : Function.Periodic g 1) (hρ : 0 < ρ)
    (hsep : ∀ t t', cos (2 * π * t) = 1 → cos (2 * π * t') = -1 → 2 * ρ < g t - g t')
    (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand eightCurve g ρ) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => eightLoop := by
  have hmem : ∀ t : ℝ, (!₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :
      EuclideanSpace ℝ (Fin 2)) ∈ Opens.interior twicePuncturedDisc := fun t =>
    eight_mem_interior_twicePuncturedDisc _
  have hcoe : (fun t => (eightCurve t : EuclideanSpace ℝ (Fin 2))) =
      fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :=
    funext fun t => coe_toDisc (hmem t)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ eightCurve :=
    contMDiff_of_contDiff_coe (by
      rw [hcoe]
      exact contDiff_euclidean_two (by fun_prop) (by fun_prop))
  have hper : Function.Periodic eightCurve 1 := fun t => by
    simp only [eightCurve, angle, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]
  have key := thread_verticalBand_eq_of_family (thickenedOrientation orientation) A (n := 1)
    (γ := fun _ _ t => eightCurve t)
    (h := fun u _ t => (1 - u) * g t + u * cos (2 * π * t))
    (r := fun u _ => (1 - u) * ρ + u * (1 / 4))
    (fun _ => hsm.comp (contMDiff_iff_contDiff.2 contDiff_snd))
    (fun _ => by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.2 := hg.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => cos (2 * π * q.2) := by fun_prop
      exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2))
    (fun _ => by fun_prop)
    (fun u hu _ => by
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1]; norm_num
      · have : 0 < (1 - u) * ρ := mul_pos (by linarith) hρ
        nlinarith [hu.1])
    (fun _ _ => hper)
    (fun u _ t => by
      simp only [hgp t, mul_add, mul_one, cos_add_two_pi])
    (fun u _ _ t => mfderiv_ne_zero_of_hasDerivAt_coe (hsm.mdifferentiableAt (by simp))
      (by rw [hcoe]; exact hasDerivAt_eight t) (eight_velocity_ne_zero t))
    (fun u hu i j t t' heq => by
      have heq' : (!₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :
          EuclideanSpace ℝ (Fin 2)) =
          !₂[10 / 3 * sin (2 * π * t'), 10 / 3 * sin (2 * π * t') * cos (2 * π * t')] :=
        toDisc_injOn (hmem t) (hmem t') heq
      rcases eight_separated heq' with hk | h2
      · exact Or.inl ⟨Subsingleton.elim i j, hk⟩
      · right
        have hc1 := abs_le.1 (abs_cos_le_one (2 * π * t))
        have hc2 := abs_le.1 (abs_cos_le_one (2 * π * t'))
        have hu0 := hu.1
        have hu1 := hu.2
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 h2 with h3 | h3
        · -- the branch of `t` is the upper one
          have e1 : cos (2 * π * t) = 1 := by linarith
          have e2 : cos (2 * π * t') = -1 := by linarith
          have hs := hsep t t' e1 e2
          have hk : 0 ≤ (1 - u) * (g t - g t' - 2 * ρ) :=
            mul_nonneg (by linarith) (by linarith)
          have hlt : (1 - u) * ρ + u * (1 / 4) + ((1 - u) * ρ + u * (1 / 4)) <
              (1 - u) * g t + u * cos (2 * π * t) - ((1 - u) * g t' + u * cos (2 * π * t')) := by
            rw [e1, e2]
            rcases eq_or_lt_of_le hu0 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith
          rw [abs_of_pos (lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hρ.le]) hlt)]
          exact hlt
        · -- the branch of `t'` is the upper one
          have e1 : cos (2 * π * t') = 1 := by linarith
          have e2 : cos (2 * π * t) = -1 := by linarith
          have hs := hsep t' t e1 e2
          have hk : 0 ≤ (1 - u) * (g t' - g t - 2 * ρ) :=
            mul_nonneg (by linarith) (by linarith)
          have hlt : (1 - u) * ρ + u * (1 / 4) + ((1 - u) * ρ + u * (1 / 4)) <
              -((1 - u) * g t + u * cos (2 * π * t) - ((1 - u) * g t' + u * cos (2 * π * t'))) := by
            rw [e1, e2]
            rcases eq_or_lt_of_le hu0 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith
          rw [abs_of_neg (by
            have := lt_of_le_of_lt (by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hρ.le] :
              (0 : ℝ) ≤ (1 - u) * ρ + u * (1 / 4) + ((1 - u) * ρ + u * (1 / 4))) hlt
            linarith)]
          exact hlt)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) fun _ => p
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key

end Skein.TwicePuncturedDisc
