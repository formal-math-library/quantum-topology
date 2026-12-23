import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# An integrable majorant for products of chord rates

Near a critical value `v` the rate of a chord in a word of non-zero class is, after a small power
has been handed on to a nearer chord, of order `|t - v| ^ (-a)` for an exponent `a` below one. A
product over the levels of one plus the sum of these singularities is integrable on boxes.

## Main results

* `Canon.Kontsevich.majorantExponent`: the exponent for `m` chords.
* `Canon.Kontsevich.integrableOn_prod_majorant`: the majorant is integrable on boxes.
-/

noncomputable section

open Set MeasureTheory

namespace Canon.Kontsevich

/-- The exponent of the majorant for `m` chords: a little below one. -/
def majorantExponent (m : ℕ) : ℝ := 1 - 1 / (4 * (m + 1))

/-- The exponent of the majorant is less than one. -/
lemma majorantExponent_lt_one (m : ℕ) : majorantExponent m < 1 :=
  sub_lt_self _ (by positivity)

/-- A singularity of order less than one is integrable on bounded intervals. -/
lemma integrableOn_abs_sub_rpow (v : ℝ) {a : ℝ} (ha : a < 1) (L R : ℝ) :
    IntegrableOn (fun t => |t - v| ^ (-a)) (Icc L R) := by
  rcases le_or_gt L R with hLR | hLR
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hLR]
    have hloc : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ (-a)) volume 0 c := by
      intro c
      have pos : ∀ c, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ (-a)) volume 0 c :=
        fun c hc => (intervalIntegral.intervalIntegrable_rpow' (r := -a) (by linarith)).congr
          fun x hx => by
            rw [uIoc_of_le hc] at hx
            simp only [abs_of_pos hx.1]
      rcases le_total 0 c with hc | hc
      · exact pos c hc
      · refine (IntervalIntegrable.iff_comp_neg (f := fun x => |x| ^ (-a)) (a := 0) (b := c)
          (by simp)).2 ?_
        simpa using pos (-c) (by linarith)
    simpa using ((hloc (L - v)).symm.trans (hloc (R - v))).comp_sub_right v
  · simp [Icc_eq_empty (not_le.2 hLR)]

/-- The majorant is integrable on boxes. -/
theorem integrableOn_prod_majorant {ι : Type*} [Fintype ι] (v : ι → ℝ) {a : ℝ} (ha : a < 1)
    (L R : ℝ) (m : ℕ) :
    IntegrableOn (fun t : Fin m → ℝ => ∏ j, (1 + ∑ i, |t j - v i| ^ (-a)))
      (pi univ fun _ => Icc L R) := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  refine Integrable.fintype_prod (f := fun _ s => 1 + ∑ i, |s - v i| ^ (-a)) fun _ => ?_
  exact (integrable_const 1).add
    (integrable_finsetSum _ fun i _ => integrableOn_abs_sub_rpow (v i) ha L R)

end Canon.Kontsevich
