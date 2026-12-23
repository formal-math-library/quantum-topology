import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Smooth cut-off functions

The product of a rising and a falling smooth transition is supported in an interval `[a, b]` and is
one on an interval `[a', b']` inside it.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon

variable {a a' b' b x : ℝ}

/-- A smooth cut-off, one on `[a', b']` and zero outside `(a, b)`. -/
def smoothCutOff (a a' b' b x : ℝ) : ℝ :=
  smoothTransition ((x - a) / (a' - a)) * smoothTransition ((b - x) / (b - b'))

/-- The cut-off is smooth. -/
lemma contDiff_smoothCutOff : ContDiff ℝ ∞ (smoothCutOff a a' b' b) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

/-- The cut-off vanishes left of its outer interval. -/
lemma smoothCutOff_eq_zero_of_le (ha : a < a') (h : x ≤ a) : smoothCutOff a a' b' b x = 0 := by
  rw [smoothCutOff, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 ha).le), zero_mul]

/-- The cut-off vanishes right of its outer interval. -/
lemma smoothCutOff_eq_zero_of_ge (hb : b' < b) (h : b ≤ x) : smoothCutOff a a' b' b x = 0 := by
  rw [smoothCutOff, smoothTransition.zero_of_nonpos (x := (b - x) / (b - b'))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hb).le), mul_zero]

/-- The cut-off vanishes outside its outer interval. -/
lemma smoothCutOff_eq_zero (ha : a < a') (hb : b' < b) (h : x ≤ a ∨ b ≤ x) :
    smoothCutOff a a' b' b x = 0 :=
  h.elim (smoothCutOff_eq_zero_of_le ha) (smoothCutOff_eq_zero_of_ge hb)

/-- The cut-off is one on its inner interval. -/
lemma smoothCutOff_eq_one (ha : a < a') (hb : b' < b) (h : x ∈ Icc a' b') :
    smoothCutOff a a' b' b x = 1 := by
  rw [smoothCutOff,
    smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 ha)).2 (by linarith [h.1])),
    smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hb)).2 (by linarith [h.2])), one_mul]

/-- The cut-off is positive inside its outer interval. -/
lemma smoothCutOff_pos (ha : a < a') (hb : b' < b) (h : x ∈ Ioo a b) :
    0 < smoothCutOff a a' b' b x :=
  mul_pos (smoothTransition.pos_of_pos (div_pos (sub_pos.2 h.1) (sub_pos.2 ha)))
    (smoothTransition.pos_of_pos (div_pos (sub_pos.2 h.2) (sub_pos.2 hb)))

/-- The cut-off is nowhere negative. -/
lemma smoothCutOff_nonneg : 0 ≤ smoothCutOff a a' b' b x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

end Canon
