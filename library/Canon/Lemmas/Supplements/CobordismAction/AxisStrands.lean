import Canon.Lemmas.Supplements.CobordismAction.GapDatum
import Canon.Lemmas.Supplements.CobordismAction.StrandBall
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Strands at rest and strands with a bead

A strand of a standard cell on the axis of a bordism of revolution rests at the height of one of its
intervals, or climbs on a short part of the axis from the one side of a bead to the other.

## Main definitions

* `Supplements.AxisStrand.resting`: a strand at rest.
* `Supplements.AxisStrand.beaded`: a strand with a bead.
-/

open scoped ContDiff

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ}

namespace AxisStrand

/-- A strand at rest over an interval of the last direction. -/
def resting (v : GapStrand len) : AxisStrand len ∅ where
  fst := v.1.1
  snd := v.1.2
  fst_lt := v.1.1.2
  snd_lt := v.1.2.2
  height _ := 4 * ((v.2 : ℕ) : ℝ) - 2
  smooth := contDiff_const
  nonneg t := (deriv_const t _).ge
  mem _ := by
    have h : ((v.2 : ℕ) : ℝ) ≤ len 2 := by exact_mod_cast v.2.is_le
    have h' : (0 : ℝ) ≤ (v.2 : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith
  rest _ _ := ⟨v.2, by linarith, by linarith⟩
  deriv_eq_zero t _ := deriv_const t _

/-- The places of the axis at which a strand passes a bead. -/
def beadInterval : Set ℝ := Set.Ioo (11 / 10) (5 / 4)

/-- The way of a strand past a bead. -/
def beadStep (t : ℝ) : ℝ := Real.smoothTransition (20 / 3 * (t - 11 / 10))

/-- The way past a bead is smooth. -/
theorem contDiff_beadStep : ContDiff ℝ ∞ beadStep :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Before the bead the strand rests. -/
theorem beadStep_of_le {t : ℝ} (ht : t ≤ 11 / 10) : beadStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Behind the bead the strand rests. -/
theorem beadStep_of_ge {t : ℝ} (ht : 5 / 4 ≤ t) : beadStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- At the bead the strand climbs. -/
theorem deriv_beadStep_pos {t : ℝ} (ht : t ∈ beadInterval) : 0 < deriv beadStep t := by
  obtain ⟨d, hd, h⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition
    (x := 20 / 3 * (t - 11 / 10)) (by linarith [ht.1]) (by linarith [ht.2])
  have h' : HasDerivAt beadStep (d * (20 / 3 * 1)) t :=
    h.comp t (((hasDerivAt_id t).sub_const _).const_mul _)
  rw [h'.deriv]
  positivity

/-- The strand rests away from the bead. -/
theorem deriv_beadStep_eq_zero {t : ℝ} (ht : t ∉ beadInterval) : deriv beadStep t = 0 := by
  have h₀ : ∀ t, 0 ≤ beadStep t := fun _ => Real.smoothTransition.nonneg _
  have h₁ : ∀ t, beadStep t ≤ 1 := fun _ => Real.smoothTransition.le_one _
  rcases le_or_gt t (11 / 10) with h | h
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun x => (beadStep_of_le h).trans_le (h₀ x))
  · have h' : 5 / 4 ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
    exact IsLocalMax.deriv_eq_zero (.of_forall fun x => (h₁ x).trans_eq (beadStep_of_ge h').symm)

/-- A strand that climbs past a bead. -/
def beaded (e : GapBead len) : AxisStrand len beadInterval where
  fst := e.1.1
  snd := e.1.2
  fst_lt := e.1.1.2
  snd_lt := e.1.2.2
  height t := 4 * ((e.2 : ℕ) : ℝ) - 2 + 4 * beadStep t
  smooth := contDiff_const.add (contDiff_const.mul contDiff_beadStep)
  nonneg t := by
    rw [deriv_const_add, deriv_const_mul_field]
    by_cases ht : t ∈ beadInterval
    · exact (mul_pos four_pos (deriv_beadStep_pos ht)).le
    · rw [deriv_beadStep_eq_zero ht, mul_zero]
  mem t := by
    have h : ((e.2 : ℕ) : ℝ) + 1 ≤ len 2 := by exact_mod_cast e.2.2
    have h' : (0 : ℝ) ≤ (e.2 : ℕ) := Nat.cast_nonneg _
    have h₀ : 0 ≤ beadStep t := Real.smoothTransition.nonneg _
    have h₁ : beadStep t ≤ 1 := Real.smoothTransition.le_one _
    constructor <;> linarith
  rest t h := by
    rw [deriv_const_add, deriv_const_mul_field] at h
    have ht : t ∉ beadInterval := fun ht => (mul_pos four_pos (deriv_beadStep_pos ht)).ne' h
    rcases le_or_gt t (11 / 10) with h | h
    · rw [beadStep_of_le h]
      refine ⟨e.2.castSucc, ?_, ?_⟩ <;> rw [Fin.val_castSucc] <;> linarith
    · rw [beadStep_of_ge (not_lt.1 fun h' => ht ⟨h, h'⟩)]
      refine ⟨e.2.succ, ?_, ?_⟩ <;> rw [Fin.val_succ] <;> push_cast <;> linarith
  deriv_eq_zero t ht := by
    rw [deriv_const_add, deriv_const_mul_field, deriv_beadStep_eq_zero ht, mul_zero]

end AxisStrand

end Supplements
