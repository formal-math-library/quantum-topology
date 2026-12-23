/-
Paths of the half-plane with linked end points on the boundary line meet.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.Punctured.Planar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Linked end points on the boundary line

Two paths in the half-plane whose end points lie on the boundary line and alternate there meet.

## Main results

* `MixedLemmas.Skein.exists_eq_of_alternating`: the paths meet.
-/

open Set _root_.Skein _root_.Skein.Punctured

noncomputable section

namespace MixedLemmas.Skein

/-- An injective continuous map of the half-plane into the unit square which carries the boundary
line into the left side. -/
def toSquare (x : EuclideanHalfSpace 2) : ℝ × ℝ :=
  (x.1 0 / (1 + x.1 0), 1 / 2 + Real.arctan (x.1 1) / Real.pi)

/-- The map to the unit square is injective. -/
theorem injective_toSquare : Function.Injective toSquare := by
  intro x y h
  have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := congrArg Prod.fst h
  have h1 : 1 / 2 + Real.arctan (x.1 1) / Real.pi = 1 / 2 + Real.arctan (y.1 1) / Real.pi :=
    congrArg Prod.snd h
  have hx : 0 ≤ x.1 0 := x.2
  have hy : 0 ≤ y.1 0 := y.2
  rw [div_eq_div_iff (by linarith) (by linarith)] at h0
  have e1 : x.1 1 = y.1 1 :=
    Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 (add_left_cancel h1))
  apply Subtype.ext
  ext i
  fin_cases i
  · show x.1 0 = y.1 0
    linarith
  · exact e1

/-- The map to the unit square is continuous. -/
theorem continuous_toSquare : Continuous toSquare := by
  have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 := by fun_prop
  have h1 : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 := by fun_prop
  refine (h0.div (continuous_const.add h0) fun x => ?_).prodMk
    (continuous_const.add ((Real.continuous_arctan.comp h1).div_const _))
  have hx : 0 ≤ x.1 0 := x.2
  exact (show (0 : ℝ) < 1 + x.1 0 by linarith).ne'

/-- The second coordinate in the unit square lies strictly between `0` and `1`. -/
theorem toSquare_snd_mem (x : EuclideanHalfSpace 2) : (toSquare x).2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (x.1 1)
  have h2 := Real.arctan_lt_pi_div_two (x.1 1)
  have hpi := Real.pi_pos
  constructor
  · have h3 : -(1 / 2) < Real.arctan (x.1 1) / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    show 0 < 1 / 2 + Real.arctan (x.1 1) / Real.pi
    linarith
  · have h3 : Real.arctan (x.1 1) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    show 1 / 2 + Real.arctan (x.1 1) / Real.pi < 1
    linarith

/-- The map to the unit square takes values there. -/
theorem toSquare_mem (x : EuclideanHalfSpace 2) : toSquare x ∈ Icc (0 : ℝ × ℝ) 1 := by
  have hx : 0 ≤ x.1 0 := x.2
  have h := toSquare_snd_mem x
  refine ⟨⟨div_nonneg hx (by linarith), h.1.le⟩, ⟨?_, h.2.le⟩⟩
  show x.1 0 / (1 + x.1 0) ≤ 1
  rw [div_le_one (by linarith)]
  linarith

/-- On the boundary line the map to the unit square runs along the left side. -/
theorem toSquare_eq_perimPoint {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) :
    toSquare x = perimPoint (4 - (toSquare x).2) := by
  have h := toSquare_snd_mem x
  rw [perimPoint_left ⟨h.1.le, h.2.le⟩]
  refine Prod.ext ?_ rfl
  show x.1 0 / (1 + x.1 0) = 0
  rw [hx, zero_div]

/-- The second coordinate in the unit square grows with the second coordinate. -/
theorem toSquare_snd_lt {x y : EuclideanHalfSpace 2} (h : x.1 1 < y.1 1) :
    (toSquare x).2 < (toSquare y).2 := by
  show 1 / 2 + Real.arctan (x.1 1) / Real.pi < 1 / 2 + Real.arctan (y.1 1) / Real.pi
  have h1 := div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos
  linarith

/-- **Alternating end points.**  Two paths of the half-plane whose end points lie on the boundary
line and alternate there have a common point. -/
theorem exists_eq_of_alternating {P Q : ℝ → EuclideanHalfSpace 2} (hP : ContinuousOn P (Icc 0 1))
    (hQ : ContinuousOn Q (Icc 0 1)) (hP0 : (P 0).1 0 = 0) (hP1 : (P 1).1 0 = 0)
    (hQ0 : (Q 0).1 0 = 0) (hQ1 : (Q 1).1 0 = 0) (h1 : (Q 1).1 1 < (P 1).1 1)
    (h2 : (P 1).1 1 < (Q 0).1 1) (h3 : (Q 0).1 1 < (P 0).1 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, P t = Q t' := by
  have e1 := toSquare_snd_lt h1
  have e2 := toSquare_snd_lt h2
  have e3 := toSquare_snd_lt h3
  have e4 := (toSquare_snd_mem (P 0)).2
  have e5 := (toSquare_snd_mem (Q 1)).1
  obtain ⟨t, ht, t', ht', e⟩ := exists_eq_of_linked (P := toSquare ∘ P) (Q := toSquare ∘ Q)
    (continuous_toSquare.comp_continuousOn hP) (continuous_toSquare.comp_continuousOn hQ)
    (fun t _ => toSquare_mem _) (fun t _ => toSquare_mem _) (toSquare_eq_perimPoint hP0)
    (toSquare_eq_perimPoint hP1) (toSquare_eq_perimPoint hQ0) (toSquare_eq_perimPoint hQ1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨t, ht, t', ht', injective_toSquare e⟩

end MixedLemmas.Skein
