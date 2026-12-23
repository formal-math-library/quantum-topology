/-
A path of curves of commuting pairs in SU(2), from one slope to two others.
-/
import Canon.Lemmas.Walker.Sweep.Side
import Canon.Lemmas.Walker.Sweep.SmoothSlide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bending a slope into a corner

Let `e` be `1` or `-1`.  For `0 ≤ s ≤ 1` the pairs `(bendBy δ e s A, (bendBy δ (-e) s A)⁻¹)`, with
`A` in `SU(2)`, form a curve of commuting pairs up to conjugation.  For `s = 0` it is the curve of
the pairs `(A, A⁻¹)`.  In terms of the angles of the two elements this is a diagonal of a square.
It is bent towards two sides of the square: for `s = 1` the pair is `(A', e)` if `Re (e A) ≥ 1 / 2`
and `(-e, A'⁻¹)` if `Re (e A) ≤ -1 / 2`, where `A'` arises from `A` by sliding, and for all other
`A` it is close to the corner `(-e, e)` if `δ` is small.

## Main definition

* `ComparisonTheorems.Walker.Sweep.bendBy δ e s A`

## Main results

* `ComparisonTheorems.Walker.Sweep.isCommutingPair_bendBy`
* `ComparisonTheorems.Walker.Sweep.exists_contDiff_bendBy`
-/

open Matrix SU2Rep
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {δ e s c t : ℝ} {A B : specialUnitaryGroup (Fin 2) ℂ}

/-- A smooth function that is `1` up to `-1 / 2` and `1 - δ` from `1 / 2` on. -/
def bend (δ c : ℝ) : ℝ :=
  1 - δ * Real.smoothTransition (c + 1 / 2)

/-- The function is smooth. -/
theorem contDiff_bend (δ : ℝ) : ContDiff ℝ ∞ (bend δ) :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)))

/-- The function decreases. -/
theorem antitone_bend (hδ : 0 ≤ δ) : Antitone (bend δ) := fun _ _ h =>
  sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by gcongr)) hδ) 1

/-- The function is at most `1`. -/
theorem bend_le_one (hδ : 0 ≤ δ) (c : ℝ) : bend δ c ≤ 1 := by
  have := mul_nonneg hδ (Real.smoothTransition.nonneg (c + 1 / 2))
  unfold bend
  linarith

/-- The function is at least `1 - δ`. -/
theorem one_sub_le_bend (hδ : 0 ≤ δ) (c : ℝ) : 1 - δ ≤ bend δ c := by
  have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (c + 1 / 2)) hδ
  unfold bend
  linarith

/-- The function is not negative. -/
theorem bend_nonneg (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (c : ℝ) : 0 ≤ bend δ c :=
  (sub_nonneg.2 hδ').trans (one_sub_le_bend hδ c)

/-- The values of the function up to `-1 / 2`. -/
theorem bend_of_le (h : c ≤ -1 / 2) : bend δ c = 1 := by
  rw [bend, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- The values of the function from `1 / 2` on. -/
theorem bend_of_ge (h : 1 / 2 ≤ c) : bend δ c = 1 - δ := by
  rw [bend, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The function is less than `1` beyond `-1 / 2`. -/
theorem bend_lt_one (hδ : 0 < δ) (h : -1 / 2 < c) : bend δ c < 1 := by
  have := mul_pos hδ (Real.smoothTransition.pos_of_pos (show 0 < c + 1 / 2 by linarith))
  unfold bend
  linarith

/-- How far an element `A` with `c = Re (e A)` slides towards `-e` until time `s`. -/
def bendTime (δ s c : ℝ) : ℝ :=
  Real.smoothTransition s * bend δ c

/-- This is not negative. -/
theorem bendTime_nonneg (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (s c : ℝ) : 0 ≤ bendTime δ s c :=
  mul_nonneg (Real.smoothTransition.nonneg s) (bend_nonneg hδ hδ' c)

/-- This is at most `1`. -/
theorem bendTime_le_one (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (s c : ℝ) : bendTime δ s c ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one s) (bend_nonneg hδ hδ' c) (bend_le_one hδ c)

/-- This is less than `1` beyond `-1 / 2`. -/
theorem bendTime_lt_one (hδ : 0 < δ) (hδ' : δ ≤ 1) (s : ℝ) (h : -1 / 2 < c) : bendTime δ s c < 1 :=
  mul_lt_one_of_nonneg_of_lt_one_right (Real.smoothTransition.le_one s) (bend_nonneg hδ.le hδ' c)
    (bend_lt_one hδ h)

/-- At time `1`. -/
@[simp] theorem bendTime_one (δ c : ℝ) : bendTime δ 1 c = bend δ c := by
  rw [bendTime, Real.smoothTransition.one, one_mul]

/-- The element `A` at time `s`. -/
def bendBy (δ e s : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : specialUnitaryGroup (Fin 2) ℂ :=
  slide (-(e * bendTime δ s (e * halfTrace A))) A

/-- At time `0` nothing has moved. -/
@[simp] theorem bendBy_zero (δ e : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : bendBy δ e 0 A = A := by
  simp [bendBy, bendTime]

/-- Bending commutes with conjugation. -/
theorem bendBy_conj (δ e s : ℝ) (B A : specialUnitaryGroup (Fin 2) ℂ) :
    bendBy δ e s (B * A * B⁻¹) = B * bendBy δ e s A * B⁻¹ := by
  rw [bendBy, halfTrace_conj, slide_conj, bendBy]

/-- What commutes with `bendBy δ e s A` commutes with `A` if `Re (e A) > -1 / 2`. -/
theorem commute_of_commute_bendBy (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    (h : -1 / 2 < e * halfTrace A) (hB : Commute B (bendBy δ e s A)) : Commute B A := by
  refine commute_of_commute_slide ?_ hB
  rw [abs_neg, abs_mul, he, one_mul, abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  exact bendTime_lt_one hδ hδ' s h

/-- **The pairs are commuting pairs** with the centraliser of `A`. -/
theorem isCommutingPair_bendBy (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) :
    IsCommutingPair (bendBy δ e s) fun A => (bendBy δ (-e) s A)⁻¹ where
  commute A := (commute_slide (commute_slide (Commute.refl A) _).symm _).inv_right
  fst_conj B A := bendBy_conj δ e s B A
  snd_conj B A := by
    rw [bendBy_conj]
    group
  commute_of A B h₁ h₂ := by
    rcases lt_or_ge (-1 / 2) (e * halfTrace A) with h | h
    · exact commute_of_commute_bendBy hδ hδ' he h h₁
    · exact commute_of_commute_bendBy hδ hδ' (by rwa [abs_neg]) (by linarith)
        (Commute.inv_right_iff.1 h₂)

/-- **Bending is smooth** in the time and the matrix entries. -/
theorem exists_contDiff_bendBy (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) :
    ∃ F : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ s (A : specialUnitaryGroup (Fin 2) ℂ),
        F (s, fun p q => A.1 p q) = fun p q => (bendBy δ e s A).1 p q := by
  have he2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  obtain ⟨F, hF, h⟩ := exists_contDiff_slide (E := ℝ × (Fin 2 → Fin 2 → ℂ))
    (T := fun z => -(e * bendTime δ z.1 (e * (z.2 0 0).re))) (e := Prod.snd)
    (contDiff_const.mul ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_bend δ).comp (contDiff_const.mul (Complex.reCLM.contDiff.comp
        (contDiff_pi.1 (contDiff_pi.1 contDiff_snd 0) 0)))))).neg
    contDiff_snd fun z hz h0 => by
      have h1 : e * (z.2 0 0).re = bendTime δ z.1 (e * (z.2 0 0).re) := by
        conv_lhs => rw [h0]
        rw [← Complex.ofReal_neg, Complex.ofReal_re, neg_neg, ← mul_assoc, he2, one_mul]
      have h2 := bendTime_nonneg hδ.le hδ' z.1 (e * (z.2 0 0).re)
      have h3 := bendTime_lt_one hδ hδ' z.1 (c := e * (z.2 0 0).re) (by linarith)
      rw [neg_sq, mul_pow, sq e, he2, one_mul] at hz
      nlinarith
  exact ⟨F, hF, fun s A => h (s, _) A rfl⟩

/-! ### The end of the path -/

/-- At time `1`, for `Re (e A) ≥ 1 / 2`. -/
theorem bendBy_one_of_ge (h : 1 / 2 ≤ e * halfTrace A) :
    bendBy δ e 1 A = slide (-(e * (1 - δ))) A := by
  rw [bendBy, bendTime_one, bend_of_ge h]

/-- At time `1`, for `Re (e A) ≤ -1 / 2`. -/
theorem bendBy_one_of_le (h : e * halfTrace A ≤ -1 / 2) : bendBy δ e 1 A = slide (-e) A := by
  rw [bendBy, bendTime_one, bend_of_le h, mul_one]

end ComparisonTheorems.Walker.Sweep
