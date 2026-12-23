/-
The floor which separates the two bands of the smoothing of the corner model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapModel

/-!
# The separating floor of the third cell

The cell of the third move which undoes the swap of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapModel`) is the slab between the floor
`Skein.KCF.unswapSep` and the ceiling `Skein.KCF.unswapCeilThree`.  The floor is built from two
weights, `Skein.KCF.unswapWest` and `Skein.KCF.unswapSouth`.  This file contains the values of
the two weights and of the floor on the regions of the plane over which the pieces of the two
bands of the smoothing pass, and the facts on the floor and on the ceiling which make the slab
a cell.

## Main statements

* `Skein.KCF.unswapWest_eq_one`, `Skein.KCF.unswapWest_of_le_fst`,
  `Skein.KCF.unswapWest_of_sub_le`, `Skein.KCF.unswapSouth_of_snd_le`,
  `Skein.KCF.unswapSouth_of_le_sub`, `Skein.KCF.unswapSouth_of_snd_mem`,
  `Skein.KCF.unswapSouth_of_sub_le`: the regions of the plane on which the two weights of the
  floor are `1` or `0`.
* `Skein.KCF.unswapSep_of_west`, `Skein.KCF.unswapSep_of_west_of_south`,
  `Skein.KCF.unswapSep_le_of_south`, `Skein.KCF.le_unswapSep_of_west`: the floor in terms of
  the two weights.
* `Skein.KCF.unswapSep_mem`, `Skein.KCF.unswapSep_lt_unswapCeilThree`,
  `Skein.KCF.unswapCeilThree_le`, `Skein.KCF.unswapSep_add_unswapCeilThree`: the floor lies
  below the ceiling, both between the heights `-1/10` and `13/5`, and the plane `z = 0` is
  half-way between them over the two ends of the cell.
* `Skein.KCF.lt_unswapCeilThree`: the ceiling is above everything which is above the floor and
  not above the plane `z = 0`.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam
open Skein.DiscArc (plateau contDiff_plateau plateau_nonneg plateau_le_one plateau_of_le
  plateau_of_ge plateau_of_mem)

noncomputable section

namespace Skein.KCF

/-! ### The two weights -/

/-- The first weight `unswapWest` of the separating floor is non-negative. -/
theorem unswapWest_nonneg (q : ℝ × ℝ) : 0 ≤ unswapWest q :=
  mul_nonneg (by linarith [step_le_one (1 / 100) (1 / 20) (q.1 + 14 / 5)]) (step_nonneg _ _ _)

/-- The first weight `unswapWest` of the separating floor is at most `1`. -/
theorem unswapWest_le_one (q : ℝ × ℝ) : unswapWest q ≤ 1 :=
  mul_le_one₀ (by linarith [step_nonneg (1 / 100) (1 / 20) (q.1 + 14 / 5)]) (step_nonneg _ _ _)
    (step_le_one _ _ _)

/-- The second weight `unswapSouth` of the separating floor is non-negative. -/
theorem unswapSouth_nonneg (q : ℝ × ℝ) : 0 ≤ unswapSouth q := by
  have h1 := step_nonneg (1 / 10) (4 / 25) (q.2 + 14 / 5)
  have h2 := step_le_one (1 / 10) (4 / 25) (q.2 + 14 / 5)
  have h3 := step_nonneg (-(1 / 2)) (-(1 / 20)) (q.2 - q.1)
  have h4 := step_le_one (-(1 / 2)) (-(1 / 20)) (q.2 - q.1)
  exact mul_nonneg (step_nonneg _ _ _) (by nlinarith)

/-- The second weight `unswapSouth` of the separating floor is at most `1`. -/
theorem unswapSouth_le_one (q : ℝ × ℝ) : unswapSouth q ≤ 1 := by
  have h1 := step_nonneg (1 / 10) (4 / 25) (q.2 + 14 / 5)
  have h2 := step_le_one (1 / 10) (4 / 25) (q.2 + 14 / 5)
  have h3 := step_nonneg (-(1 / 2)) (-(1 / 20)) (q.2 - q.1)
  have h4 := step_le_one (-(1 / 2)) (-(1 / 20)) (q.2 - q.1)
  exact mul_le_one₀ (step_le_one _ _ _) (by nlinarith) (by nlinarith)

/-- The first weight is `1` west of the corner and north-west of the diagonal through it. -/
theorem unswapWest_eq_one {q : ℝ × ℝ} (h1 : q.1 ≤ -(279 / 100)) (h2 : 1 / 160 ≤ q.2 - q.1) :
    unswapWest q = 1 := by
  rw [unswapWest, step_of_le (by norm_num) (by linarith), step_of_ge (by norm_num) h2]
  ring

/-- The first weight vanishes east of the line `x = -11/4`. -/
theorem unswapWest_of_le_fst {q : ℝ × ℝ} (h : -(11 / 4) ≤ q.1) : unswapWest q = 0 := by
  rw [unswapWest, step_of_ge (by norm_num) (by linarith)]
  ring

/-- The first weight vanishes south-east of the diagonal through the corner. -/
theorem unswapWest_of_sub_le {q : ℝ × ℝ} (h : q.2 - q.1 ≤ -(1 / 160)) : unswapWest q = 0 := by
  rw [unswapWest, step_of_le (a := -(1 / 160)) (by norm_num) h, mul_zero]

/-- The second weight vanishes south of the line `y = -279/100`. -/
theorem unswapSouth_of_snd_le {q : ℝ × ℝ} (h : q.2 ≤ -(279 / 100)) : unswapSouth q = 0 := by
  rw [unswapSouth, step_of_le (a := 1 / 100) (by norm_num) (by linarith), zero_mul]

/-- The second weight vanishes north of the line `y = -66/25`, away from the south-east. -/
theorem unswapSouth_of_le_sub {q : ℝ × ℝ} (h1 : -(66 / 25) ≤ q.2) (h2 : -(1 / 20) ≤ q.2 - q.1) :
    unswapSouth q = 0 := by
  rw [unswapSouth, step_of_ge (a := 1 / 10) (by norm_num) (by linarith),
    step_of_ge (a := -(1 / 2)) (by norm_num) h2]
  ring

/-- The second weight is `1` on the band `-273/100 ≤ y ≤ -27/10`. -/
theorem unswapSouth_of_snd_mem {q : ℝ × ℝ} (h1 : -(273 / 100) ≤ q.2) (h2 : q.2 ≤ -(27 / 10)) :
    unswapSouth q = 1 := by
  rw [unswapSouth, step_of_ge (a := 1 / 100) (by norm_num) (by linarith),
    step_of_le (a := 1 / 10) (by norm_num) (by linarith)]
  ring

/-- The second weight is `1` north of the line `y = -273/100`, in the south-east. -/
theorem unswapSouth_of_sub_le {q : ℝ × ℝ} (h1 : -(273 / 100) ≤ q.2) (h2 : q.2 - q.1 ≤ -(1 / 2)) :
    unswapSouth q = 1 := by
  rw [unswapSouth, step_of_ge (a := 1 / 100) (by norm_num) (by linarith),
    step_of_le (a := -(1 / 2)) (by norm_num) h2]
  ring

/-! ### The values of the floor -/

/-- Where the first weight is `1`, the floor `unswapSep` of the cell of the third move equals
`-1/10`. -/
theorem unswapSep_of_west {q : ℝ × ℝ} (h : unswapWest q = 1) : unswapSep q = -(1 / 10) := by
  rw [unswapSep, h]
  ring

/-- Where both weights vanish, the floor `unswapSep` of the cell of the third move is `1/100`. -/
theorem unswapSep_of_west_of_south {q : ℝ × ℝ} (h : unswapWest q = 0) (h' : unswapSouth q = 0) :
    unswapSep q = 1 / 100 := by
  rw [unswapSep, h, h']
  ring

/-- Where the second weight is `1`, the floor `unswapSep` of the cell of the third move is at most
`-57/2000`. -/
theorem unswapSep_le_of_south {q : ℝ × ℝ} (h : unswapSouth q = 1) :
    unswapSep q ≤ -(57 / 2000) := by
  have := unswapWest_nonneg q
  rw [unswapSep, h]
  linarith

/-- Where the first weight vanishes, the floor `unswapSep` of the cell of the third move is at least
`-57/2000`. -/
theorem le_unswapSep_of_west {q : ℝ × ℝ} (h : unswapWest q = 0) : -(57 / 2000) ≤ unswapSep q := by
  have := unswapSouth_le_one q
  rw [unswapSep, h]
  linarith

/-- The floor of the cell of the third move takes its values between `-1/10` and `1/100`. -/
theorem unswapSep_mem (q : ℝ × ℝ) : -(1 / 10) ≤ unswapSep q ∧ unswapSep q ≤ 1 / 100 := by
  have h1 := unswapWest_nonneg q
  have h2 := unswapWest_le_one q
  have h3 := unswapSouth_nonneg q
  have h4 := unswapSouth_le_one q
  rw [unswapSep]
  constructor <;> nlinarith

/-- The floor `unswapSep` of the cell of the third move is smooth. -/
theorem contDiff_unswapSep : ContDiff ℝ ∞ unswapSep := by
  have h1 := contDiff_step (1 / 100) (1 / 20)
  have h2 := contDiff_step (-(1 / 160)) (1 / 160)
  have h3 := contDiff_step (1 / 100) (7 / 100)
  have h4 := contDiff_step (1 / 10) (4 / 25)
  have h5 := contDiff_step (-(1 / 2)) (-(1 / 20))
  unfold unswapSep unswapWest unswapSouth
  fun_prop

/-! ### The ceiling -/

/-- The ceiling `unswapCeilThree` of the cell of the third move is smooth. -/
theorem contDiff_unswapCeilThree : ContDiff ℝ ∞ unswapCeilThree := by
  have h1 := contDiff_unswapSep
  have h2 := contDiff_unswapArch
  have h3 := contDiff_plateau (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2)
  unfold unswapCeilThree
  fun_prop

/-- The profile `unswapArch` of the arch is non-negative. -/
theorem unswapArch_nonneg (x : ℝ) : 0 ≤ unswapArch x := plateau_nonneg _ _ _ _ _

/-- The profile `unswapArch` of the arch is at most `1`. -/
theorem unswapArch_le_one (x : ℝ) : unswapArch x ≤ 1 := plateau_le_one _ _ _ _ _

/-- The profile `unswapArch` of the arch is `1` at the points with `|x| ≤ 14/5`. -/
theorem unswapArch_of_abs_le {x : ℝ} (h : |x| ≤ 14 / 5) : unswapArch x = 1 :=
  plateau_of_mem (by norm_num) (by norm_num) (abs_le.1 h).1 (abs_le.1 h).2

/-- The profile `unswapArch` of the arch is `0` at the points with `29/10 ≤ |x|`. -/
theorem unswapArch_of_le_abs {x : ℝ} (h : 29 / 10 ≤ |x|) : unswapArch x = 0 := by
  rcases le_abs.1 h with h | h
  · exact plateau_of_ge (by norm_num) h
  · exact plateau_of_le (by norm_num) (by linarith)

/-- The ceiling of the cell of the third move is above everything which is above its floor and
not above the plane `z = 0`. -/
theorem lt_unswapCeilThree {q : ℝ × ℝ} {z : ℝ} (h : unswapSep q < z) (hz : z ≤ 0) :
    z < unswapCeilThree q := by
  have h1 := unswapArch_nonneg q.1
  have h2 := plateau_le_one (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) q.2
  rw [unswapCeilThree]
  linarith

/-- The ceiling of the cell of the third move is at most `13/5`. -/
theorem unswapCeilThree_le (q : ℝ × ℝ) : unswapCeilThree q ≤ 13 / 5 := by
  have h1 := unswapArch_le_one q.1
  have h2 := plateau_nonneg (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) q.2
  have h3 := (unswapSep_mem q).1
  rw [unswapCeilThree]
  linarith

/-- Over the two ends of the cell of the third move the plane `z = 0` is half-way between the
floor and the ceiling. -/
theorem unswapSep_add_unswapCeilThree {q : ℝ × ℝ} (h1 : 29 / 10 ≤ |q.1|) (h2 : |q.2| ≤ 3 / 8) :
    unswapSep q + unswapCeilThree q = 0 := by
  rw [unswapCeilThree, unswapArch_of_le_abs h1,
    plateau_of_mem (by norm_num) (by norm_num) (abs_le.1 h2).1 (abs_le.1 h2).2]
  ring

/-- The floor over the western end of the square, away from the corner. -/
theorem unswapSep_of_le_fst {q : ℝ × ℝ} (h1 : q.1 ≤ -(14 / 5)) (h2 : -(1 / 2) ≤ q.2) :
    unswapSep q = -(1 / 10) :=
  unswapSep_of_west (unswapWest_eq_one (by linarith) (by linarith))

/-- The floor over the eastern end of the square. -/
theorem unswapSep_le_of_le_fst {q : ℝ × ℝ} (h1 : 14 / 5 ≤ q.1) (h2 : |q.2| ≤ 1) :
    unswapSep q ≤ -(57 / 2000) :=
  unswapSep_le_of_south
    (unswapSouth_of_sub_le (by linarith [(abs_le.1 h2).1]) (by linarith [(abs_le.1 h2).2]))

/-- **The floor of the cell of the third move lies below its ceiling.** -/
theorem unswapSep_lt_unswapCeilThree (q : ℝ × ℝ) : unswapSep q < unswapCeilThree q := by
  have h1 := unswapArch_nonneg q.1
  have h2 := plateau_le_one (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) q.2
  have h3 := unswapSep_mem q
  by_cases hy : |q.2| ≤ 1 / 2
  · rcases le_total q.1 (-(14 / 5)) with hx | hx
    · have := unswapSep_of_le_fst hx (abs_le.1 hy).1
      rw [unswapCeilThree]
      linarith
    rcases le_total (14 / 5) q.1 with hx' | hx'
    · have := unswapSep_le_of_le_fst hx' (hy.trans (by norm_num))
      rw [unswapCeilThree]
      linarith
    · rw [unswapCeilThree, unswapArch_of_abs_le (abs_le.2 ⟨hx, hx'⟩)]
      linarith [h3.2]
  · have hp : plateau (-(1 / 2)) (-(3 / 8)) (3 / 8) (1 / 2) q.2 = 0 := by
      rcases le_abs.1 (not_le.1 hy).le with h | h
      · exact plateau_of_ge (by norm_num) h
      · exact plateau_of_le (by norm_num) (by linarith)
    rw [unswapCeilThree, hp]
    linarith [h3.2]

end Skein.KCF
