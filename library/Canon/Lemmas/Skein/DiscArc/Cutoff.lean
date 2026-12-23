/-
Cut-off functions and the path of chords for the isotopy of arcs of the disc.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cut-off functions and the path of chords

The isotopy between two arcs of the disc is steered by a few smooth functions of the parameter
`t ∈ [0, 1]` of the arcs, which depend on a scale `δ` with `0 < δ` and `8 δ < 1`.

## Main definitions

* `Skein.DiscArc.plateau a b c d`: a smooth function with values in `[0, 1]`, equal to `0`
  outside `(a, d)` and to `1` on `[b, c]`.
* `Skein.DiscArc.tiltCut δ`, `Skein.DiscArc.frameCut δ`: the plateaux on `[2 δ, 1 - 2 δ]` and on
  `[4 δ, 1 - 4 δ]`.
* `Skein.DiscArc.sideStep δ`: a smooth step from `0` on `(-∞, 4 δ]` to `1` on `[1 - 4 δ, ∞)`.
* `Skein.DiscArc.clampCore δ`: a smooth map of the line into `[δ / 2, 1 - δ / 2]` which is the
  identity on `[δ, 1 - δ]`.
* `Skein.DiscArc.pathFst δ η l`, `Skein.DiscArc.pathSnd δ η l`: the two ends of a chord of the
  parameter interval, moving with `l ∈ [0, 1]` from the short chord `[t - η, t + η]` about `t`
  to a chord that starts at `0` in the first half of the interval and ends at `1` in the second
  half.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.DiscArc

/-! ### Plateaux -/

/-- A smooth plateau: `0` up to `a`, `1` on `[b, c]`, `0` from `d` on. -/
def plateau (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c))

/-- A plateau is smooth. -/
theorem contDiff_plateau (a b c d : ℝ) : ContDiff ℝ ∞ (plateau a b c d) := by
  unfold plateau
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- A plateau is nonnegative. -/
theorem plateau_nonneg (a b c d t : ℝ) : 0 ≤ plateau a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- A plateau is at most `1`. -/
theorem plateau_le_one (a b c d t : ℝ) : plateau a b c d t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- A plateau vanishes up to `a`. -/
theorem plateau_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) : plateau a b c d t = 0 := by
  have h : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [plateau, Real.smoothTransition.zero_of_nonpos h, zero_mul]

/-- A plateau vanishes from `d` on. -/
theorem plateau_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) : plateau a b c d t = 0 := by
  have h : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [plateau, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- A plateau is `1` on `[b, c]`. -/
theorem plateau_of_mem {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (h1 : b ≤ t) (h2 : t ≤ c) :
    plateau a b c d t = 1 := by
  have e1 : 1 ≤ (t - a) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have e2 : 1 ≤ (d - t) / (d - c) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [plateau, Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2,
    mul_one]

/-! ### The cut-off functions of the isotopy -/

/-- The cut-off function of the tilt: `0` outside `(δ, 1 - δ)` and `1` on `[2 δ, 1 - 2 δ]`. -/
def tiltCut (δ : ℝ) : ℝ → ℝ := plateau δ (2 * δ) (1 - 2 * δ) (1 - δ)

/-- The cut-off function of the framing: `0` outside `(3 δ, 1 - 3 δ)` and `1` on
`[4 δ, 1 - 4 δ]`. -/
def frameCut (δ : ℝ) : ℝ → ℝ := plateau (3 * δ) (4 * δ) (1 - 4 * δ) (1 - 3 * δ)

/-- A smooth step from `0` on `(-∞, 4 δ]` to `1` on `[1 - 4 δ, ∞)`. -/
def sideStep (δ t : ℝ) : ℝ := Real.smoothTransition ((t - 4 * δ) / (1 - 8 * δ))

/-- A smooth map of the line into `[δ / 2, 1 - δ / 2]` which is the identity on `[δ, 1 - δ]`. -/
def clampCore (δ t : ℝ) : ℝ := 1 / 2 + (t - 1 / 2) * plateau (δ / 2) δ (1 - δ) (1 - δ / 2) t

variable {δ : ℝ}

theorem contDiff_tiltCut (δ : ℝ) : ContDiff ℝ ∞ (tiltCut δ) := contDiff_plateau _ _ _ _

theorem tiltCut_nonneg (δ t : ℝ) : 0 ≤ tiltCut δ t := plateau_nonneg _ _ _ _ _

theorem tiltCut_le_one (δ t : ℝ) : tiltCut δ t ≤ 1 := plateau_le_one _ _ _ _ _

theorem tiltCut_of_le (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ) : tiltCut δ t = 0 :=
  plateau_of_le (by linarith) ht

theorem tiltCut_of_ge (hδ : 0 < δ) {t : ℝ} (ht : 1 - δ ≤ t) : tiltCut δ t = 0 :=
  plateau_of_ge (by linarith) ht

theorem tiltCut_of_mem (hδ : 0 < δ) {t : ℝ} (h1 : 2 * δ ≤ t) (h2 : t ≤ 1 - 2 * δ) :
    tiltCut δ t = 1 :=
  plateau_of_mem (by linarith) (by linarith) h1 h2

theorem contDiff_frameCut (δ : ℝ) : ContDiff ℝ ∞ (frameCut δ) := contDiff_plateau _ _ _ _

theorem frameCut_nonneg (δ t : ℝ) : 0 ≤ frameCut δ t := plateau_nonneg _ _ _ _ _

theorem frameCut_le_one (δ t : ℝ) : frameCut δ t ≤ 1 := plateau_le_one _ _ _ _ _

theorem frameCut_of_le (hδ : 0 < δ) {t : ℝ} (ht : t ≤ 3 * δ) : frameCut δ t = 0 :=
  plateau_of_le (by linarith) ht

theorem frameCut_of_ge (hδ : 0 < δ) {t : ℝ} (ht : 1 - 3 * δ ≤ t) : frameCut δ t = 0 :=
  plateau_of_ge (by linarith) ht

theorem frameCut_of_mem (hδ : 0 < δ) {t : ℝ} (h1 : 4 * δ ≤ t) (h2 : t ≤ 1 - 4 * δ) :
    frameCut δ t = 1 :=
  plateau_of_mem (by linarith) (by linarith) h1 h2

theorem contDiff_sideStep (δ : ℝ) : ContDiff ℝ ∞ (sideStep δ) := by
  unfold sideStep
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem sideStep_of_le (hδ : 8 * δ < 1) {t : ℝ} (ht : t ≤ 4 * δ) : sideStep δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem sideStep_of_ge (hδ : 8 * δ < 1) {t : ℝ} (ht : 1 - 4 * δ ≤ t) : sideStep δ t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem contDiff_clampCore (δ : ℝ) : ContDiff ℝ ∞ (clampCore δ) := by
  unfold clampCore
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_plateau _ _ _ _))

/-- The clamp is the identity on `[δ, 1 - δ]`. -/
theorem clampCore_of_mem (hδ : 0 < δ) {t : ℝ} (h1 : δ ≤ t) (h2 : t ≤ 1 - δ) :
    clampCore δ t = t := by
  rw [clampCore, plateau_of_mem (by linarith) (by linarith) h1 h2]
  ring

/-- The clamp takes its values in `[δ / 2, 1 - δ / 2]`. -/
theorem clampCore_mem (hδ : 0 < δ) (hδ' : δ < 1) (t : ℝ) :
    clampCore δ t ∈ Icc (δ / 2) (1 - δ / 2) := by
  have h0 := plateau_nonneg (δ / 2) δ (1 - δ) (1 - δ / 2) t
  have h1 := plateau_le_one (δ / 2) δ (1 - δ) (1 - δ / 2) t
  unfold clampCore
  by_cases ha : t ≤ δ / 2
  · rw [plateau_of_le (by linarith) ha]
    constructor <;> linarith
  by_cases hb : 1 - δ / 2 ≤ t
  · rw [plateau_of_ge (by linarith) hb]
    constructor <;> linarith
  rw [not_le] at ha hb
  constructor
  · by_cases hc : t ≤ 1 / 2
    · nlinarith
    · nlinarith
  · by_cases hc : t ≤ 1 / 2
    · nlinarith
    · nlinarith

/-! ### The path of chords -/

/-- The start of the long chord: `0` up to `t = 1 / 2`, then rising to `1 - 6 δ`, reached at
`t = 1 - 4 δ`. -/
def hopfFst (δ t : ℝ) : ℝ :=
  (1 - 6 * δ) * Real.smoothTransition ((t - 1 / 2) / (1 / 2 - 4 * δ))

/-- The end of the long chord: `6 δ` up to `t = 4 δ`, then rising to `1`, reached at
`t = 1 / 2`. -/
def hopfSnd (δ t : ℝ) : ℝ :=
  1 - (1 - 6 * δ) * Real.smoothTransition ((1 / 2 - t) / (1 / 2 - 4 * δ))

/-- The start of the chord at the time `l` of the path of chords. -/
def pathFst (δ η l t : ℝ) : ℝ := (1 - l) * (clampCore δ t - η) + l * hopfFst δ t

/-- The end of the chord at the time `l` of the path of chords. -/
def pathSnd (δ η l t : ℝ) : ℝ := (1 - l) * (clampCore δ t + η) + l * hopfSnd δ t

theorem contDiff_hopfFst (δ : ℝ) : ContDiff ℝ ∞ (hopfFst δ) := by
  unfold hopfFst
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_hopfSnd (δ : ℝ) : ContDiff ℝ ∞ (hopfSnd δ) := by
  unfold hopfSnd
  exact contDiff_const.sub
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_pathFst (δ η : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => pathFst δ η q.1 q.2) := by
  unfold pathFst
  exact ((contDiff_const.sub contDiff_fst).mul
    (((contDiff_clampCore δ).comp contDiff_snd).sub contDiff_const)).add
    (contDiff_fst.mul ((contDiff_hopfFst δ).comp contDiff_snd))

theorem contDiff_pathSnd (δ η : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => pathSnd δ η q.1 q.2) := by
  unfold pathSnd
  exact ((contDiff_const.sub contDiff_fst).mul
    (((contDiff_clampCore δ).comp contDiff_snd).add contDiff_const)).add
    (contDiff_fst.mul ((contDiff_hopfSnd δ).comp contDiff_snd))

theorem hopfFst_mem (hδ' : 8 * δ < 1) (t : ℝ) :
    hopfFst δ t ∈ Icc (0 : ℝ) (1 - 6 * δ) := by
  have h0 := Real.smoothTransition.nonneg ((t - 1 / 2) / (1 / 2 - 4 * δ))
  have h1 := Real.smoothTransition.le_one ((t - 1 / 2) / (1 / 2 - 4 * δ))
  unfold hopfFst
  constructor <;> nlinarith

theorem hopfSnd_mem (hδ' : 8 * δ < 1) (t : ℝ) :
    hopfSnd δ t ∈ Icc (6 * δ) (1 : ℝ) := by
  have h0 := Real.smoothTransition.nonneg ((1 / 2 - t) / (1 / 2 - 4 * δ))
  have h1 := Real.smoothTransition.le_one ((1 / 2 - t) / (1 / 2 - 4 * δ))
  unfold hopfSnd
  constructor <;> nlinarith

theorem hopfFst_of_le (hδ' : 8 * δ < 1) {t : ℝ} (ht : t ≤ 1 / 2) : hopfFst δ t = 0 := by
  have h : (t - 1 / 2) / (1 / 2 - 4 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [hopfFst, Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem hopfFst_of_ge (hδ' : 8 * δ < 1) {t : ℝ} (ht : 1 - 4 * δ ≤ t) :
    hopfFst δ t = 1 - 6 * δ := by
  have h : 1 ≤ (t - 1 / 2) / (1 / 2 - 4 * δ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [hopfFst, Real.smoothTransition.one_of_one_le h, mul_one]

theorem hopfSnd_of_ge (hδ' : 8 * δ < 1) {t : ℝ} (ht : 1 / 2 ≤ t) : hopfSnd δ t = 1 := by
  have h : (1 / 2 - t) / (1 / 2 - 4 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [hopfSnd, Real.smoothTransition.zero_of_nonpos h, mul_zero, sub_zero]

theorem hopfSnd_of_le (hδ' : 8 * δ < 1) {t : ℝ} (ht : t ≤ 4 * δ) : hopfSnd δ t = 6 * δ := by
  have h : 1 ≤ (1 / 2 - t) / (1 / 2 - 4 * δ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [hopfSnd, Real.smoothTransition.one_of_one_le h, mul_one]
  ring

/-- The long chord starts at `0` with a positive end, or ends at `1` with a start before `1`. -/
theorem hopf_cases (hδ : 0 < δ) (hδ' : 8 * δ < 1) (t : ℝ) :
    (hopfFst δ t = 0 ∧ 0 < hopfSnd δ t) ∨ (hopfSnd δ t = 1 ∧ hopfFst δ t < 1) := by
  rcases le_total t (1 / 2) with h | h
  · exact Or.inl ⟨hopfFst_of_le hδ' h, by linarith [(hopfSnd_mem hδ' t).1]⟩
  · exact Or.inr ⟨hopfSnd_of_ge hδ' h, by linarith [(hopfFst_mem hδ' t).2]⟩

/-- The long chord has positive length. -/
theorem hopfFst_lt_hopfSnd (hδ : 0 < δ) (hδ' : 8 * δ < 1) (t : ℝ) : hopfFst δ t < hopfSnd δ t := by
  rcases hopf_cases hδ hδ' t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    exact h2
  · rw [h1]
    exact h2

variable {η l : ℝ}

/-- The chords of the path lie in `[0, 1]` and have positive length. -/
theorem path_mem (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 ≤ pathFst δ η l t ∧ pathFst δ η l t < pathSnd δ η l t ∧ pathSnd δ η l t ≤ 1 := by
  have hc := clampCore_mem hδ (by linarith) t
  have h1 := hopfFst_mem hδ' t
  have h2 := hopfSnd_mem hδ' t
  have hl0 := hl.1
  have hl1 := hl.2
  unfold pathFst pathSnd
  refine ⟨?_, ?_, ?_⟩
  · have e1 : 0 ≤ (1 - l) * (clampCore δ t - η) := mul_nonneg (by linarith) (by linarith [hc.1])
    have e2 : 0 ≤ l * hopfFst δ t := mul_nonneg hl0 h1.1
    linarith
  · have e : 0 < (1 - l) * (2 * η) + l * (hopfSnd δ t - hopfFst δ t) := by
      rcases hl0.eq_or_lt with rfl | hpos
      · simp only [sub_zero, one_mul, zero_mul, add_zero]
        linarith
      · have e1 : 0 ≤ (1 - l) * (2 * η) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 < l * (hopfSnd δ t - hopfFst δ t) :=
          mul_pos hpos (by linarith [hopfFst_lt_hopfSnd hδ hδ' t])
        linarith
    nlinarith
  · have e1 : (1 - l) * (clampCore δ t + η) ≤ (1 - l) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by linarith)
    have e2 : l * hopfSnd δ t ≤ l * 1 := mul_le_mul_of_nonneg_left h2.2 hl0
    linarith

/-- Near the start of the parameter interval the chords of the path stay in `[0, 6 δ]`. -/
theorem pathSnd_le_of_le (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη' : η ≤ δ / 2)
    (hl : l ∈ Icc (0 : ℝ) 1) {t : ℝ} (h1 : δ ≤ t) (h2 : t ≤ 4 * δ) :
    pathSnd δ η l t ≤ 6 * δ := by
  have hl0 := hl.1
  have hl1 := hl.2
  rw [pathSnd, clampCore_of_mem hδ h1 (by linarith), hopfSnd_of_le hδ' h2]
  have e1 : (1 - l) * (t + η) ≤ (1 - l) * (6 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Near the end of the parameter interval the chords of the path stay in `[1 - 6 δ, 1]`. -/
theorem le_pathFst_of_ge (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη' : η ≤ δ / 2)
    (hl : l ∈ Icc (0 : ℝ) 1) {t : ℝ} (h1 : 1 - 4 * δ ≤ t) (h2 : t ≤ 1 - δ) :
    1 - 6 * δ ≤ pathFst δ η l t := by
  have hl0 := hl.1
  have hl1 := hl.2
  rw [pathFst, clampCore_of_mem hδ (by linarith) h2, hopfFst_of_ge hδ' h1]
  have e1 : (1 - l) * (1 - 6 * δ) ≤ (1 - l) * (t - η) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- At the time `0` the chord is the short chord about `t`. -/
theorem path_zero (hδ : 0 < δ) {t : ℝ} (h1 : δ ≤ t) (h2 : t ≤ 1 - δ) :
    pathFst δ η 0 t = t - η ∧ pathSnd δ η 0 t = t + η := by
  rw [pathFst, pathSnd, clampCore_of_mem hδ h1 h2]
  constructor <;> ring

/-- At the time `1` the chord is the long chord. -/
theorem path_one (t : ℝ) : pathFst δ η 1 t = hopfFst δ t ∧ pathSnd δ η 1 t = hopfSnd δ t := by
  rw [pathFst, pathSnd]
  constructor <;> ring

end Skein.DiscArc
