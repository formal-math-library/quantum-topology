import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The handles at the letters of a closed braid

A braid word of length `L` is closed round the vertical axis as by `StrandSystem.sweep`, the time
`τ` at the angle `τ / L` turns. At each letter small coordinates `(X, W, H)` about the crossing
have the strand underneath along the first axis and `H` upwards; they carry the bump of the handle.

## Main definitions

* `Canon.SurgeryDiagram.handlePoint`, `Canon.SurgeryDiagram.handleCoords`: the coordinates;
* `Canon.SurgeryDiagram.handleBump`: the bump of a letter;
* `Canon.SurgeryDiagram.handleWindow`: an open set about its support.

## Main results

* `Canon.SurgeryDiagram.contDiff_handleBump`;
* `Canon.SurgeryDiagram.disjoint_handleWindow`: different letters have disjoint windows.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.SurgeryDiagram

open StrandSystem

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (w : BraidWord (n + 1)) (k : Fin (codeWord w).length)

/-- The angle of the crossing at a letter. -/
def crossingAngle : ℝ := 2 * π * (((k : ℕ) + 1 / 2) / w.length)

theorem word_length_pos (k : Fin (codeWord w).length) : (0 : ℝ) < w.length := by
  exact_mod_cast (length_codeWord w ▸ Nat.zero_lt_of_lt k.isLt : 0 < w.length)

theorem one_le_word_length (k : Fin (codeWord w).length) : (1 : ℝ) ≤ w.length := by
  exact_mod_cast (length_codeWord w ▸ Nat.zero_lt_of_lt k.isLt : 0 < w.length)

/-- The point with the small coordinates `q` at a letter. -/
def handlePoint (q : ℝ × ℝ × ℝ) : E3 :=
  StrandSystem.sweep (((k : ℕ) + 1 / 2 + handleScale * (q.1 - handleSign (codeWord w) k * q.2.1)) /
    w.length)
    (letterMid (codeWord w) k + handleScale * (handleSign (codeWord w) k * q.1 + q.2.1),
      handleScale * q.2.2)

/-- The point is that of the strip. -/
theorem handlePoint_eq [NeZero w.length] (q : ℝ × ℝ × ℝ) :
    handlePoint w k q = stripPoint w (toStrip w ((k : ℕ) : ℤ) q) := by
  simp [handlePoint, stripPoint, toStrip, codeStep_natCast]

/-- The plane coordinate along the ray through the crossing. -/
def alongRay (p : E3) : ℝ := p 0 * cos (crossingAngle w k) + p 1 * sin (crossingAngle w k)

/-- The plane coordinate across the ray through the crossing. -/
def acrossRay (p : E3) : ℝ := p 1 * cos (crossingAngle w k) - p 0 * sin (crossingAngle w k)

/-- The time after the crossing, in units of the handle. -/
def timeOffset (p : E3) : ℝ :=
  w.length * arctan (acrossRay w k p / alongRay w k p) / (2 * π) / handleScale

/-- The radial coordinate past the crossing, in units of the handle. -/
def radialOffset (p : E3) : ℝ :=
  (-(log (alongRay w k p ^ 2 + acrossRay w k p ^ 2) / 2) - letterMid (codeWord w) k) / handleScale

/-- The small coordinates at a letter of a point on its side of the axis. -/
def handleCoords (p : E3) : ℝ × ℝ × ℝ :=
  ((timeOffset w k p + handleSign (codeWord w) k * radialOffset w k p) / 2,
    (radialOffset w k p - handleSign (codeWord w) k * timeOffset w k p) / 2, p 2 / handleScale)

/-- The bump of a letter. -/
def handleBump (p : E3) : ℝ :=
  if 0 < alongRay w k p then
    bump (handleCoords w k p).1 (handleCoords w k p).2.1 (handleCoords w k p).2.2
  else 0

/-- An open set about the support of the bump of a letter. -/
def handleWindow : Set E3 :=
  {p | 0 < alongRay w k p} ∩
    {p | |timeOffset w k p| < 4 ∧ |radialOffset w k p| < 4 ∧ |p 2| < 5 * handleScale}

theorem alongRay_sweep (θ : ℝ) (z : ℝ × ℝ) :
    alongRay w k (StrandSystem.sweep θ z) = rexp (-z.1) * cos (2 * π * θ - crossingAngle w k) := by
  simp [alongRay, StrandSystem.sweep, cos_sub]
  ring

theorem acrossRay_sweep (θ : ℝ) (z : ℝ × ℝ) :
    acrossRay w k (StrandSystem.sweep θ z) = rexp (-z.1) * sin (2 * π * θ - crossingAngle w k) := by
  simp [acrossRay, StrandSystem.sweep, sin_sub]
  ring

theorem contDiff_alongRay : ContDiff ℝ ∞ (alongRay w k) := by
  unfold alongRay; fun_prop

theorem contDiff_acrossRay : ContDiff ℝ ∞ (acrossRay w k) := by
  unfold acrossRay; fun_prop

theorem handleSign_mul_self :
    handleSign (codeWord w) k * handleSign (codeWord w) k = 1 := by
  rw [← sq, handleSign_sq]

theorem isOpen_alongRay_pos : IsOpen {p | 0 < alongRay w k p} :=
  isOpen_lt continuous_const (contDiff_alongRay w k).continuous

theorem contDiffAt_timeOffset {p : E3} (hp : 0 < alongRay w k p) :
    ContDiffAt ℝ ∞ (timeOffset w k) p :=
  (((contDiffAt_const.mul (contDiff_arctan.contDiffAt.comp p
    ((contDiff_acrossRay w k).contDiffAt.div (contDiff_alongRay w k).contDiffAt hp.ne'))).div_const
      _).div_const _)

theorem contDiffAt_radialOffset {p : E3} (hp : 0 < alongRay w k p) :
    ContDiffAt ℝ ∞ (radialOffset w k) p :=
  ((((((contDiff_alongRay w k).pow 2).add ((contDiff_acrossRay w k).pow 2)).contDiffAt.log
    (add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg _)).ne').div_const
      2).neg.sub contDiffAt_const).div_const _

theorem contDiffAt_handleCoords {p : E3} (hp : 0 < alongRay w k p) :
    ContDiffAt ℝ ∞ (handleCoords w k) p := by
  have ht := contDiffAt_timeOffset w k hp
  have hr := contDiffAt_radialOffset w k hp
  have h2 : ContDiffAt ℝ ∞ (fun p : E3 => p 2 / handleScale) p := by fun_prop
  exact ((ht.add (contDiffAt_const.mul hr)).div_const 2).prodMk
    (((hr.sub (contDiffAt_const.mul ht)).div_const 2).prodMk h2)

theorem handleScale_pos : 0 < handleScale := by norm_num [handleScale]

/-- The coordinates undo the point. -/
theorem handleCoords_handlePoint {q : ℝ × ℝ × ℝ} (h : |q.1| ≤ 4 ∧ |q.2.1| ≤ 4) :
    0 < alongRay w k (handlePoint w k q) ∧ handleCoords w k (handlePoint w k q) = q := by
  obtain ⟨X, W, H⟩ := q
  obtain ⟨hX, hW⟩ := h
  have hL := word_length_pos w k
  have hL1 := one_le_word_length w k
  set δ := handleScale * (X - handleSign (codeWord w) k * W) with hδ
  set φ := 2 * π * (δ / w.length) with hφ
  set r := rexp (-(letterMid (codeWord w) k + handleScale * (handleSign (codeWord w) k * X + W)))
  have hδb : |δ| ≤ 1 / 8 := by
    rw [hδ, abs_mul, abs_of_pos handleScale_pos]
    have := abs_sub X (handleSign (codeWord w) k * W)
    rw [abs_mul, abs_handleSign, one_mul] at this
    simp only [handleScale]
    linarith
  have hφb' : |φ| < π / 2 := by
    rw [hφ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div, abs_of_pos hL]
    have : |δ| / w.length ≤ 1 / 8 := (div_le_self (abs_nonneg _) hL1).trans hδb
    nlinarith [pi_pos]
  have ha : alongRay w k (handlePoint w k (X, W, H)) = r * cos φ := by
    rw [handlePoint, alongRay_sweep, hφ, crossingAngle]
    simp only [r, ← hδ]
    congr 2
    ring
  have hb : acrossRay w k (handlePoint w k (X, W, H)) = r * sin φ := by
    rw [handlePoint, acrossRay_sweep, hφ, crossingAngle]
    simp only [r, ← hδ]
    congr 2
    ring
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hφb'
  have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hlo, hhi⟩
  have hr : 0 < r := exp_pos _
  have hpos : 0 < alongRay w k (handlePoint w k (X, W, H)) := ha ▸ mul_pos hr hcos
  have ht : timeOffset w k (handlePoint w k (X, W, H)) = X - handleSign (codeWord w) k * W := by
    rw [timeOffset, ha, hb, mul_div_mul_left _ _ hr.ne', ← tan_eq_sin_div_cos,
      arctan_tan hlo hhi, hφ, hδ]
    field_simp [handleScale_pos.ne', hL.ne']
  have hρ : radialOffset w k (handlePoint w k (X, W, H)) = handleSign (codeWord w) k * X + W := by
    rw [radialOffset, ha, hb,
      show (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * sin_sq_add_cos_sq φ, log_pow, log_exp]
    push_cast
    field_simp [handleScale_pos.ne']
    ring
  refine ⟨hpos, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp only [handleCoords, ht, hρ]
    linear_combination (X / 2) * (handleSign_mul_self w k)
  · simp only [handleCoords, ht, hρ]
    linear_combination (W / 2) * (handleSign_mul_self w k)
  · simp [handleCoords, handlePoint, sweep, handleScale_pos.ne']

/-- The point undoes the coordinates. -/
theorem handlePoint_handleCoords {p : E3} (hp : 0 < alongRay w k p) :
    handlePoint w k (handleCoords w k p) = p := by
  have hL := word_length_pos w k
  set a := alongRay w k p with haDef
  set b := acrossRay w k p with hbDef
  set φ := arctan (b / a)
  set c := crossingAngle w k
  have h1 : timeOffset w k p = w.length * φ / (2 * π) / handleScale := rfl
  have hu : handleScale * ((handleCoords w k p).1 - handleSign
    (codeWord w) k * (handleCoords w k p).2.1) =
      w.length * φ / (2 * π) := by
    rw [show (w.length : ℝ) * φ / (2 * π) = handleScale * timeOffset w k p by
      rw [h1]; field_simp [handleScale_pos.ne']]
    simp only [handleCoords]
    linear_combination (handleScale * timeOffset w k p / 2) * (handleSign_mul_self w k)
  have hv : letterMid (codeWord w) k + handleScale *
      (handleSign (codeWord w) k * (handleCoords w k p).1 + (handleCoords w k p).2.1) =
      -(log (a ^ 2 + b ^ 2) / 2) := by
    rw [show -(log (a ^ 2 + b ^ 2) / 2) = letterMid
      (codeWord w) k + handleScale * radialOffset w k p by
      rw [radialOffset, ← haDef, ← hbDef]; field_simp [handleScale_pos.ne']; ring]
    simp only [handleCoords]
    linear_combination (handleScale * radialOffset w k p / 2) * (handleSign_mul_self w k)
  have hs : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg _)
  have hexp : rexp (log (a ^ 2 + b ^ 2) / 2) = √(a ^ 2 + b ^ 2) := by
    rw [← log_sqrt hs.le, exp_log (sqrt_pos.2 hs)]
  have hsq : √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / a := by
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp [hp.ne'],
      sqrt_div' _ (sq_nonneg a), sqrt_sq hp.le]
  have hc : rexp (log (a ^ 2 + b ^ 2) / 2) * cos φ = a := by
    rw [hexp, cos_arctan, hsq]
    field_simp [hp.ne', (sqrt_pos.2 hs).ne']
  have hsn : rexp (log (a ^ 2 + b ^ 2) / 2) * sin φ = b := by
    rw [hexp, sin_arctan, hsq]
    field_simp [hp.ne', (sqrt_pos.2 hs).ne']
  have e : 2 * π * (((k : ℕ) + 1 / 2 + w.length * φ / (2 * π)) / w.length) = c + φ := by
    show _ = 2 * π * (((k : ℕ) + 1 / 2) / w.length) + φ
    field_simp [hL.ne', pi_ne_zero]
  have ha' : a = p 0 * cos c + p 1 * sin c := rfl
  have hb' : b = p 1 * cos c - p 0 * sin c := rfl
  ext i
  simp only [handlePoint, hu, hv, sweep, neg_neg, e, cos_add, sin_add]
  fin_cases i
  · simp
    linear_combination cos c * hc - sin c * hsn + cos c * ha' - sin c * hb' +
      (p 0) * sin_sq_add_cos_sq c
  · simp
    linear_combination sin c * hc + cos c * hsn + sin c * ha' + cos c * hb' +
      (p 1) * sin_sq_add_cos_sq c
  · simp [handleCoords, mul_div_cancel₀ _ handleScale_pos.ne']

theorem isOpen_handleWindow : IsOpen (handleWindow w k) := by
  have ht : ContinuousOn (fun p => |timeOffset w k p|) {p | 0 < alongRay w k p} := fun p hp =>
    (contDiffAt_timeOffset w k hp).continuousAt.abs.continuousWithinAt
  have hr : ContinuousOn (fun p => |radialOffset w k p|) {p | 0 < alongRay w k p} := fun p hp =>
    (contDiffAt_radialOffset w k hp).continuousAt.abs.continuousWithinAt
  have h2 : IsOpen {p : E3 | |p 2| < 5 * handleScale} :=
    isOpen_lt (by fun_prop) continuous_const
  have h := ((ht.isOpen_inter_preimage (isOpen_alongRay_pos w k) (isOpen_Iio (a := (4 : ℝ)))).inter
    (hr.isOpen_inter_preimage (isOpen_alongRay_pos w k) (isOpen_Iio (a := (4 : ℝ))))).inter h2
  convert h using 1
  ext p
  simp only [handleWindow, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio]
  tauto

/-- Where the bump is not zero the offsets and the height are bounded away from the window's
frontier, and so is the distance from the axis from zero. -/
theorem bounds_of_handleBump_ne_zero {p : E3} (h : handleBump w k p ≠ 0) :
    0 < alongRay w k p ∧ |timeOffset w k p| ≤ 3 ∧ |radialOffset w k p| ≤ 3 ∧
      |p 2| ≤ 4 * handleScale ∧ rexp (-(letterMid (codeWord w) k + 1)) / 2 ≤ alongRay w k p := by
  simp only [handleBump, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨hp, hb⟩ := h
  have hX := not_le.1 fun h => hb (bump_eq_zero_of_large (.inl h))
  have hW := not_le.1 fun h => hb (bump_eq_zero_of_large (.inr (.inl h)))
  have hH := not_le.1 fun h => hb (bump_eq_zero_of_large (.inr (.inr h)))
  set X := (handleCoords w k p).1
  set W := (handleCoords w k p).2.1
  have ht : timeOffset w k p = X - handleSign (codeWord w) k * W := by
    simp only [X, W, handleCoords]
    linear_combination -(timeOffset w k p / 2) * (handleSign_mul_self w k)
  have hr : radialOffset w k p = handleSign (codeWord w) k * X + W := by
    simp only [X, W, handleCoords]
    linear_combination -(radialOffset w k p / 2) * (handleSign_mul_self w k)
  have htb : |timeOffset w k p| ≤ 3 := by
    have := abs_sub X (handleSign (codeWord w) k * W)
    rw [abs_mul, abs_handleSign, one_mul, ← ht] at this
    linarith
  have hrb : |radialOffset w k p| ≤ 3 := by
    have := abs_add_le (handleSign (codeWord w) k * X) W
    rw [abs_mul, abs_handleSign, one_mul, ← hr] at this
    linarith
  refine ⟨hp, htb, hrb, ?_, ?_⟩
  · rw [show p 2 = handleScale * (handleCoords w k p).2.2 by
      simp [handleCoords, mul_div_cancel₀ _ handleScale_pos.ne'], abs_mul,
      abs_of_pos handleScale_pos]
    nlinarith [handleScale_pos, abs_nonneg (handleCoords w k p).2.2]
  · have e := handlePoint_handleCoords w k hp
    rw [← e]
    have hL1 := one_le_word_length w k
    set φ := 2 * π * (handleScale * timeOffset w k p / w.length) with hφ
    have hφb : |φ| ≤ π / 3 := by
      rw [hφ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div, abs_mul,
        abs_of_pos handleScale_pos, abs_of_pos (word_length_pos w k)]
      have : handleScale * |timeOffset w k p| / w.length ≤ 1 / 8 := by
        refine (div_le_self (mul_nonneg handleScale_pos.le (abs_nonneg _)) hL1).trans ?_
        rw [handleScale]; linarith
      nlinarith [pi_pos]
    have hcos : 1 / 2 ≤ cos φ := by
      rw [← cos_pi_div_three, ← cos_abs φ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hφb
    have ea : alongRay w k (handlePoint w k (handleCoords w k p)) =
        rexp (-(letterMid (codeWord w) k + handleScale * radialOffset w k p)) * cos φ := by
      rw [handlePoint, alongRay_sweep, hφ, crossingAngle, ← ht, ← hr]
      congr 2
      ring
    rw [ea]
    have hexp : rexp (-(letterMid (codeWord w) k + 1)) ≤
        rexp (-(letterMid (codeWord w) k + handleScale * radialOffset w k p)) := by
      refine exp_le_exp.2 (neg_le_neg ?_)
      have := (abs_le.1 hrb).2
      rw [handleScale]; linarith
    nlinarith [exp_pos (-(letterMid (codeWord w) k + 1))]

/-- Different letters have disjoint windows. -/
theorem disjoint_handleWindow {j : Fin (codeWord w).length} (h : k ≠ j) :
    Disjoint (handleWindow w k) (handleWindow w j) := by
  refine disjoint_left.2 fun p ⟨hk, htk, _, _⟩ ⟨hj, htj, _, _⟩ => h ?_
  have hL := word_length_pos w k
  have e := (handlePoint_handleCoords w k hk).trans (handlePoint_handleCoords w j hj).symm
  have hu : ∀ i : Fin (codeWord w).length, (handleCoords w i p).1 -
      handleSign (codeWord w) i * (handleCoords w i p).2.1 = timeOffset w i p := fun i => by
    simp only [handleCoords]
    linear_combination (timeOffset w i p / 2) * handleSign_mul_self w i
  obtain ⟨-, i, hi⟩ := StrandSystem.sweep_eq_sweep e
  rw [hu, hu] at hi
  field_simp at hi
  rw [abs_lt] at htk htj
  have hs : handleScale = 1 / 64 := rfl
  rw [hs] at hi
  have hcast : ((k : ℕ) : ℝ) < w.length ∧ ((j : ℕ) : ℝ) < w.length := by
    have hk := k.isLt
    have hj := j.isLt
    have := length_codeWord w
    constructor <;> exact_mod_cast (by omega)
  have h0 : (i : ℤ) * w.length + ((k : ℕ) : ℤ) - (j : ℕ) = 0 := by
    have h1 : |((i : ℤ) : ℝ) * w.length + (k : ℕ) - (j : ℕ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have hi0 : i = 0 := by
    have hk' : (k : ℤ) < w.length := by exact_mod_cast hcast.1
    have hj' : (j : ℤ) < w.length := by exact_mod_cast hcast.2
    rcases lt_trichotomy i 0 with hi0 | hi0 | hi0
    · nlinarith
    · exact hi0
    · nlinarith
  subst hi0
  exact Fin.ext (by omega)

/-- Near a point off the window the bump is zero. -/
theorem handleBump_eventually_eq_zero {p : E3} (h : p ∉ handleWindow w k) :
    ∀ᶠ q in nhds p, handleBump w k q = 0 := by
  by_contra hne
  have hf : ∃ᶠ q in nhds p, handleBump w k q ≠ 0 := Filter.not_eventually.1 hne
  have hclose : ∀ {f : E3 → ℝ} {a : ℝ}, ContinuousAt f p →
      (∀ q, handleBump w k q ≠ 0 → f q ≤ a) → f p ≤ a := fun hc hle =>
    le_of_tendsto_of_frequently hc.tendsto (hf.mono hle)
  have hp : 0 < alongRay w k p := by
    have := hclose (contDiff_alongRay w k).continuous.neg.continuousAt
      (a := -(rexp (-(letterMid (codeWord w) k + 1)) / 2))
      fun q hq => neg_le_neg (bounds_of_handleBump_ne_zero w k hq).2.2.2.2
    rw [Pi.neg_apply] at this
    linarith [exp_pos (-(letterMid (codeWord w) k + 1))]
  refine h ⟨hp,
    (hclose (contDiffAt_timeOffset w k hp).continuousAt.abs
      fun q hq => (bounds_of_handleBump_ne_zero w k hq).2.1).trans_lt (by norm_num),
    (hclose (contDiffAt_radialOffset w k hp).continuousAt.abs
      fun q hq => (bounds_of_handleBump_ne_zero w k hq).2.2.1).trans_lt (by norm_num),
    (hclose (f := fun q => |q 2|) (by fun_prop)
      fun q hq => (bounds_of_handleBump_ne_zero w k hq).2.2.2.1).trans_lt
        (by linarith [handleScale_pos])⟩

/-- The bump of a letter is smooth. -/
theorem contDiff_handleBump : ContDiff ℝ ∞ (handleBump w k) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : 0 < alongRay w k p
  · refine ((contDiff_bump.contDiffAt.comp p (contDiffAt_handleCoords w k hp)).congr_of_eventuallyEq
      ?_)
    filter_upwards [(isOpen_alongRay_pos w k).mem_nhds hp] with q hq
    exact if_pos hq
  · have hlt : alongRay w k p < rexp (-(letterMid (codeWord w) k + 1)) / 2 :=
      (not_lt.1 hp).trans_lt (by positivity)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (contDiff_alongRay w k).continuous continuous_const).mem_nhds hlt]
      with q hq
    by_contra hne
    exact (bounds_of_handleBump_ne_zero w k hne).2.2.2.2.not_gt hq

end Canon.SurgeryDiagram
