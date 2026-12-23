/-
The class of a cable turned once about a vertical axis is the twist of its word.
-/
import Canon.Lemmas.Tangle.Ribbon.CableSlabs
import Canon.Lemmas.Tangle.Ribbon.TwistWord
import Canon.Lemmas.Tangle.Ribbon.WordClass
import Canon.Lemmas.Tangle.GraphBraid.Spin

/-!
# The class of a turned cable

A cable of strands standing over points of the line `y = 0` is turned once, rigidly, about a
vertical axis, and every strand carries the framing that turns with the cable. The class of
this framed tangle is the twist of the word of the cable
(`TangleB.FramedHom.Stacking.isClassOf_twistHom_spin`).

The proof is an induction on the number of strands. The cable is first moved to a position in
which the axis is on the right of all strands and a vertical plane separates the first strand
from the circles described by the others. The turn is then made in four stages
(`TangleB.stagePhase`, `TangleB.stageAngle`): the first strand passes in front of the others to
their right, comes back behind them, its framing makes a full turn, and the other strands are
turned once about the axis (`TangleB.FramedHom.Stacking.isClassOf_twistHom_staged`).
-/

open Set Autonomous.WordCat CategoryTheory MonoidalCategory
open scoped ContDiff

namespace TangleB

/-- The phases of a cable of `n + 1` strands turned once in four stages of height `η`: the
first strand makes a half turn in each of the first two stages, and the other strands make a
full turn in the last stage. -/
noncomputable def stagePhase (η : ℝ) {n : ℕ} : Fin (n + 1) → ℝ → ℝ :=
  Fin.cases (fun z => Real.pi * Real.smoothTransition (z / η) +
    Real.pi * Real.smoothTransition (z / η - 1))
    fun _ z => 2 * Real.pi * Real.smoothTransition (z / η - 3)

/-- The framing angles of a cable of `n + 1` strands turned once in four stages of height `η`:
the framing of the first strand makes a full turn in the third stage, and the framings of the
other strands make a full turn in the last stage. -/
noncomputable def stageAngle (η : ℝ) {n : ℕ} : Fin (n + 1) → ℝ → ℝ :=
  Fin.cases (fun z => 2 * Real.pi * Real.smoothTransition (z / η - 2))
    fun _ z => 2 * Real.pi * Real.smoothTransition (z / η - 3)

/-- The smooth transition of `z / η - c` is a smooth function of `z`. -/
theorem contDiff_smoothTransition_div_sub (η c : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition (z / η - c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const η).sub contDiff_const)

/-- The phase of every strand of a cable turned in four stages is a smooth function of the height.
-/
theorem stagePhase_contDiff (η : ℝ) {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (stagePhase η i) := by
  induction i using Fin.cases with
  | zero =>
    exact (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))).add
      (contDiff_const.mul (contDiff_smoothTransition_div_sub η 1))
  | succ j =>
    simp only [stagePhase, Fin.cases_succ]
    exact contDiff_const.mul (contDiff_smoothTransition_div_sub η 3)

/-- The framing angle of every strand of a cable turned in four stages is a smooth function of the
height. -/
theorem stageAngle_contDiff (η : ℝ) {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (stageAngle η i) := by
  induction i using Fin.cases with
  | zero => exact contDiff_const.mul (contDiff_smoothTransition_div_sub η 2)
  | succ j =>
    simp only [stageAngle, Fin.cases_succ]
    exact contDiff_const.mul (contDiff_smoothTransition_div_sub η 3)

/-- At the height `0` the phase of every strand is `0`. -/
theorem stagePhase_zero (η : ℝ) {n : ℕ} (i : Fin (n + 1)) : stagePhase η i 0 = 0 := by
  induction i using Fin.cases with
  | zero =>
    show Real.pi * Real.smoothTransition (0 / η) + Real.pi * Real.smoothTransition (0 / η - 1) = 0
    rw [zero_div, Real.smoothTransition.zero,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (0 : ℝ) - 1 ≤ 0)]
    ring
  | succ j =>
    simp only [stagePhase, Fin.cases_succ]
    rw [zero_div, Real.smoothTransition.zero_of_nonpos (by norm_num : (0 : ℝ) - 3 ≤ 0), mul_zero]

/-- At the height `0` the framing angle of every strand is `0`. -/
theorem stageAngle_zero (η : ℝ) {n : ℕ} (i : Fin (n + 1)) : stageAngle η i 0 = 0 := by
  induction i using Fin.cases with
  | zero =>
    show 2 * Real.pi * Real.smoothTransition (0 / η - 2) = 0
    rw [zero_div, Real.smoothTransition.zero_of_nonpos (by norm_num : (0 : ℝ) - 2 ≤ 0), mul_zero]
  | succ j =>
    simp only [stageAngle, Fin.cases_succ]
    rw [zero_div, Real.smoothTransition.zero_of_nonpos (by norm_num : (0 : ℝ) - 3 ≤ 0), mul_zero]

/-- At the top of the four stages every strand has made one full turn: its phase is `2 * Real.pi`.
-/
theorem stagePhase_top {η : ℝ} (hη : 0 < η) {n : ℕ} (i : Fin (n + 1)) :
    stagePhase η i (η + η + η + η) = 2 * Real.pi := by
  have e : (η + η + η + η) / η = 4 := by field_simp; ring
  induction i using Fin.cases with
  | zero =>
    show Real.pi * Real.smoothTransition ((η + η + η + η) / η) +
      Real.pi * Real.smoothTransition ((η + η + η + η) / η - 1) = 2 * Real.pi
    rw [e, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 - 1)]
    ring
  | succ j =>
    simp only [stagePhase, Fin.cases_succ]
    rw [e, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 - 3), mul_one]

/-- At the top of the four stages the framing of every strand has made one full turn: its angle is
`2 * Real.pi`. -/
theorem stageAngle_top {η : ℝ} (hη : 0 < η) {n : ℕ} (i : Fin (n + 1)) :
    stageAngle η i (η + η + η + η) = 2 * Real.pi := by
  have e : (η + η + η + η) / η = 4 := by field_simp; ring
  induction i using Fin.cases with
  | zero =>
    show 2 * Real.pi * Real.smoothTransition ((η + η + η + η) / η - 2) = 2 * Real.pi
    rw [e, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 - 2), mul_one]
  | succ j =>
    simp only [stageAngle, Fin.cases_succ]
    rw [e, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 - 3), mul_one]

/-- A point of a circle about the origin that is not on the vertical lines through the ends of
the horizontal diameter is not on the horizontal axis. -/
theorem mul_sin_ne_zero_of_mul_cos_eq {a b s : ℝ} (hab : b ^ 2 < a ^ 2)
    (h : a * Real.cos s = b) : a * Real.sin s ≠ 0 := by
  intro e
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 : a ^ 2 = (a * Real.sin s) ^ 2 + (a * Real.cos s) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, h1, mul_one]
  rw [e, h] at h2
  nlinarith

/-- When the axis of a cable is on the right of all its strands, different strands have
different distances from the axis. -/
theorem IsCableConfig.abs_sub_ne {n : ℕ} {W A : ℝ} {x : Fin n → ℝ} (hc : IsCableConfig W A x)
    (hA : ∀ i, x i < A) {i j : Fin n} (hij : i ≠ j) : |x i - A| ≠ |x j - A| := by
  rw [abs_of_neg (sub_neg.2 (hA i)), abs_of_neg (sub_neg.2 (hA j))]
  intro e
  exact hij (hc.strictMono.injective (by linarith))

/-- In every box there is a cable of `n + 1` strands whose axis is on the right of all the
strands, with a vertical plane between the first strand and the other strands. -/
theorem exists_isCableConfig_separated (n : ℕ) {W : ℝ} (hW : 0 < W) :
    ∃ (W₁ W₂ A : ℝ) (x : Fin (n + 1) → ℝ), W = W₁ + W₂ ∧ IsCableConfig (W₁ + W₂) A x ∧
      (∀ i, x i < A) ∧ x 0 < W₁ ∧ (∀ j : Fin n, W₁ < x j.succ) ∧ W₁ < A := by
  obtain ⟨ε, hε, hε1, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ W / 2 :=
    ⟨min 1 (W / 2), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hpos : ∀ i : Fin (n + 1), (0 : ℝ) < (i : ℝ) + 2 := fun i => by positivity
  have hle : ∀ i : Fin (n + 1), ε / ((i : ℝ) + 2) ≤ ε / 2 := fun i =>
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hdp : ∀ i : Fin (n + 1), 0 < ε / ((i : ℝ) + 2) := fun i => div_pos hε (hpos i)
  have habs : ∀ i : Fin (n + 1), |W / 2 - ε / ((i : ℝ) + 2) - W / 2| = ε / ((i : ℝ) + 2) := by
    intro i
    rw [show W / 2 - ε / ((i : ℝ) + 2) - W / 2 = -(ε / ((i : ℝ) + 2)) by ring, abs_neg,
      abs_of_pos (hdp i)]
  refine ⟨W / 2 - 5 * ε / 12, W / 2 + 5 * ε / 12, W / 2, fun i => W / 2 - ε / ((i : ℝ) + 2),
    by ring, ⟨by linarith, fun i j hij => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩,
    fun i => ?_, ?_, fun j => ?_, by linarith⟩
  · have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have := div_lt_div_of_pos_left hε (hpos i) (by linarith : (i : ℝ) + 2 < (j : ℝ) + 2)
    show W / 2 - ε / ((i : ℝ) + 2) < W / 2 - ε / ((j : ℝ) + 2)
    linarith
  · rw [habs i]
    linarith [hle i]
  · rw [habs i]
    linarith [hle i]
  · rw [habs i]
    linarith [hle i]
  · show W / 2 - ε / ((i : ℝ) + 2) < W / 2
    linarith [hdp i]
  · show W / 2 - ε / (((0 : Fin (n + 1)) : ℕ) + 2 : ℝ) < W / 2 - 5 * ε / 12
    rw [Fin.val_zero, Nat.cast_zero, zero_add]
    linarith
  · show W / 2 - 5 * ε / 12 < W / 2 - ε / ((j.succ : ℕ) + 2 : ℝ)
    rw [Fin.val_succ, Nat.cast_succ]
    have : ε / ((j : ℝ) + 1 + 2) ≤ ε / 3 :=
      div_le_div_of_nonneg_left hε.le (by norm_num)
        (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    linarith

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking)

/-- **The staged turn of a cable.** Let the axis of a cable of `n + 1` strands be on the right
of all the strands, and let a vertical plane separate the first strand from the others. If the
class of every cable of `n` strands turned once is the twist of its word, then the class of the
cable turned once in four stages is the twist of its word. -/
theorem isClassOf_twistHom_staged {n : ℕ} {W₁ W₂ A η : ℝ} {x : Fin (n + 1) → ℝ}
    (hc : IsCableConfig (W₁ + W₂) A x) (hA : ∀ i, x i < A) (hx₀ : x 0 < W₁)
    (hsep : ∀ j : Fin n, W₁ < x j.succ) (hW₁ : W₁ < A) (hη : 0 < η)
    (IH : ∀ {W H A : ℝ} {x : Fin n → ℝ} {φ : ℝ → ℝ}, IsCableConfig W A x → ContDiff ℝ ∞ φ →
      φ 0 = 0 → φ H = 2 * Real.pi → ∀ (h : IsGraphBraid W H (spinStrands A x fun _ => φ))
      (hθ : IsGraphFraming H fun _ : Fin n => φ) (d : Fin n → Bool),
      (G.real (twistHom (List.ofFn d))).IsClassOf (FramedTangleB.graphBraid h hθ d))
    (d : Fin (n + 1) → Bool)
    (h : IsGraphBraid (W₁ + W₂) (η + η + η + η) (spinStrands A x (stagePhase η)))
    (hθ : IsGraphFraming (η + η + η + η) (stageAngle η (n := n))) :
    (G.real (twistHom (List.ofFn d))).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  have hS0 : ∀ t : ℝ, t ≤ 0 → Real.smoothTransition t = 0 := fun t =>
    Real.smoothTransition.zero_of_nonpos
  have hS1 : ∀ t : ℝ, 1 ≤ t → Real.smoothTransition t = 1 := fun t =>
    Real.smoothTransition.one_of_one_le
  have hdiv : ∀ z ∈ Icc (0 : ℝ) η, 0 ≤ z / η ∧ z / η ≤ 1 := fun z hz =>
    ⟨div_nonneg hz.1 hη.le, (div_le_one hη).2 hz.2⟩
  have hsh : ∀ z : ℝ, (z + η) / η = z / η + 1 := fun z => by rw [add_div, div_self hη.ne']
  have hx0A : x 0 - A < 0 := sub_neg.2 (hA 0)
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη.le⟩
  have hηm : η ∈ Icc (0 : ℝ) η := ⟨hη.le, le_rfl⟩
  have hηη : η / η = 1 := div_self hη.ne'
  -- the staged strands and angles
  have hP0 : ∀ z : ℝ, spinStrands A x (stagePhase η) 0 z =
      (A + (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η) +
        Real.pi * Real.smoothTransition (z / η - 1)),
        (x 0 - A) * Real.sin (Real.pi * Real.smoothTransition (z / η) +
        Real.pi * Real.smoothTransition (z / η - 1))) := fun z => rfl
  have hPs : ∀ (j : Fin n) (z : ℝ), spinStrands A x (stagePhase η) j.succ z =
      (A + (x j.succ - A) * Real.cos (2 * Real.pi * Real.smoothTransition (z / η - 3)),
        (x j.succ - A) * Real.sin (2 * Real.pi * Real.smoothTransition (z / η - 3))) :=
    fun j z => by simp only [spinStrands, stagePhase, Fin.cases_succ]
  have hT0 : ∀ z : ℝ, stageAngle η (n := n) 0 z =
      2 * Real.pi * Real.smoothTransition (z / η - 2) := fun z => rfl
  have hTs : ∀ (j : Fin n) (z : ℝ), stageAngle η j.succ z =
      2 * Real.pi * Real.smoothTransition (z / η - 3) :=
    fun j z => by simp only [stageAngle, Fin.cases_succ]
  -- the strands in the four stages
  obtain ⟨q₁, hq₁⟩ : ∃ q : ℝ → ℝ × ℝ, q = fun z =>
      (A + (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)),
        (x 0 - A) * Real.sin (Real.pi * Real.smoothTransition (z / η))) := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q : ℝ → ℝ × ℝ, q = fun z =>
      (A - (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)),
        -((x 0 - A) * Real.sin (Real.pi * Real.smoothTransition (z / η)))) := ⟨_, rfl⟩
  have V1z : ∀ z ∈ Icc (0 : ℝ) η, spinStrands A x (stagePhase η) 0 z = q₁ z := by
    intro z hz
    rw [hP0, hq₁, hS0 (z / η - 1) (by linarith [(hdiv z hz).2]), mul_zero, add_zero]
  have V1s : ∀ (j : Fin n), ∀ z ∈ Icc (0 : ℝ) η,
      spinStrands A x (stagePhase η) j.succ z = (x j.succ, 0) := by
    intro j z hz
    rw [hPs, hS0 (z / η - 3) (by linarith [(hdiv z hz).2]), mul_zero, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, add_sub_cancel]
  have V2z : ∀ z ∈ Icc (0 : ℝ) η, spinStrands A x (stagePhase η) 0 (z + η) = q₂ z := by
    intro z hz
    rw [hP0, hq₂, hsh, hS1 (z / η + 1) (by linarith [(hdiv z hz).1]), add_sub_cancel_right,
      mul_one, add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg,
      ← sub_eq_add_neg]
  have V2s : ∀ (j : Fin n), ∀ z ∈ Icc (0 : ℝ) η,
      spinStrands A x (stagePhase η) j.succ (z + η) = (x j.succ, 0) := by
    intro j z hz
    rw [hPs, hS0 ((z + η) / η - 3) (by rw [hsh]; linarith [(hdiv z hz).2]), mul_zero,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_sub_cancel]
  have V3z : ∀ z ∈ Icc (0 : ℝ) η, spinStrands A x (stagePhase η) 0 (z + η + η) = (x 0, 0) := by
    intro z hz
    rw [hP0, hS1 ((z + η + η) / η) (by rw [hsh, hsh]; linarith [(hdiv z hz).1]),
      hS1 ((z + η + η) / η - 1) (by rw [hsh, hsh]; linarith [(hdiv z hz).1]),
      show Real.pi * 1 + Real.pi * 1 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi,
      mul_one, mul_zero, add_sub_cancel]
  have V3s : ∀ (j : Fin n), ∀ z ∈ Icc (0 : ℝ) η,
      spinStrands A x (stagePhase η) j.succ (z + η + η) = (x j.succ, 0) := by
    intro j z hz
    rw [hPs, hS0 ((z + η + η) / η - 3) (by rw [hsh, hsh]; linarith [(hdiv z hz).2]), mul_zero,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_sub_cancel]
  have V4z : ∀ z ∈ Icc (0 : ℝ) η,
      spinStrands A x (stagePhase η) 0 (z + η + η + η) = (x 0, 0) := by
    intro z hz
    rw [hP0, hS1 ((z + η + η + η) / η) (by rw [hsh, hsh, hsh]; linarith [(hdiv z hz).1]),
      hS1 ((z + η + η + η) / η - 1) (by rw [hsh, hsh, hsh]; linarith [(hdiv z hz).1]),
      show Real.pi * 1 + Real.pi * 1 = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi,
      mul_one, mul_zero, add_sub_cancel]
  have V4s : ∀ (j : Fin n) (z : ℝ), spinStrands A x (stagePhase η) j.succ (z + η + η + η) =
      (A + (x j.succ - A) * Real.cos (2 * Real.pi * Real.smoothTransition (z / η)),
        (x j.succ - A) * Real.sin (2 * Real.pi * Real.smoothTransition (z / η))) := by
    intro j z
    rw [hPs, show (z + η + η + η) / η - 3 = z / η by rw [hsh, hsh, hsh]; ring]
  -- the angles in the four stages
  have A1 : ∀ (i : Fin (n + 1)), ∀ z ∈ Icc (0 : ℝ) η, stageAngle η i z = 0 := by
    intro i z hz
    induction i using Fin.cases with
    | zero => rw [hT0, hS0 (z / η - 2) (by linarith [(hdiv z hz).2]), mul_zero]
    | succ j => rw [hTs, hS0 (z / η - 3) (by linarith [(hdiv z hz).2]), mul_zero]
  have A2 : ∀ (i : Fin (n + 1)), ∀ z ∈ Icc (0 : ℝ) η, stageAngle η i (z + η) = 0 := by
    intro i z hz
    induction i using Fin.cases with
    | zero => rw [hT0, hS0 ((z + η) / η - 2) (by rw [hsh]; linarith [(hdiv z hz).2]), mul_zero]
    | succ j => rw [hTs, hS0 ((z + η) / η - 3) (by rw [hsh]; linarith [(hdiv z hz).2]), mul_zero]
  have A3z : ∀ z : ℝ, stageAngle η (n := n) 0 (z + η + η) =
      2 * Real.pi * Real.smoothTransition (z / η) := by
    intro z
    rw [hT0, show (z + η + η) / η - 2 = z / η by rw [hsh, hsh]; ring]
  have A3s : ∀ (j : Fin n), ∀ z ∈ Icc (0 : ℝ) η, stageAngle η j.succ (z + η + η) = 0 := by
    intro j z hz
    rw [hTs, hS0 ((z + η + η) / η - 3) (by rw [hsh, hsh]; linarith [(hdiv z hz).2]), mul_zero]
  have A4z : ∀ z ∈ Icc (0 : ℝ) η, stageAngle η (n := n) 0 (z + η + η + η) = 2 * Real.pi := by
    intro z hz
    rw [hT0, hS1 ((z + η + η + η) / η - 2) (by rw [hsh, hsh, hsh]; linarith [(hdiv z hz).1]),
      mul_one]
  have A4s : ∀ (j : Fin n) (z : ℝ), stageAngle η j.succ (z + η + η + η) =
      2 * Real.pi * Real.smoothTransition (z / η) := by
    intro j z
    rw [hTs, show (z + η + η + η) / η - 3 = z / η by rw [hsh, hsh, hsh]; ring]
  -- the braids of the four stages
  have hπS : ContDiff ℝ ∞ fun z : ℝ => Real.pi * Real.smoothTransition (z / η) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))
  have hq₁c : ContDiff ℝ ∞ q₁ := by
    rw [hq₁]
    exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hπS))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp hπS))
  have hq₂c : ContDiff ℝ ∞ q₂ := by
    rw [hq₂]
    exact (contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hπS))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp hπS)).neg
  have hy₁ : ∀ i, (spinStrands A x (stagePhase η) i η).2 = 0 := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [V1z η hηm, hq₁]
      show (x 0 - A) * Real.sin (Real.pi * Real.smoothTransition (η / η)) = 0
      rw [hηη, Real.smoothTransition.one, mul_one, Real.sin_pi, mul_zero]
    | succ j => rw [V1s j η hηm]
  have hy₂ : ∀ i, (spinStrands A x (stagePhase η) i (η + η)).2 = 0 := by
    intro i
    induction i using Fin.cases with
    | zero =>
      have := V3z 0 h0m
      rw [zero_add] at this
      rw [this]
    | succ j =>
      have := V3s j 0 h0m
      rw [zero_add] at this
      rw [this]
  have hy₃ : ∀ i, (spinStrands A x (stagePhase η) i (η + η + η)).2 = 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [V3z η hηm]
    | succ j => rw [V3s j η hηm]
  have hu₁ : IsGraphBraid (W₁ + W₂) (η + η + η)
      fun i z => spinStrands A x (stagePhase η) i (z + η) :=
    h.upper (by positivity) hη.le hy₁
  have hu₂ : IsGraphBraid (W₁ + W₂) (η + η)
      fun i z => spinStrands A x (stagePhase η) i (z + η + η) :=
    hu₁.upper (by positivity) hη.le hy₂
  have h₄ : IsGraphBraid (W₁ + W₂) η
      fun i z => spinStrands A x (stagePhase η) i (z + η + η + η) :=
    hu₂.upper hη hη.le hy₃
  have h₁ : IsGraphBraid (W₁ + W₂) η
      (Fin.cases q₁ fun j _ => (x j.succ, (0 : ℝ)) : Fin (n + 1) → ℝ → ℝ × ℝ) := by
    refine (h.lower (H₁ := η + η + η) (by positivity) hη hy₁).congr (fun i => ?_)
      fun i z hz => ?_
    · induction i using Fin.cases with
      | zero => exact hq₁c
      | succ j => exact contDiff_const
    · induction i using Fin.cases with
      | zero => exact (V1z z hz).symm
      | succ j => exact (V1s j z hz).symm
  have h₂ : IsGraphBraid (W₁ + W₂) η
      (Fin.cases q₂ fun j _ => (x j.succ, (0 : ℝ)) : Fin (n + 1) → ℝ → ℝ × ℝ) := by
    refine (hu₁.lower (H₁ := η + η) (by positivity) hη hy₂).congr (fun i => ?_)
      fun i z hz => ?_
    · induction i using Fin.cases with
      | zero => exact hq₂c
      | succ j => exact contDiff_const
    · induction i using Fin.cases with
      | zero => exact (V2z z hz).symm
      | succ j => exact (V2s j z hz).symm
  have h₃ : IsGraphBraid (W₁ + W₂) η fun (i : Fin (n + 1)) (_ : ℝ) => (x i, (0 : ℝ)) := by
    refine (hu₂.lower (H₁ := η) hη.le hη hy₃).congr (fun i => contDiff_const) fun i z hz => ?_
    induction i using Fin.cases with
    | zero => exact (V3z z hz).symm
    | succ j => exact (V3s j z hz).symm
  -- the framings of the four stages
  have hθu₁ : IsGraphFraming (η + η + η) fun (i : Fin (n + 1)) z => stageAngle η i (z + η) :=
    hθ.upper (fun i => by rw [A1 i η hηm, Real.sin_zero])
      (fun i => by rw [A1 i η hηm, Real.cos_zero])
  have hθu₂ : IsGraphFraming (η + η)
      fun (i : Fin (n + 1)) z => stageAngle η i (z + η + η) :=
    hθu₁.upper (fun i => by rw [A2 i η hηm, Real.sin_zero])
      (fun i => by rw [A2 i η hηm, Real.cos_zero])
  have hθ₄ : IsGraphFraming η fun (i : Fin (n + 1)) z => stageAngle η i (z + η + η + η) := by
    refine hθu₂.upper (fun i => ?_) (fun i => ?_)
    · induction i using Fin.cases with
      | zero => rw [A3z, hηη, Real.smoothTransition.one, mul_one, Real.sin_two_pi]
      | succ j => rw [A3s j η hηm, Real.sin_zero]
    · induction i using Fin.cases with
      | zero => rw [A3z, hηη, Real.smoothTransition.one, mul_one, Real.cos_two_pi]
      | succ j => rw [A3s j η hηm, Real.cos_zero]
  obtain ⟨θ₃, hθ₃def⟩ : ∃ θ₃ : Fin (n + 1) → ℝ → ℝ, θ₃ =
      Fin.cases (fun z => 2 * Real.pi * Real.smoothTransition (z / η)) fun _ _ => 0 := ⟨_, rfl⟩
  have hθ₃z : ∀ z : ℝ, θ₃ 0 z = 2 * Real.pi * Real.smoothTransition (z / η) := fun z => by
    rw [hθ₃def]
    rfl
  have hθ₃s : ∀ (j : Fin n) (z : ℝ), θ₃ j.succ z = 0 := fun j z => by
    rw [hθ₃def]
    simp only [Fin.cases_succ]
  have hθ₃ : IsGraphFraming η θ₃ := by
    refine isGraphFraming_of_ends (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [hθ₃def]
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact contDiff_const.mul
          (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))
      | succ j =>
        simp only [Fin.cases_succ]
        exact contDiff_const
    · induction i using Fin.cases with
      | zero => rw [hθ₃z, zero_div, Real.smoothTransition.zero, mul_zero]
      | succ j => exact hθ₃s j 0
    · induction i using Fin.cases with
      | zero => exact ⟨1, by rw [hθ₃z, hηη, Real.smoothTransition.one]; simp⟩
      | succ j => exact ⟨0, by rw [hθ₃s j η]; simp⟩
  -- the classes of the first three stages
  have hy : StrictMono fun j : Fin n => x j.succ := fun j k hjk =>
    hc.strictMono (Fin.succ_lt_succ_iff.2 hjk)
  have hsq : ∀ j : Fin n, (x j.succ - A) ^ 2 < (x 0 - A) ^ 2 := fun j => by
    nlinarith [hc.strictMono (Fin.succ_pos j), hA j.succ, hA 0]
  have hsin : ∀ z ∈ Icc (0 : ℝ) η,
      0 ≤ Real.sin (Real.pi * Real.smoothTransition (z / η)) := fun z _ =>
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _))
      (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _))
  have hq₁0 : q₁ 0 = (x 0, 0) := by
    rw [hq₁]
    simp
  have hq₁η : q₁ η = (A - (x 0 - A), 0) := by
    rw [hq₁]
    simp [hηη, sub_eq_add_neg]
  have hq₂0 : q₂ 0 = (A - (x 0 - A), 0) := by
    rw [hq₂]
    simp
  have hq₂η : q₂ η = (x 0, 0) := by
    rw [hq₂]
    simp [hηη]
  have hp₁ : IsPath (d 0 :: List.ofFn fun j => d j.succ)
      (strandPass true (d 0) [] (List.ofFn fun j => d j.succ) [])
      ((List.ofFn fun j => d j.succ) ++ [d 0]) := by
    simpa using isPath_strandPass true (d 0) [] (List.ofFn fun j => d j.succ) []
  have hp₂ : IsPath ((List.ofFn fun j => d j.succ) ++ [d 0])
      (blockPass true (d 0) [] (List.ofFn fun j => d j.succ) [])
      (d 0 :: List.ofFn fun j => d j.succ) := by
    simpa using isPath_blockPass true (d 0) [] (List.ofFn fun j => d j.succ) []
  have hp₃ : IsPath (d 0 :: List.ofFn fun j => d j.succ)
      (twistSlabs 1 (d 0) [] (List.ofFn fun j => d j.succ))
      (d 0 :: List.ofFn fun j => d j.succ) :=
    isPath_twistSlabs 1 (d 0) [] (List.ofFn fun j => d j.succ)
  have c₁ := G.isClassOf_strandPass_first h₁ d hy
    (fun z hz j hj => by
      rw [hq₁] at hj ⊢
      have e : (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)) =
          x j.succ - A := by
        have : A + (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)) = x j.succ := hj
        linarith
      exact lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg hx0A.le (hsin z hz))
        (mul_sin_ne_zero_of_mul_cos_eq (hsq j) e))
    (fun j => by
      rw [hq₁0]
      exact hc.strictMono (Fin.succ_pos j))
    (fun j => by
      rw [hq₁η]
      show x j.succ < A - (x 0 - A)
      linarith [hA j.succ])
    (by
      rw [hq₁0, hq₁η]
      show x 0 < A - (x 0 - A)
      linarith)
    hp₁
  have c₂ := G.isClassOf_blockPass_first h₂ d hy
    (fun z hz j hj => by
      rw [hq₂] at hj ⊢
      have e : (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)) =
          A - x j.succ := by
        have : A - (x 0 - A) * Real.cos (Real.pi * Real.smoothTransition (z / η)) = x j.succ := hj
        linarith
      have hne := mul_sin_ne_zero_of_mul_cos_eq
        (by rw [show (A - x j.succ) ^ 2 = (x j.succ - A) ^ 2 by ring]; exact hsq j) e
      have hle := mul_nonpos_of_nonpos_of_nonneg hx0A.le (hsin z hz)
      show 0 < -((x 0 - A) * Real.sin (Real.pi * Real.smoothTransition (z / η)))
      exact neg_pos.2 (lt_of_le_of_ne hle hne))
    (fun j => by
      rw [hq₂0]
      show x j.succ < A - (x 0 - A)
      linarith [hA j.succ])
    (fun j => by
      rw [hq₂η]
      exact hc.strictMono (Fin.succ_pos j))
    (by
      rw [hq₂0, hq₂η]
      show x 0 < A - (x 0 - A)
      linarith)
    hp₂
  have c₃ := G.isClassOf_twistSlabs_first (m := 1) h₃ hθ₃ d hc.strictMono
    (by rw [hθ₃z, zero_div, Real.smoothTransition.zero, mul_zero])
    (by rw [hθ₃z, hηη, Real.smoothTransition.one]; simp) hθ₃s hp₃
  -- the last stage: the first strand beside the other strands, turned once
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun z =>
      2 * Real.pi * Real.smoothTransition (z / η) := ⟨_, rfl⟩
  have hφ : ContDiff ℝ ∞ φ := by
    rw [hφdef]
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const η))
  have hφ0 : φ 0 = 0 := by
    rw [hφdef]
    simp
  have hφη : φ η = 2 * Real.pi := by
    rw [hφdef]
    simp [hηη]
  have hcs : IsCableConfig W₂ (A - W₁) fun j : Fin n => x j.succ - W₁ :=
    { width_pos := by
        have := hc.lt_right 0
        have := abs_nonneg (x 0 - A)
        linarith
      strictMono := fun j k hjk => sub_lt_sub_right (hy hjk) _
      lt_one := fun j => by
        rw [show x j.succ - W₁ - (A - W₁) = x j.succ - A by ring]
        exact hc.lt_one j.succ
      lt_left := fun j => by
        rw [show x j.succ - W₁ - (A - W₁) = x j.succ - A by ring,
          abs_of_neg (sub_neg.2 (hA j.succ))]
        linarith [hsep j]
      lt_right := fun j => by
        rw [show x j.succ - W₁ - (A - W₁) = x j.succ - A by ring]
        have := hc.lt_right j.succ
        linarith }
  have hsub : IsGraphBraid W₂ η (spinStrands (A - W₁) (fun j : Fin n => x j.succ - W₁)
      fun _ => φ) :=
    hcs.isGraphBraid hη (fun _ => hφ) (fun _ => by rw [hφ0, Real.sin_zero])
      (fun _ => by rw [hφη, Real.sin_two_pi]) fun i j _ z _ => Or.inl rfl
  have hθsub : IsGraphFraming η fun _ : Fin n => φ :=
    isGraphFraming_of_ends (fun _ => hφ) (fun _ => hφ0) fun _ => ⟨1, by rw [hφη]; simp⟩
  have c₄ := G.isClassOf_tensor_first h₄ hθ₄ hsub hθsub d (hc.pos 0) hx₀ V4z
    (fun j z _ => by
      rw [V4s, hφdef]
      refine Prod.ext ?_ ?_
      · show A - W₁ + (x j.succ - W₁ - (A - W₁)) *
          Real.cos (2 * Real.pi * Real.smoothTransition (z / η)) + W₁ = _
        ring
      · show (x j.succ - W₁ - (A - W₁)) *
          Real.sin (2 * Real.pi * Real.smoothTransition (z / η)) + 0 = _
        ring)
    (fun z hz => by rw [A4z z hz, Real.sin_two_pi])
    (fun z hz => by rw [A4z z hz, Real.cos_two_pi])
    (fun j z _ => by rw [A4s, hφdef])
    (fun j z _ => by rw [A4s, hφdef])
    (IH hcs hφ hφ0 hφη hsub hθsub fun j => d j.succ)
  -- the cable is the product of its four stages
  have hU₂ := FramedTangleB.isProduct_graphBraid h₄ h₃ hu₂ hθ₄ hθ₃ hθu₂ d
    (fun i z hz => by
      induction i using Fin.cases with
      | zero => exact (V3z z hz).symm
      | succ j => exact (V3s j z hz).symm)
    (fun i z _ => rfl)
    (fun i z hz => by
      induction i using Fin.cases with
      | zero => rw [hθ₃z, A3z]
      | succ j => rw [hθ₃s, A3s j z hz])
    (fun i z hz => by
      induction i using Fin.cases with
      | zero => rw [hθ₃z, A3z]
      | succ j => rw [hθ₃s, A3s j z hz])
    (fun i z _ => rfl) (fun i z _ => rfl)
  have hU₁ := FramedTangleB.isProduct_graphBraid hu₂ h₂ hu₁ hθu₂ (isGraphFraming_zero η) hθu₁ d
    (fun i z hz => by
      induction i using Fin.cases with
      | zero => exact (V2z z hz).symm
      | succ j => exact (V2s j z hz).symm)
    (fun i z _ => rfl) (fun i z hz => by rw [A2 i z hz]) (fun i z hz => by rw [A2 i z hz])
    (fun i z _ => rfl) (fun i z _ => rfl)
  have hU₀ := FramedTangleB.isProduct_graphBraid hu₁ h₁ h hθu₁ (isGraphFraming_zero η) hθ d
    (fun i z hz => by
      induction i using Fin.cases with
      | zero => exact (V1z z hz).symm
      | succ j => exact (V1s j z hz).symm)
    (fun i z _ => rfl) (fun i z hz => by rw [A1 i z hz]) (fun i z hz => by rw [A1 i z hz])
    (fun i z _ => rfl) (fun i z _ => rfl)
  have hcl := G.isClassOf_comp c₁ (G.isClassOf_comp c₂ (G.isClassOf_comp c₃ c₄ hU₂) hU₁) hU₀
  -- the class of the four stages is the twist
  have e : G.real (twistHom (d 0 :: List.ofFn fun j => d j.succ)) =
      G.comp (G.wordClass _ hp₁) (G.comp (G.wordClass _ hp₂) (G.comp (G.wordClass _ hp₃)
        (G.tensor (strands [d 0]) (G.real (twistHom (List.ofFn fun j => d j.succ)))))) := by
    rw [← ofWord_twist_cons (d 0) _ hp₁ hp₂ hp₃, G.real_comp, G.real_comp, G.real_comp,
      G.real_ofWord, G.real_ofWord, G.real_ofWord]
    congr 3
    exact G.real_whiskerLeft (pt (d 0)) (twistHom (List.ofFn fun j => d j.succ))
  rw [List.ofFn_succ, e]
  exact hcl

/-- **The class of a cable turned once.** A cable of strands over points of the line `y = 0` is
turned rigidly about a vertical axis, with the phase `φ` going from `0` to a full turn, and
every strand carries the framing that turns with the cable. The class of this framed tangle is
the twist of the word of the cable. -/
theorem isClassOf_twistHom_spin {n : ℕ} {W H A : ℝ} {x : Fin n → ℝ} {φ : ℝ → ℝ}
    (hc : IsCableConfig W A x) (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ H = 2 * Real.pi)
    (h : IsGraphBraid W H (spinStrands A x fun _ => φ))
    (hθ : IsGraphFraming H fun _ : Fin n => φ) (d : Fin n → Bool) :
    (G.real (twistHom (List.ofFn d))).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  induction n generalizing W H A φ with
  | zero =>
    have hX : (h.tangle d).IsMorseWord [] :=
      h.isMorseWord_tangle d [] List.Pairwise.nil (fun e he => absurd he List.not_mem_nil)
        (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
        (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
        (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
        fun z _ _ i => i.elim0
    have hS := isClassOf_strands_of_isMorseWord_nil
      (T := FramedTangleB.graphBraid h hθ d) ⟨fun i => i.elim0, fun j => j.elim0⟩ hX
    have hb : (FramedTangleB.graphBraid h hθ d).botWord = [] := by
      show (h.tangle d).botWord = []
      rw [h.botWord_tangle_ofFn d fun i => i.elim0]
      simp
    rw [hb] at hS
    obtain ⟨l, hl⟩ : ∃ l : List Bool, l = List.ofFn d := ⟨_, rfl⟩
    rw [← hl]
    obtain rfl : l = [] := by
      rw [hl]
      simp
    exact (G.real_id (ofList [])).symm ▸ hS
  | succ n ih =>
    have hH := h.height_pos
    obtain ⟨W₁, W₂, A', x', rfl, hc', hA', hx₀', hsep', hW₁'⟩ :=
      exists_isCableConfig_separated n hc.width_pos
    obtain ⟨η, rfl⟩ : ∃ η : ℝ, H = η + η + η + η := ⟨H / 4, by ring⟩
    have hη : 0 < η := by linarith
    have hst : IsGraphBraid (W₁ + W₂) (η + η + η + η) (spinStrands A' x' (stagePhase η)) :=
      hc'.isGraphBraid hH (stagePhase_contDiff η)
        (fun i => by rw [stagePhase_zero, Real.sin_zero])
        (fun i => by rw [stagePhase_top hη, Real.sin_two_pi])
        fun i j hij z _ => Or.inr (hc'.abs_sub_ne hA' hij)
    have hθst : IsGraphFraming (η + η + η + η) (stageAngle η (n := n)) :=
      isGraphFraming_of_ends (stageAngle_contDiff η) (stageAngle_zero η)
        fun i => ⟨1, by rw [stageAngle_top hη]; simp⟩
    have hr : IsGraphBraid (W₁ + W₂) (η + η + η + η) (spinStrands A' x' fun _ => φ) :=
      hc'.isGraphBraid hH (fun _ => hφ) (fun _ => by rw [h0, Real.sin_zero])
        (fun _ => by rw [h1, Real.sin_two_pi]) fun i j _ z _ => Or.inl rfl
    have h1' : φ (η + η + η + η) = (1 : ℤ) * (2 * Real.pi) := by
      rw [h1]
      simp
    have i₁ : (FramedTangleB.graphBraid h hθ d).FreeEndIsotopic
        (FramedTangleB.graphBraid hr hθ d) :=
      FramedTangleB.freeEndIsotopic_spin hc hc' hH (fun _ => hφ) (fun _ => hφ) (fun _ => hφ)
        (fun _ => hφ) (fun _ => h0) (fun _ => h0) (fun _ => ⟨1, h1', h1'⟩) (fun _ => h0)
        (fun _ => h0) (fun _ => ⟨1, h1', h1'⟩) (fun u _ i j _ z _ => Or.inl rfl) d h hθ hr hθ
    have i₂ : (FramedTangleB.graphBraid hr hθ d).FreeEndIsotopic
        (FramedTangleB.graphBraid hst hθst d) :=
      FramedTangleB.freeEndIsotopic_spin hc' hc' hH (fun _ => hφ) (stagePhase_contDiff η)
        (fun _ => hφ) (stageAngle_contDiff η) (fun _ => h0) (stagePhase_zero η)
        (fun i => ⟨1, h1', by rw [stagePhase_top hη]; simp⟩) (fun _ => h0) (stageAngle_zero η)
        (fun i => ⟨1, h1', by rw [stageAngle_top hη]; simp⟩)
        (fun u _ i j hij z _ => Or.inr (by
          have e : ∀ a : ℝ, (1 - u) * a + u * a = a := fun a => by ring
          rw [e, e, e]
          exact hc'.abs_sub_ne hA' hij)) d hr hθ hst hθst
    exact (G.isClassOf_twistHom_staged hc' hA' hx₀' hsep' hW₁' hη
      (fun hc hφ h0 h1 h hθ d => ih hc hφ h0 h1 h hθ d) d hst hθst).of_freeEndIsotopic
      (i₁.trans i₂).symm

end FramedHom.Stacking

end TangleB
