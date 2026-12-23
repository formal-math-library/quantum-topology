/-
The height by which a strip is squashed onto a seam, with an offset near a corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FlatFunctions
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Profile

/-!
# Squashing a strip onto a seam

A height `a` on one side of a seam and an offset `θ` in `[0, 1]` give, for a width `ε`, a height
`squashHeight ε a θ` which is not negative, is flat, is `a` for `4 ε ≤ a`, is zero for
`a ≤ -ε` and offset zero, and is at least `2 ε` for offset one.  Pulling back by these heights
regularises forms of moderate growth along the seam; the offset keeps clear of a corner.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.squash`: zero up to `1 / 2`, the identity from `1` on.
* `QuantisationTheory.BVBFV.SeamRegularisation.squashHeight`: the height.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isFlat_squashHeight`
* `QuantisationTheory.BVBFV.SeamRegularisation.squashHeight_of_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.two_mul_le_squashHeight`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Zero up to `1 / 2` and the identity from `1` on. -/
def squash (x : ℝ) : ℝ :=
  x * Real.smoothTransition (2 * x - 1)

theorem squash_of_one_le {x : ℝ} (hx : 1 ≤ x) : squash x = x := by
  rw [squash, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem squash_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : squash x = 0 := by
  rw [squash, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- It is flat on the positive half-line and beyond, where it vanishes. -/
theorem isFlat_squash : IsFlat univ squash := by
  set q : ℝ → ℝ := fun x => (x * Real.smoothTransition (4 * x - 1) +
      (1 - Real.smoothTransition (4 * x - 1))) /
    (expNegInvGlue (2 * x - 1) + expNegInvGlue (1 - (2 * x - 1)))
  have hq : ContDiff ℝ ∞ q := by
    refine ContDiff.div ?_ ?_ fun x => (Real.smoothTransition.pos_denom (2 * x - 1)).ne'
    · fun_prop
    · fun_prop
  have hq0 : ∀ x, 0 < q x := fun x => by
    refine div_pos ?_ (Real.smoothTransition.pos_denom _)
    rcases le_or_gt (4 * x - 1) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h]
      simp
    · have h1 := Real.smoothTransition.pos_of_pos h
      have h2 := Real.smoothTransition.le_one (4 * x - 1)
      nlinarith
  have hflat : IsFlat univ (expNegInvGlue ∘ fun x : ℝ => 2 * x - 1) :=
    isFlat_expNegInvGlue.comp isOpen_univ isOpen_univ (by fun_prop) (mapsTo_univ _ _)
  refine (?_ : q * (expNegInvGlue ∘ fun x : ℝ => 2 * x - 1) = squash) ▸
    hflat.mul_pos isOpen_univ hq.contDiffOn fun x _ => hq0 x
  funext x
  rcases le_or_gt x (1 / 2) with h | h
  · simp [squash, Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith),
      expNegInvGlue.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith)]
  · simp only [Pi.mul_apply, Function.comp_apply, q, squash,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * x - 1 by linarith)]
    rw [Real.smoothTransition]
    ring

/-- Where the offset acts. -/
def offsetWeight (a : ℝ) : ℝ :=
  1 - Real.smoothTransition (a - 3)

/-- The height of width one. -/
def unitSquashHeight (p : ℝ × ℝ) : ℝ :=
  squash ((profile 1 p.1 + p.1) / 2 + 2 * p.2 * offsetWeight p.1)

/-- The height of width `ε` at the height `a` with offset `θ`. -/
def squashHeight (ε a θ : ℝ) : ℝ :=
  ε * unitSquashHeight (a / ε, θ)

/-- **The height is flat**, jointly in width, height and offset. -/
theorem isFlat_squashHeight :
    IsFlat {p : ℝ × ℝ × ℝ | 0 < p.1} fun p => squashHeight p.1 p.2.1 p.2.2 := by
  have hV : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      (profile 1 (p.2.1 / p.1) + p.2.1 / p.1) / 2 + 2 * p.2.2 * offsetWeight (p.2.1 / p.1))
      {p : ℝ × ℝ × ℝ | 0 < p.1} := by
    have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1 / p.1) {p : ℝ × ℝ × ℝ | 0 < p.1} :=
      (contDiff_snd.fst).contDiffOn.div contDiff_fst.contDiffOn fun p hp => ne_of_gt hp
    exact ((((contDiff_profile 1).comp_contDiffOn hd).add hd).div_const 2).add
      ((contDiff_const.mul contDiff_snd.snd).contDiffOn.mul (contDiffOn_const.sub
        (Real.smoothTransition.contDiff.comp_contDiffOn (hd.sub contDiffOn_const))))
  exact (isFlat_squash.comp hV isOpen_univ harg (mapsTo_univ _ _)).mul_pos hV
    contDiff_fst.contDiffOn fun p hp => hp

/-- It is not negative. -/
theorem squashHeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (a θ : ℝ) : 0 ≤ squashHeight ε a θ :=
  mul_nonneg hε (isFlat_squash.2.1 _ trivial)

/-- Beyond four widths the height is kept, whatever the offset. -/
theorem squashHeight_of_le {ε a : ℝ} (hε : 0 < ε) (ha : 4 * ε ≤ a) (θ : ℝ) :
    squashHeight ε a θ = a := by
  have h4 : 4 ≤ a / ε := (le_div_iff₀ hε).2 ha
  have hp : profile 1 (a / ε) = a / ε := by
    rw [profile_of_le_abs one_pos (by rw [abs_of_nonneg] <;> linarith), abs_of_nonneg]
    linarith
  rw [squashHeight, unitSquashHeight, hp, offsetWeight,
    Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero,
    squash_of_one_le (by linarith)]
  field_simp
  ring

/-- **With offset one the height stays two widths away from the seam.** -/
theorem two_mul_le_squashHeight {ε : ℝ} (hε : 0 < ε) (a : ℝ) : 2 * ε ≤ squashHeight ε a 1 := by
  have key : 2 ≤ (profile 1 (a / ε) + a / ε) / 2 + 2 * 1 * offsetWeight (a / ε) := by
    have h0 := abs_le_profile one_pos (a / ε)
    rcases le_or_gt (a / ε) 3 with h | h
    · rw [offsetWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith [neg_abs_le (a / ε)]
    · have h2 := Real.smoothTransition.le_one (a / ε - 3)
      rw [offsetWeight]
      nlinarith [le_abs_self (a / ε)]
  rw [squashHeight, unitSquashHeight, squash_of_one_le (by linarith), mul_comm]
  exact mul_le_mul_of_nonneg_left key hε.le

end QuantisationTheory.BVBFV.SeamRegularisation
