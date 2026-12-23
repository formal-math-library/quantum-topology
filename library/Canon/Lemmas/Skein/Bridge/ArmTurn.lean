/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.StdCores
import Canon.Lemmas.Skein.Bridge.Angle
import Canon.Lemmas.Skein.Bridge.ChartMap
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RibbonPictures
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Turns of the two ribbons of a crossing about their cores

For two functions `A`, `B` of the lengthwise coordinates, the self-map `Skein.Bridge.armTurn A B`
of `ℝ³` rotates the plane across the middle line of each of the two ribbons of the standard
crossing, by the angle `A x` at the lengthwise coordinate `x` of the upper one and `B y` at `y`
of the lower one, and is the identity at distance `3/10` from the two middle lines.  It is a
diffeomorphism which keeps the standard ball, and it turns the upright ribbons about their
cores: by quarter turns they become the flat bands of the standard crossing.

## Main definitions and statements

* `Skein.Bridge.armTurn`: the map; `contDiff_armTurn_family`, `injective_armTurn`,
  `isLocalDiffeomorphAt_armTurn`.
* `Skein.Bridge.armTurn_overRibbon`, `Skein.Bridge.armTurn_underRibbon`: the turned ribbons.
* `Skein.Bridge.armTurn_eq_armTurn`: off the ball it depends on the angles beyond the ball only.
* `Skein.Bridge.thinRibbon_diff_crossBox`: off the box the smoothings agree with the crossing.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.Bridge

open KauffmanSphere

/-- The cut-off of a turn at the point `(u, w)` of the plane across a middle line: `1` within
distance `1/4` and `0` from distance `3/10` on. -/
def turnCutoff (u w : ℝ) : ℝ :=
  Real.smoothTransition ((9 / 100 - (u * u + w * w)) / (11 / 400))

/-- The cut-off is `1` within distance `1/4`. -/
theorem turnCutoff_eq_one {u w : ℝ} (h : u * u + w * w ≤ 1 / 16) : turnCutoff u w = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The cut-off vanishes from distance `3/10` on. -/
theorem turnCutoff_eq_zero {u w : ℝ} (h : 9 / 100 ≤ u * u + w * w) : turnCutoff u w = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The rotation of the plane across a middle line by the angle `θ`, in the first coordinate. -/
def turnFst (θ u w : ℝ) : ℝ := u * Real.cos θ + w * Real.sin θ

/-- The rotation of the plane across a middle line by the angle `θ`, in the second coordinate. -/
def turnSnd (θ u w : ℝ) : ℝ := -u * Real.sin θ + w * Real.cos θ

/-- A rotation keeps the distance from the middle line. -/
theorem turn_sq (θ u w : ℝ) :
    turnFst θ u w * turnFst θ u w + turnSnd θ u w * turnSnd θ u w = u * u + w * w := by
  simp only [turnFst, turnSnd]
  linear_combination (u * u + w * w) * Real.sin_sq_add_cos_sq θ

/-- The turn about the middle line of the upper ribbon. -/
def turnUpper (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, turnFst (A (p 0) * turnCutoff (p 1) (p 2 - hill (p 0))) (p 1) (p 2 - hill (p 0)),
    hill (p 0) + turnSnd (A (p 0) * turnCutoff (p 1) (p 2 - hill (p 0))) (p 1) (p 2 - hill (p 0))]

/-- The turn about the middle line of the lower ribbon. -/
def turnLower (B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[turnFst (B (p 1) * turnCutoff (p 0) (p 2 + hill (p 1))) (p 0) (p 2 + hill (p 1)), p 1,
    -hill (p 1) + turnSnd (B (p 1) * turnCutoff (p 0) (p 2 + hill (p 1))) (p 0) (p 2 + hill (p 1))]

/-- The turn about the middle lines of both ribbons. -/
def armTurn (A B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  turnLower B (turnUpper A p)

/-- A point of space is determined by its three coordinates. -/
private theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext k
  fin_cases k
  exacts [h0, h1, h2]

/-- Opposite turns about the upper middle line are inverse. -/
theorem turnUpper_neg (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnUpper (-A) (turnUpper A p) = p := by
  set θ := A (p 0) * turnCutoff (p 1) (p 2 - hill (p 0)) with hθ
  set u := p 1
  set w := p 2 - hill (p 0) with hw
  have hc : turnCutoff (turnFst θ u w) (turnSnd θ u w) = turnCutoff u w := by
    rw [turnCutoff, turn_sq]
    rfl
  have hs := Real.sin_sq_add_cos_sq θ
  refine ext3 rfl ?_ ?_
  · change turnFst (-A (p 0) * turnCutoff (turnFst θ u w) (hill (p 0) + turnSnd θ u w - hill (p 0)))
      (turnFst θ u w) (hill (p 0) + turnSnd θ u w - hill (p 0)) = p 1
    rw [add_sub_cancel_left, hc, neg_mul, ← hθ]
    simp only [turnFst, turnSnd, Real.cos_neg, Real.sin_neg]
    linear_combination u * hs
  · change hill (p 0) + turnSnd (-A (p 0) *
      turnCutoff (turnFst θ u w) (hill (p 0) + turnSnd θ u w - hill (p 0)))
      (turnFst θ u w) (hill (p 0) + turnSnd θ u w - hill (p 0)) = p 2
    rw [add_sub_cancel_left, hc, neg_mul, ← hθ]
    simp only [turnFst, turnSnd, Real.cos_neg, Real.sin_neg]
    linear_combination w * hs + hw

/-- Opposite turns about the lower middle line are inverse. -/
theorem turnLower_neg (B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnLower (-B) (turnLower B p) = p := by
  set θ := B (p 1) * turnCutoff (p 0) (p 2 + hill (p 1)) with hθ
  set u := p 0
  set w := p 2 + hill (p 1) with hw
  have hc : turnCutoff (turnFst θ u w) (turnSnd θ u w) = turnCutoff u w := by
    rw [turnCutoff, turn_sq]
    rfl
  have hs := Real.sin_sq_add_cos_sq θ
  refine ext3 ?_ rfl ?_
  · change turnFst (-B (p 1) *
      turnCutoff (turnFst θ u w) (-hill (p 1) + turnSnd θ u w + hill (p 1)))
      (turnFst θ u w) (-hill (p 1) + turnSnd θ u w + hill (p 1)) = p 0
    rw [neg_add_cancel_comm, hc, neg_mul, ← hθ]
    simp only [turnFst, turnSnd, Real.cos_neg, Real.sin_neg]
    linear_combination u * hs
  · change -hill (p 1) + turnSnd (-B (p 1) *
      turnCutoff (turnFst θ u w) (-hill (p 1) + turnSnd θ u w + hill (p 1)))
      (turnFst θ u w) (-hill (p 1) + turnSnd θ u w + hill (p 1)) = p 2
    rw [neg_add_cancel_comm, hc, neg_mul, ← hθ]
    simp only [turnFst, turnSnd, Real.cos_neg, Real.sin_neg]
    linear_combination w * hs + hw

/-- The turn is injective. -/
theorem injective_armTurn (A B : ℝ → ℝ) : Injective (armTurn A B) :=
  (LeftInverse.injective (turnLower_neg B)).comp (LeftInverse.injective (turnUpper_neg A))

/-- A smooth family of turns is smooth in the parameter and the point. -/
theorem contDiff_armTurn_family {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      armTurn (fun x => q.1 * A x) (fun y => q.1 * B y) q.2 := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => turnCutoff x.1 x.2 :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_fst.mul contDiff_fst).add
        (contDiff_snd.mul contDiff_snd))).div_const _)
  have hU : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (q.1, turnUpper (fun x => q.1 * A x) q.2) := by
    have hw := (hp 2).sub (contDiff_hill.comp (hp 0))
    have hθ := (contDiff_fst.mul (hA.comp (hp 0))).mul (hc.comp ((hp 1).prodMk hw))
    refine contDiff_fst.prodMk (contDiff_euclidean.2 fun k => ?_)
    fin_cases k
    · exact hp 0
    · exact ((hp 1).mul (Real.contDiff_cos.comp hθ)).add (hw.mul (Real.contDiff_sin.comp hθ))
    · exact (contDiff_hill.comp (hp 0)).add
        (((hp 1).neg.mul (Real.contDiff_sin.comp hθ)).add (hw.mul (Real.contDiff_cos.comp hθ)))
  have hL : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      turnLower (fun y => q.1 * B y) q.2 := by
    have hw := (hp 2).add (contDiff_hill.comp (hp 1))
    have hθ := (contDiff_fst.mul (hB.comp (hp 1))).mul (hc.comp ((hp 0).prodMk hw))
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact ((hp 0).mul (Real.contDiff_cos.comp hθ)).add (hw.mul (Real.contDiff_sin.comp hθ))
    · exact hp 1
    · exact (contDiff_hill.comp (hp 1)).neg.add
        (((hp 0).neg.mul (Real.contDiff_sin.comp hθ)).add (hw.mul (Real.contDiff_cos.comp hθ)))
  exact hL.comp hU

/-- A turn is smooth. -/
theorem contDiff_armTurn {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (armTurn A B) := by
  have h := (contDiff_armTurn_family hA hB).comp (contDiff_const (c := (1 : ℝ)).prodMk contDiff_id)
  simpa [Function.comp_def] using h

/-- A turn is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_armTurn {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (p : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (armTurn A B) p := by
  have h0 : ∀ q, turnUpper (fun _ => 0) q = q := fun q => by
    refine ext3 rfl ?_ ?_ <;> simp [turnUpper, turnFst, turnSnd]
  have h0' : ∀ q, turnLower (fun _ => 0) q = q := fun q => by
    refine ext3 ?_ rfl ?_ <;> simp [turnLower, turnFst, turnSnd]
  have hinv : ContDiff ℝ ∞ fun q => turnUpper (-A) (turnLower (-B) q) := by
    have hu : ContDiff ℝ ∞ (turnUpper (-A)) := by
      rw [show turnUpper (-A) = armTurn (-A) fun _ => 0 from
        funext fun q => (h0' _).symm]
      exact contDiff_armTurn hA.neg contDiff_const
    have hl : ContDiff ℝ ∞ (turnLower (-B)) := by
      rw [show turnLower (-B) = armTurn (fun _ => 0) (-B) from
        funext fun q => by rw [armTurn, h0]]
      exact contDiff_armTurn contDiff_const hB.neg
    exact hu.comp hl
  let Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toFun := armTurn A B
      invFun := fun q => turnUpper (-A) (turnLower (-B) q)
      left_inv := fun q => by
        change turnUpper (-A) (turnLower (-B) (turnLower B (turnUpper A q))) = q
        rw [turnLower_neg, turnUpper_neg]
      right_inv := fun q => by
        have h1 := turnUpper_neg (-A) (turnLower (-B) q)
        rw [neg_neg] at h1
        have h2 := turnLower_neg (-B) q
        rw [neg_neg] at h2
        change turnLower B (turnUpper A (turnUpper (-A) (turnLower (-B) q))) = q
        rw [h1, h2]
      contMDiff_toFun := (contDiff_armTurn hA hB).contMDiff
      contMDiff_invFun := hinv.contMDiff }
  exact Φ.isLocalDiffeomorph p

/-! ### The support -/

/-- A coordinate at distance less than `3/10` from the middle line. -/
private theorem abs_le_of_sq_lt {u w : ℝ} (h : u * u + w * w < 9 / 100) : |u| ≤ 3 / 10 :=
  abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg w]) (by norm_num)

/-- Where the angle vanishes or far from the middle line the upper turn is the identity. -/
theorem turnUpper_eq_self {A : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : A (p 0) = 0 ∨ 9 / 100 ≤ p 1 * p 1 + (p 2 - hill (p 0)) * (p 2 - hill (p 0))) :
    turnUpper A p = p := by
  have hθ : A (p 0) * turnCutoff (p 1) (p 2 - hill (p 0)) = 0 := by
    rcases h with h | h
    · rw [h, zero_mul]
    · rw [turnCutoff_eq_zero h, mul_zero]
  refine ext3 rfl ?_ ?_ <;> simp [turnUpper, turnFst, turnSnd, hθ]

/-- Where the angle vanishes or far from the middle line the lower turn is the identity. -/
theorem turnLower_eq_self {B : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : B (p 1) = 0 ∨ 9 / 100 ≤ p 0 * p 0 + (p 2 + hill (p 1)) * (p 2 + hill (p 1))) :
    turnLower B p = p := by
  have hθ : B (p 1) * turnCutoff (p 0) (p 2 + hill (p 1)) = 0 := by
    rcases h with h | h
    · rw [h, zero_mul]
    · rw [turnCutoff_eq_zero h, mul_zero]
  refine ext3 ?_ rfl ?_ <;> simp [turnLower, turnFst, turnSnd, hθ]

/-- The upper turn keeps the first coordinate and, where it moves a point, this point is near
the middle line. -/
theorem turnUpper_cases (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnUpper A p = p ∨ (A (p 0) ≠ 0 ∧ |p 1| ≤ 3 / 10 ∧ |p 2| ≤ 13 / 10 ∧
      turnUpper A p 0 = p 0 ∧ |turnUpper A p 1| ≤ 3 / 10 ∧ |turnUpper A p 2| ≤ 13 / 10) := by
  by_cases h : A (p 0) = 0 ∨ 9 / 100 ≤ p 1 * p 1 + (p 2 - hill (p 0)) * (p 2 - hill (p 0))
  · exact Or.inl (turnUpper_eq_self h)
  rw [not_or, not_le] at h
  obtain ⟨hA, h⟩ := h
  have hz : ∀ w : ℝ, |w| ≤ 3 / 10 → |hill (p 0) + w| ≤ 13 / 10 := fun w hw => by
    have := abs_le.1 hw
    exact abs_le.2 ⟨by linarith [hill_nonneg (p 0)], by linarith [hill_le_one (p 0)]⟩
  have h' := turn_sq (A (p 0) * turnCutoff (p 1) (p 2 - hill (p 0))) (p 1) (p 2 - hill (p 0))
  refine Or.inr ⟨hA, abs_le_of_sq_lt h, ?_, rfl, abs_le_of_sq_lt (h'.trans_lt h),
    hz _ (abs_le_of_sq_lt (by rw [add_comm, h']; exact h))⟩
  have := hz _ (abs_le_of_sq_lt (by rw [add_comm]; exact h))
  rwa [add_sub_cancel] at this

/-- The lower turn keeps the second coordinate and, where it moves a point, this point is near
the middle line. -/
theorem turnLower_cases (B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnLower B p = p ∨ (B (p 1) ≠ 0 ∧ |p 0| ≤ 3 / 10 ∧ |p 2| ≤ 13 / 10 ∧
      turnLower B p 1 = p 1 ∧ |turnLower B p 0| ≤ 3 / 10 ∧ |turnLower B p 2| ≤ 13 / 10) := by
  by_cases h : B (p 1) = 0 ∨ 9 / 100 ≤ p 0 * p 0 + (p 2 + hill (p 1)) * (p 2 + hill (p 1))
  · exact Or.inl (turnLower_eq_self h)
  rw [not_or, not_le] at h
  obtain ⟨hB, h⟩ := h
  have hz : ∀ w : ℝ, |w| ≤ 3 / 10 → |-hill (p 1) + w| ≤ 13 / 10 := fun w hw => by
    have := abs_le.1 hw
    exact abs_le.2 ⟨by linarith [hill_le_one (p 1)], by linarith [hill_nonneg (p 1)]⟩
  have h' := turn_sq (B (p 1) * turnCutoff (p 0) (p 2 + hill (p 1))) (p 0) (p 2 + hill (p 1))
  refine Or.inr ⟨hB, abs_le_of_sq_lt h, ?_, rfl, abs_le_of_sq_lt (h'.trans_lt h),
    hz _ (abs_le_of_sq_lt (by rw [add_comm, h']; exact h))⟩
  have := hz _ (abs_le_of_sq_lt (by rw [add_comm]; exact h))
  rwa [show -hill (p 1) + (p 2 + hill (p 1)) = p 2 by ring] at this

/-- Outside the cube of half side `4` a turn with angles supported in `[-4, 4]` is the
identity. -/
theorem armTurn_eq_self_of_notMem {A B : ℝ → ℝ} (hA : ∀ x, 4 ≤ |x| → A x = 0)
    (hB : ∀ y, 4 ≤ |y| → B y = 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ centredCube 4) :
    armTurn A B p = p := by
  have hU : turnUpper A p = p := by
    rcases turnUpper_cases A p with h | ⟨h0, h1, h2, -⟩
    · exact h
    refine absurd (fun k => ?_) hp
    fin_cases k
    · exact le_of_not_ge fun h => h0 (hA _ h)
    · exact h1.trans (by norm_num)
    · exact h2.trans (by norm_num)
  rw [armTurn, hU]
  rcases turnLower_cases B p with h | ⟨h1, h0, h2, -⟩
  · exact h
  refine absurd (fun k => ?_) hp
  fin_cases k
  · exact h0.trans (by norm_num)
  · exact le_of_not_ge fun h => h1 (hB _ h)
  · exact h2.trans (by norm_num)

/-- The upper turn keeps the standard ball. -/
theorem turnUpper_mem_standardBall_iff (A : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnUpper A p ∈ standardBall ↔ p ∈ standardBall := by
  rcases turnUpper_cases A p with h | ⟨-, h1, h2, h0, h1', h2'⟩
  · rw [h]
  rw [mem_standardBall_iff, mem_standardBall_iff, h0]
  constructor <;> rintro ⟨h, -, -⟩ <;> exact ⟨h, by linarith, by linarith⟩

/-- The lower turn keeps the standard ball. -/
theorem turnLower_mem_standardBall_iff (B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    turnLower B p ∈ standardBall ↔ p ∈ standardBall := by
  rcases turnLower_cases B p with h | ⟨-, h0, h2, h1, h0', h2'⟩
  · rw [h]
  rw [mem_standardBall_iff, mem_standardBall_iff, h1]
  constructor <;> rintro ⟨-, h, -⟩ <;> exact ⟨by linarith, h, by linarith⟩

/-- The turn keeps the standard ball. -/
theorem armTurn_mem_standardBall_iff (A B : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    armTurn A B p ∈ standardBall ↔ p ∈ standardBall := by
  rw [armTurn, turnLower_mem_standardBall_iff, turnUpper_mem_standardBall_iff]

/-- **Off the ball the turn depends only on the angles beyond the ball.** -/
theorem armTurn_eq_armTurn {A B A' B' : ℝ → ℝ} (hA : ∀ x, 3 ≤ |x| → A x = A' x)
    (hB : ∀ y, 3 ≤ |y| → B y = B' y) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ standardBall) :
    armTurn A B p = armTurn A' B' p := by
  have hU : turnUpper A p = turnUpper A' p := by
    by_cases h : 3 ≤ |p 0|
    · simp [turnUpper, hA _ h]
    have hfix : ∀ C : ℝ → ℝ, turnUpper C p = p := fun C => by
      rcases turnUpper_cases C p with h' | ⟨-, h1, h2, -⟩
      · exact h'
      exact absurd ((mem_standardBall_iff p).2 ⟨(not_le.1 h).le, by linarith, by linarith⟩) hp
    rw [hfix, hfix]
  have hp' : turnUpper A' p ∉ standardBall := fun h =>
    hp ((turnUpper_mem_standardBall_iff A' p).1 h)
  rw [armTurn, armTurn, hU]
  set q := turnUpper A' p
  by_cases h : 3 ≤ |q 1|
  · simp [turnLower, hB _ h]
  have hfix : ∀ C : ℝ → ℝ, turnLower C q = q := fun C => by
    rcases turnLower_cases C q with h' | ⟨-, h0, h2, -⟩
    · exact h'
    exact absurd ((mem_standardBall_iff q).2 ⟨by linarith, (not_le.1 h).le, by linarith⟩) hp'
  rw [hfix, hfix]

/-- The turn is the identity on the box where its angles vanish. -/
theorem armTurn_eq_self_of_mem_crossBox {A B : ℝ → ℝ} (hA : ∀ x, |x| ≤ 5 / 2 → A x = 0)
    (hB : ∀ y, |y| ≤ 5 / 2 → B y = 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossBox) :
    armTurn A B p = p := by
  rw [mem_crossBox_iff] at hp
  rw [armTurn, turnUpper_eq_self (Or.inl (hA _ hp.1)), turnLower_eq_self (Or.inl (hB _ hp.2.1))]

/-! ### The turned ribbons -/

/-- The middle lines of the two ribbons are apart: a point near one of them is far from the
other. -/
private theorem far_of_near {x u w : ℝ} (hu : |u| ≤ 1 / 4) (hw : |w| ≤ 1 / 4) :
    9 / 100 ≤ x * x + (hill x + w + hill u) * (hill x + w + hill u) := by
  have hu' : u * u ≤ 1 / 16 := by nlinarith [abs_mul_abs_self u, abs_nonneg u]
  have h1 : 1 / 2 ≤ hill u := half_le_hill_of_le (by linarith)
  by_cases hx : 9 / 100 ≤ x * x
  · nlinarith [mul_self_nonneg (hill x + w + hill u)]
  have h2 : 1 / 2 ≤ hill x := half_le_hill_of_le (by linarith)
  have h3 : 3 / 4 ≤ hill x + w + hill u := by linarith [(abs_le.1 hw).1]
  nlinarith [mul_self_nonneg x]
where
  /-- The hill is at least `1/2` near `0`. -/
  half_le_hill_of_le {x : ℝ} (h : x * x ≤ 1 / 2) : 1 / 2 ≤ hill x := by
    have h1 : Real.smoothTransition (1 / 2) = 1 / 2 := by
      have hpos := expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      unfold Real.smoothTransition
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      field_simp
      ring
    rw [← h1]
    exact Real.smoothTransition.monotone (by linarith)

/-- **The turned upper ribbon.** -/
theorem armTurn_overRibbon (A B : ℝ → ℝ) (x : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    armTurn A B (overRibbon (x, s)) =
      !₂[x, s / 4 * Real.sin (A x), hill x + s / 4 * Real.cos (A x)] := by
  have hs4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hc : turnCutoff 0 (s / 4) = 1 :=
    turnCutoff_eq_one (by nlinarith [abs_mul_abs_self (s / 4), abs_nonneg (s / 4)])
  have e : turnUpper A (overRibbon (x, s)) =
      !₂[x, s / 4 * Real.sin (A x), hill x + s / 4 * Real.cos (A x)] := by
    refine ext3 rfl ?_ ?_ <;>
      simp [turnUpper, turnFst, turnSnd, overRibbon, add_sub_cancel_left, hc]
  rw [armTurn, e]
  refine turnLower_eq_self (Or.inr ?_)
  have hb : ∀ z : ℝ, |z| ≤ 1 → |s / 4 * z| ≤ 1 / 4 := fun z hz => by
    rw [abs_mul]
    calc |s / 4| * |z| ≤ 1 / 4 * 1 := mul_le_mul hs4 hz (abs_nonneg z) (by norm_num)
      _ = 1 / 4 := mul_one _
  exact far_of_near (hb _ (Real.abs_sin_le_one _)) (hb _ (Real.abs_cos_le_one _))

/-- **The turned lower ribbon.** -/
theorem armTurn_underRibbon (A B : ℝ → ℝ) (y : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    armTurn A B (underRibbon (y, s)) =
      !₂[s / 4 * Real.sin (B y), y, -hill y + s / 4 * Real.cos (B y)] := by
  have hs4 : |s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have hc : turnCutoff 0 (s / 4) = 1 :=
    turnCutoff_eq_one (by nlinarith [abs_mul_abs_self (s / 4), abs_nonneg (s / 4)])
  have e0 : turnUpper A (underRibbon (y, s)) = underRibbon (y, s) := by
    refine turnUpper_eq_self (Or.inr ?_)
    have h := far_of_near (x := y) (u := 0) (w := -(s / 4)) (by norm_num)
      (by rwa [abs_neg])
    simp only [underRibbon, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h
  rw [armTurn, e0]
  refine ext3 ?_ rfl ?_ <;>
    simp [turnLower, turnFst, turnSnd, underRibbon, hc]

/-- Off the box the two smoothings are the crossing. -/
theorem thinRibbon_diff_crossBox {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {w : ℝ} (hw : w ≤ 1) :
    (thinRibbon w C ∩ standardBall) \ crossBox = (thinCrossing w ∩ standardBall) \ crossBox := by
  ext p
  simp only [mem_sdiff, mem_inter_iff, mem_standardBall_iff, mem_crossBox_iff]
  refine and_congr_left fun hbox => and_congr_left fun _ => ?_
  have hz : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → |p 2 - h| ≤ w / 4 ∨ |p 2 + h| ≤ w / 4 → |p 2| ≤ 5 / 2 := by
    rintro h h0 h1 (hp | hp) <;> have := abs_le.1 hp <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have key : |p 2| ≤ 5 / 2 → ¬(|p 0| ≤ 2 ∧ |p 1| ≤ 2) := fun h2 h =>
    hbox ⟨by linarith [h.1], by linarith [h.2], h2⟩
  have hoff : |p 2| ≤ 5 / 2 → ∀ {a b : ℝ}, (|a| = |b| ↔ p 0 = 0 ∨ p 1 = 0) →
      ¬(|a| ≤ 2 ∧ |b| ≤ 2) → (|a| = smoothAbs b ↔ p 0 = 0 ∨ p 1 = 0) := fun _ {a b} hab h =>
    (Skein.Bigon.abs_eq_smoothAbs_iff_off h).trans hab
  have harcs : |p 2| ≤ 5 / 2 → (!₂[p 0, p 1, 0] ∈ C ↔ p 0 = 0 ∨ p 1 = 0) := by
    intro h2
    have hne : ¬(|p 1 - p 0| ≤ 2 ∧ |p 0 + p 1| ≤ 2) := fun h => key h2 (by
      have := abs_le.1 h.1
      have := abs_le.1 h.2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩)
    rcases hC with rfl | rfl
    · refine (show (!₂[p 0, p 1, 0] ∈ zeroArcs ↔ |p 1 - p 0| = smoothAbs (p 0 + p 1)) by
        simp [zeroArcs]).trans (hoff h2 ?_ hne)
      rw [abs_eq_abs]
      constructor <;> rintro (h | h) <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
    · refine (show (!₂[p 0, p 1, 0] ∈ inftyArcs ↔ |p 0 + p 1| = smoothAbs (p 1 - p 0)) by
        simp [inftyArcs]).trans (hoff h2 ?_ fun h => hne ⟨h.2, h.1⟩)
      rw [abs_eq_abs]
      constructor <;> rintro (h | h) <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  constructor
  · rintro ⟨h2, hmem⟩
    have h2' : |p 2| ≤ 5 / 2 := by linarith
    have hbig := key h2'
    rcases (harcs h2').1 hmem with h | h
    · have h1 : 1 ≤ |p 1| := by
        by_contra hlt
        exact hbig ⟨by rw [h]; norm_num, by linarith [not_le.1 hlt]⟩
      exact Or.inr ⟨h, by rw [hill_of_one_le h1, add_zero]; exact h2⟩
    · have h1 : 1 ≤ |p 0| := by
        by_contra hlt
        exact hbig ⟨by linarith [not_le.1 hlt], by rw [h]; norm_num⟩
      exact Or.inl ⟨h, by rw [hill_of_one_le h1, sub_zero]; exact h2⟩
  · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
    · have h2' := hz _ (hill_nonneg _) (hill_le_one _) (Or.inl h2)
      have h1 : 1 ≤ |p 0| := by
        by_contra hlt
        exact key h2' ⟨by linarith [not_le.1 hlt], by rw [h]; norm_num⟩
      rw [hill_of_one_le h1, sub_zero] at h2
      exact ⟨h2, (harcs h2').2 (Or.inr h)⟩
    · have h2' := hz _ (hill_nonneg _) (hill_le_one _) (Or.inr h2)
      have h1 : 1 ≤ |p 1| := by
        by_contra hlt
        exact key h2' ⟨by rw [h]; norm_num, by linarith [not_le.1 hlt]⟩
      rw [hill_of_one_le h1, add_zero] at h2
      exact ⟨h2, (harcs h2').2 (Or.inl h)⟩

end Skein.Bridge
