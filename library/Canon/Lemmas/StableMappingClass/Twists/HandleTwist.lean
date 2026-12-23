/-
The twist of a handle on the free group of the surface.
-/
import Canon.Lemmas.StableMappingClass.Twists.Chain

/-!
# The twist of a handle

The lower twist round the points after the first twist of the `k`-th handle acts on that handle
alone, and its conjugate by that twist is the twist `a k ↦ a k b k`.

## Main definitions

* `StableMappingClass.Twists.handleTwist g k`: the twist.

## Main results

* `StableMappingClass.Twists.handleTwist_of`: the formula.
-/

namespace StableMappingClass.Twists

open Surface Surface.Johnson Torelli

variable {g : ℕ}

/-- The lower twist of the points after the `k`-th handle acts on that handle alone. -/
theorem lowerTwist_tail_of (k : Fin g) (x : Fin g ⊕ Fin g) :
    (lowerTwist g (2 * k + 1) (g - k) : MulAut (HandleFree g)) (FreeGroup.of x) =
      if x = .inl k then genA k * genB k * genA k else if x = .inr k then (genA k)⁻¹
      else FreeGroup.of x := by
  have hk := k.2
  have hb : 2 * (k : ℕ) + 1 + 2 * (g - k) = 2 * g + 1 := by omega
  set P := stdPoints g with hP
  set A := aPrefix g k with hA
  set z := A * genA k * genB k * A⁻¹ with hz
  have hPk : P (2 * (k : ℕ)) = A * genA k * genB k := by
    rw [hP, stdPoints_even, aPrefix, handleA_coe, handleB_coe, ← hA]
  have hz' : lowerWord P (2 * (k : ℕ) + 1) (g - k) = z := by
    have h := upperWord_stdPoints_top g
    rw [show g + 1 = (k : ℕ) + (g - k + 1) by omega, upperWord_add, upperWord_stdPoints hk.le,
      zero_add, upperWord_succ', hb, stdPoints_last, ← hA, ← hP, hPk] at h
    have h' : A * ((A * genA k * genB k)⁻¹ * lowerWord P (2 * (k : ℕ) + 1) (g - k)) = 1 := by
      rw [← mul_left_inj (surfaceRelator g), one_mul]
      rw [← mul_assoc] at h
      exact h
    rw [hz, ← mul_left_cancel_iff (a := A * (A * genA k * genB k)⁻¹), mul_assoc, h']
    group
  rw [lowerTwist, dif_pos (by omega), Move.aut_of]
  show generatorImages g (shiftPoints (2 * (k : ℕ) + 1) (2 * (g - k))
    (fun P => lowerWord P (2 * (k : ℕ) + 1) (g - k) ^ (1 : ℤ)) (fun _ => 1) P) x = _
  obtain ⟨T, hT⟩ : ∃ T, T = shiftPoints (2 * (k : ℕ) + 1) (2 * (g - k))
    (fun P => lowerWord P (2 * (k : ℕ) + 1) (g - k) ^ (1 : ℤ)) (fun _ => 1) P := ⟨_, rfl⟩
  rw [← hT]
  have hin : ∀ j, 2 * (k : ℕ) + 1 ≤ j → j < 2 * g + 1 → T j = z * P j := fun j h h' => by
    rw [hT, shiftPoints_inside _ h (by omega), hz', zpow_one, mul_one]
  have hout : ∀ j ≤ 2 * (k : ℕ), T j = P j := fun j h => by
    rw [hT, shiftPoints_outside _ (by omega)]
  have hu : ∀ l ≤ g, upperWord T 0 l =
      if l ≤ k then upperWord P 0 l else z * upperWord P 0 l := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      rw [upperWord_succ, upperWord_succ, ih (by omega), zero_add]
      rcases lt_trichotomy l (k : ℕ) with h | rfl | h
      · rw [if_pos h.le, if_pos (by omega), hout _ (by omega), hout _ (by omega)]
      · rw [if_pos le_rfl, if_neg (by omega), hout _ le_rfl, hin _ le_rfl (by omega),
          upperWord_stdPoints hk.le, ← hA, hz, hPk]
        group
      · rw [if_neg (by omega), if_neg (by omega), hin _ (by omega) (by omega),
          hin _ (by omega) (by omega)]
        group
  have hc : upperWord T 0 g * (T (2 * g))⁻¹ = 1 := by
    rw [hu g le_rfl, if_neg (by omega), hin _ (by omega) (by omega), upperWord_stdPoints le_rfl,
      hP, stdPoints_two_mul]
    group
  have e := generatorImages_stdPoints x
  rcases x with l | l <;> rcases lt_trichotomy (l : ℕ) (k : ℕ) with h | h | h
  all_goals simp only [generatorImages, Sum.elim_inl, Sum.elim_inr, hc, mul_one] at e ⊢
  · rw [if_neg (by simp; omega), hout _ (by omega), hout _ (by omega)]
    simpa using e
  · obtain rfl := Fin.ext h
    rw [if_pos rfl, hout _ le_rfl, hin _ le_rfl (by omega), hP, stdPoints_odd hk.ne, ← hP,
      handleA_coe, hPk, hz]
    group
  · rw [if_neg (by simp; omega), hin _ (by omega) (by omega), hin _ (by omega) (by omega)]
    simp [← mul_assoc] at e ⊢
    exact e
  all_goals
    simp only [upperWord_stdPoints le_rfl, stdPoints_two_mul, mul_inv_cancel, mul_one] at e
  · rw [if_neg (by simp), if_neg (by simp; omega), hu _ l.2, if_pos (by omega), hout _ (by omega)]
    exact e
  · obtain rfl := Fin.ext h
    rw [if_neg (by simp), if_pos rfl, hu _ l.2, if_neg (by omega), hout _ le_rfl, hP,
      upperWord_stdPoints (g := g) (k := (l : ℕ) + 1) l.2, ← hP, aPrefix, handleA_coe, ← hA, hPk,
      hz]
    group
  · rw [if_neg (by simp), if_neg (by simp; omega), hu _ l.2, if_neg (by omega),
      hin _ (by omega) (by omega), mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact e

/-- **The twist `a k ↦ a k b k` of a handle.** -/
def handleTwist (g k : ℕ) : wordStabilizer g :=
  chainTwist g (2 * k) * lowerTwist g (2 * k + 1) (g - k) * (chainTwist g (2 * k))⁻¹

/-- The twist of a handle sends `a k` to `a k b k` and fixes the other generators. -/
theorem handleTwist_of (k : Fin g) (x : Fin g ⊕ Fin g) :
    (handleTwist g k : MulAut (HandleFree g)) (FreeGroup.of x) =
      if x = .inl k then genA k * genB k else FreeGroup.of x := by
  set σ : MulAut (HandleFree g) := ↑(chainTwist g (2 * (k : ℕ)))
  set D : MulAut (HandleFree g) := ↑(lowerTwist g (2 * (k : ℕ) + 1) (g - k))
  have hσ : ∀ y, σ (FreeGroup.of y) = if y = .inr k then genB k * (genA k)⁻¹
      else FreeGroup.of y := chainTwist_even k
  have hD : ∀ y, D (FreeGroup.of y) = if y = .inl k then genA k * genB k * genA k
      else if y = .inr k then (genA k)⁻¹ else FreeGroup.of y := lowerTwist_tail_of k
  have hinv : ∀ y, σ⁻¹ (FreeGroup.of y) = if y = .inr k then genB k * genA k
      else FreeGroup.of y := fun y => σ.injective (by
    rw [MulAut.apply_inv_self]
    split_ifs with h
    · rw [map_mul, hσ (.inr k), hσ (.inl k), if_pos rfl, if_neg (by simp), inv_mul_cancel_right, h]
    · rw [hσ, if_neg h])
  show σ (D (σ⁻¹ (FreeGroup.of x))) = _
  rw [hinv]
  rcases x with l | l <;> rcases eq_or_ne l k with rfl | hl
  all_goals simp [*, mul_assoc]

end StableMappingClass.Twists
