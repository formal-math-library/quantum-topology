/-
The chain twists on the generators.
-/
import Canon.Lemmas.StableMappingClass.Twists.Catalogue

/-!
# The chain on the generators

With `u k = (a k)⁻¹ (b k)⁻¹ a (k + 1) b (k + 1)`, the even chain twist `2 k` sends `b k` to
`b k (a k)⁻¹`, the odd one `2 k + 1` sends `a k`, `a (k + 1)`, `b k`, `b (k + 1)` to `a k u⁻¹`,
`u a (k + 1)`, `u b k`, `b (k + 1) u⁻¹`.
All other generators are fixed.

## Main results

* `StableMappingClass.Twists.chainTwist_even`, `StableMappingClass.Twists.chainTwist_odd`:
  the formulas.
-/

namespace StableMappingClass.Twists

open Surface Surface.Johnson Torelli

variable {g : ℕ}

/-- An upper twist is computed on translated points. -/
theorem upperTwist_of {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) (x : Fin g ⊕ Fin g) :
    (upperTwist g a n : MulAut (HandleFree g)) (FreeGroup.of x) = generatorImages g
      (shiftPoints a (2 * n) (fun _ => 1) (fun P => upperWord P a n ^ (-(1 : ℤ))) (stdPoints g))
      x := by
  rw [upperTwist, dif_pos h, Move.aut_of]
  rfl

/-- The twist round one handle sends `b k` to `b k (a k)⁻¹`. -/
theorem chainTwist_even (k : Fin g) (x : Fin g ⊕ Fin g) :
    (chainTwist g (2 * k) : MulAut (HandleFree g)) (FreeGroup.of x) =
      if x = .inr k then genB k * (genA k)⁻¹ else FreeGroup.of x := by
  have hk := k.2
  rw [chainTwist, upperTwist_of (by omega)]
  obtain ⟨T, hT⟩ : ∃ T, T = shiftPoints (2 * (k : ℕ)) (2 * 1) (fun _ => 1)
    (fun P => upperWord P (2 * (k : ℕ)) 1 ^ (-(1 : ℤ))) (stdPoints g) := ⟨_, rfl⟩
  rw [← hT]
  have ha : upperWord (stdPoints g) (2 * (k : ℕ)) 1 = genA k := by
    rw [upperWord_one, stdPoints_odd hk.ne, handleA_coe, inv_mul_cancel_left]
  have hin : ∀ j, (j = 2 * (k : ℕ) ∨ j = 2 * (k : ℕ) + 1) →
      T j = stdPoints g j * (genA k)⁻¹ := fun j hj => by
    rw [hT, shiftPoints_inside _ (by omega) (by omega), ha, one_mul, zpow_neg_one]
  have hout : ∀ j, j ≠ 2 * (k : ℕ) → j ≠ 2 * (k : ℕ) + 1 → T j = stdPoints g j := fun j h h' => by
    rw [hT, shiftPoints_outside _ (by omega)]
  have hu : ∀ l ≤ g, upperWord T 0 l = upperWord (stdPoints g) 0 l := by
    intro l hl
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [upperWord_succ, upperWord_succ, ih (by omega), zero_add]
      rcases eq_or_ne l (k : ℕ) with rfl | hne
      · rw [hin _ (Or.inl rfl), hin _ (Or.inr rfl), stdPoints_odd hk.ne, handleA_coe]
        group
      · rw [hout _ (by omega) (by omega), hout _ (by omega) (by omega)]
  rcases x with l | l
  · rw [if_neg (by simp), ← generatorImages_stdPoints (Sum.inl l)]
    show (T _)⁻¹ * T _ = (stdPoints g _)⁻¹ * stdPoints g _
    rcases eq_or_ne l k with rfl | hne
    · rw [hin _ (Or.inl rfl), hin _ (Or.inr rfl), stdPoints_odd l.2.ne, handleA_coe]
      group
    · have := Fin.val_ne_of_ne hne
      rw [hout _ (by omega) (by omega), hout _ (by omega) (by omega)]
  · have hb := generatorImages_stdPoints (Sum.inr l : Fin g ⊕ Fin g)
    simp only [generatorImages, Sum.elim_inr] at hb ⊢
    rw [hu _ l.2, hu _ le_rfl, hout _ (by omega) (by omega)]
    rcases eq_or_ne l k with rfl | hne
    · rw [if_pos rfl, hin _ (Or.inl rfl), ← mul_assoc, hb]
    · have := Fin.val_ne_of_ne hne
      rw [if_neg (by simpa using hne), hout _ (by omega) (by omega), hb]

/-- The word of the gap after the handle `k`. -/
theorem upperWord_gap {k : ℕ} (hk : k < g) :
    upperWord (stdPoints g) (2 * k + 1) 1 =
      (handleA g k)⁻¹ * (handleB g k)⁻¹ * handleA g (k + 1) * handleB g (k + 1) := by
  rw [upperWord_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, stdPoints_odd hk.ne,
    stdPoints_even, stdPoints_even]
  simp only [aPrefix]
  group

/-- The images of the generators under a twist over a gap, on translated points. -/
theorem gap_images {k : ℕ} (hk : k < g) :
    let P := stdPoints g
    let u := upperWord P (2 * k + 1) 1
    ∀ x : Fin g ⊕ Fin g, (chainTwist g (2 * k + 1) : MulAut (HandleFree g)) (FreeGroup.of x) =
      Sum.elim
        (fun l : Fin g =>
          (if (l : ℕ) = k + 1 then u else 1) * genA l * (if (l : ℕ) = k then u⁻¹ else 1))
        (fun l : Fin g =>
          (if (l : ℕ) = k then u else 1) * genB l * (if (l : ℕ) = k + 1 then u⁻¹ else 1)) x := by
  intro P u x
  rw [chainTwist, upperTwist_of (by omega)]
  obtain ⟨T, hT⟩ : ∃ T, T = shiftPoints (2 * k + 1) (2 * 1) (fun _ => 1)
    (fun P => upperWord P (2 * k + 1) 1 ^ (-(1 : ℤ))) P := ⟨_, rfl⟩
  rw [← hT]
  have hj : ∀ j, T j = P j * (if j = 2 * k + 1 ∨ j = 2 * k + 2 then u⁻¹ else 1) := fun j => by
    split_ifs with h
    · rw [hT, shiftPoints_inside _ (by omega) (by omega), one_mul, zpow_neg_one]
    · rw [hT, shiftPoints_outside _ (by omega), mul_one]
  have hu : ∀ l, upperWord T 0 l = upperWord P 0 l * (if l = k + 1 then u⁻¹ else 1) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [upperWord_succ, upperWord_succ, ih, zero_add, hj, hj]
      rcases (by omega : l = k ∨ l = k + 1 ∨ (l ≠ k ∧ l ≠ k + 1)) with rfl | rfl | ⟨h, h'⟩
      · simp [mul_assoc]
      · simp [mul_assoc, show 2 * (k + 1) = 2 * k + 2 by omega]
      · simp [h, h', show 2 * l ≠ 2 * k + 1 by omega, show 2 * l ≠ 2 * k + 2 by omega]
  have e := generatorImages_stdPoints x
  rcases x with l | l
  · simp only [generatorImages, Sum.elim_inl] at e ⊢
    change (P (2 * (l : ℕ)))⁻¹ * P (2 * (l : ℕ) + 1) = genA l at e
    simp only [hj, show (2 * (l : ℕ) = 2 * k + 1 ∨ 2 * (l : ℕ) = 2 * k + 2) ↔ (l : ℕ) = k + 1 by
      omega, show (2 * (l : ℕ) + 1 = 2 * k + 1 ∨ 2 * (l : ℕ) + 1 = 2 * k + 2) ↔ (l : ℕ) = k by
      omega]
    rw [← e]
    split_ifs <;> group
  · simp only [generatorImages, Sum.elim_inr] at e ⊢
    simp only [hj, hu, show (2 * (l : ℕ) = 2 * k + 1 ∨ 2 * (l : ℕ) = 2 * k + 2) ↔ (l : ℕ) = k + 1 by
      omega, show (l : ℕ) + 1 = k + 1 ↔ (l : ℕ) = k by omega,
      show (2 * g = 2 * k + 1 ∨ 2 * g = 2 * k + 2) ↔ g = k + 1 by omega]
    change (upperWord P 0 _)⁻¹ * (upperWord P 0 g * (P (2 * g))⁻¹) * P (2 * (l : ℕ)) = genB l at e
    rw [← e]
    split_ifs <;> group

/-- The twist over the gap between the handles `k` and `k'`, with `k' = k + 1`. -/
theorem chainTwist_odd {k k' : Fin g} (h : (k' : ℕ) = k + 1) (x : Fin g ⊕ Fin g) :
    let u := (genA k)⁻¹ * (genB k)⁻¹ * genA k' * genB k'
    (chainTwist g (2 * k + 1) : MulAut (HandleFree g)) (FreeGroup.of x) =
      if x = .inl k then genA k * u⁻¹ else if x = .inl k' then u * genA k'
      else if x = .inr k then u * genB k else if x = .inr k' then genB k' * u⁻¹
      else FreeGroup.of x := by
  intro u
  have hu' : upperWord (stdPoints g) (2 * (k : ℕ) + 1) 1 = u := by
    rw [upperWord_gap k.2, ← h, handleA_coe, handleB_coe, handleA_coe, handleB_coe]
  have key := gap_images (g := g) k.2 x
  simp only [hu'] at key
  rw [key]
  have hne : k ≠ k' := fun e => by subst e; omega
  rcases x with l | l <;> rcases (by tauto : l = k ∨ l = k' ∨ (l ≠ k ∧ l ≠ k')) with
    rfl | rfl | ⟨hl, hl'⟩
  all_goals first
    | simp [← h, Fin.val_inj, hl, hl']
    | simp [← h, Fin.val_inj, hne, hne.symm]

end StableMappingClass.Twists
