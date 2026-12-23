/-
The catalogue of twists as automorphisms of the free group of the surface.
-/
import Canon.Lemmas.StableMappingClass.Twists.Move
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Group.Commute.Units

/-!
# The catalogue of twists

A circle of the disc round an even number of consecutive branch points has two lifts: the twist
about one multiplies these points on the right by a power of their upper word, the twist about
the other on the left by one of their lower word. Two neighbouring points give the chain
`σ 0, …, σ (2 g)`.

## Main definitions

* `StableMappingClass.Twists.upperTwist`, `StableMappingClass.Twists.lowerTwist`: the lifts.
* `StableMappingClass.Twists.chainTwist`: the chain.
-/

namespace StableMappingClass.Twists

open Surface Surface.Johnson Torelli

variable {g : ℕ} {G : Type*} [Group G]

/-- Translate the points `a, …, a + m - 1` by `l` and `r`. -/
def shiftPoints (a m : ℕ) (l r : (ℕ → G) → G) (P : ℕ → G) (i : ℕ) : G :=
  if a ≤ i ∧ i < a + m then l P * P i * r P else P i

/-- The translation inside its block. -/
theorem shiftPoints_inside {a m i : ℕ} {l r : (ℕ → G) → G} (P : ℕ → G) (h : a ≤ i)
    (h' : i < a + m) : shiftPoints a m l r P i = l P * P i * r P :=
  if_pos ⟨h, h'⟩

/-- The translation outside its block. -/
theorem shiftPoints_outside {a m i : ℕ} {l r : (ℕ → G) → G} (P : ℕ → G)
    (h : i < a ∨ a + m ≤ i) : shiftPoints a m l r P i = P i :=
  if_neg (by omega)

/-- The words inside a translated block. -/
theorem words_shiftPoints {a m n : ℕ} (l r : (ℕ → G) → G) (P : ℕ → G) (hn : 2 * n ≤ m) :
    upperWord (shiftPoints a m l r P) a n = (r P)⁻¹ * upperWord P a n * r P ∧
      lowerWord (shiftPoints a m l r P) a n = l P * lowerWord P a n * (l P)⁻¹ :=
  ⟨upperWord_of_translate fun _ h₁ h₂ => shiftPoints_inside P h₁ (by omega),
    lowerWord_of_translate fun _ h₁ h₂ => shiftPoints_inside P h₁ (by omega)⟩

/-- An even block with kept words keeps the words of all points. -/
theorem words_eq_of_even_block {P P' : ℕ → G} {a n N : ℕ} (hb : a + 2 * n ≤ 2 * N)
    (hout : ∀ i, i < a ∨ a + 2 * n ≤ i → P' i = P i)
    (hu : upperWord P' a n = upperWord P a n) (hl : lowerWord P' a n = lowerWord P a n) :
    upperWord P' 0 N = upperWord P 0 N ∧ lowerWord P' 0 N = lowerWord P 0 N := by
  have hU : ∀ b k, (b + 2 * k ≤ a ∨ a + 2 * n ≤ b) → upperWord P' b k = upperWord P b k :=
    fun b k h => upperWord_congr fun i h₁ h₂ => hout i (by omega)
  have hL : ∀ b k, (b + 2 * k ≤ a ∨ a + 2 * n ≤ b) → lowerWord P' b k = lowerWord P b k :=
    fun b k h => lowerWord_congr fun i h₁ h₂ => hout i (by omega)
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' a
  · obtain ⟨k, rfl⟩ : ∃ k, N = j + n + k := ⟨N - (j + n), by omega⟩
    simp only [upperWord_add, lowerWord_add, zero_add, hu, hl, hU 0 j (by omega),
      hL 0 j (by omega), hU (2 * (j + n)) k (by omega), hL (2 * (j + n)) k (by omega), and_self]
  · obtain ⟨k, rfl⟩ : ∃ k, N = j + (n + 1) + k := ⟨N - (j + (n + 1)), by omega⟩
    simp only [upperWord_add, lowerWord_add, zero_add, upperWord_succ', lowerWord_succ', hu, hl,
      hout (2 * j) (by omega), hout (2 * j + 1 + 2 * n) (by omega), hU 0 j (by omega),
      hL 0 j (by omega), hU (2 * (j + (n + 1))) k (by omega),
      hL (2 * (j + (n + 1))) k (by omega), and_self]

/-- What a translation of a block needs in order to be a move. -/
structure BlockData (g : ℕ) (a m : ℕ) where
  /-- The translation from the left, with its power. -/
  left : ℤ → (ℕ → HandleFree g) → HandleFree g
  /-- The translation from the right, with its power. -/
  right : ℤ → (ℕ → HandleFree g) → HandleFree g
  le : a + m ≤ 2 * g + 2
  map_left : ∀ (f : HandleFree g →* HandleFree g) e P, f (left e P) = left e fun j => f (P j)
  map_right : ∀ (f : HandleFree g →* HandleFree g) e P, f (right e P) = right e fun j => f (P j)
  left_translate : ∀ c e P P', (∀ i, a ≤ i → i < a + m → P' i = c * P i) →
    left e P' = c * left e P * c⁻¹
  right_translate : ∀ c e P P', (∀ i, a ≤ i → i < a + m → P' i = c * P i) →
    right e P' = right e P
  words : ∀ e P, upperWord (shiftPoints a m (left e) (right e) P) 0 (g + 1) =
      upperWord P 0 (g + 1) ∧
    lowerWord (shiftPoints a m (left e) (right e) P) 0 (g + 1) = lowerWord P 0 (g + 1)
  left_shift : ∀ e e' P,
    left e' (shiftPoints a m (left e) (right e) P) * left e P = left (e' + e) P
  right_shift : ∀ e e' P,
    right e P * right e' (shiftPoints a m (left e) (right e) P) = right (e' + e) P
  left_zero : ∀ P, left 0 P = 1
  right_zero : ∀ P, right 0 P = 1

namespace BlockData

variable {a m : ℕ} (B : BlockData g a m)

/-- The translation with a power. -/
def act (e : ℤ) (P : ℕ → HandleFree g) : ℕ → HandleFree g :=
  shiftPoints a m (B.left e) (B.right e) P

/-- Powers add. -/
theorem act_act (e e' : ℤ) (P : ℕ → HandleFree g) : B.act e' (B.act e P) = B.act (e' + e) P := by
  funext i
  by_cases h : a ≤ i ∧ i < a + m
  · simp only [act, shiftPoints_inside _ h.1 h.2]
    rw [← B.left_shift e e' P, ← B.right_shift e e' P]
    simp only [mul_assoc]
  · simp only [act, shiftPoints_outside _ (show i < a ∨ a + m ≤ i by omega)]

/-- The power zero changes nothing. -/
theorem act_zero (P : ℕ → HandleFree g) : B.act 0 P = P := by
  funext i
  by_cases h : a ≤ i ∧ i < a + m
  · simp [act, shiftPoints_inside _ h.1 h.2, B.left_zero, B.right_zero]
  · simp [act, shiftPoints_outside _ (show i < a ∨ a + m ≤ i by omega)]

/-- The translation is natural. -/
theorem map_act (f : HandleFree g →* HandleFree g) (e : ℤ) (P : ℕ → HandleFree g) (i : ℕ) :
    f (B.act e P i) = B.act e (fun j => f (P j)) i := by
  by_cases h : a ≤ i ∧ i < a + m
  · simp only [act, shiftPoints_inside _ h.1 h.2, map_mul, B.map_left, B.map_right]
  · simp only [act, shiftPoints_outside _ (show i < a ∨ a + m ≤ i by omega)]

/-- The translation respects translations from the left. -/
theorem same_act (e : ℤ) {P P' : ℕ → HandleFree g} (h : Same (2 * g + 2) P P') :
    Same (2 * g + 2) (B.act e P) (B.act e P') := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun i hi => ?_⟩
  by_cases h : a ≤ i ∧ i < a + m
  · have hb : ∀ j, a ≤ j → j < a + m → P' j = c * P j := fun j _ hj =>
      hc j (by have := B.le; omega)
    simp only [act, shiftPoints_inside _ h.1 h.2, B.left_translate c e P P' hb,
      B.right_translate c e P P' hb, hc i hi]
    group
  · simp only [act, shiftPoints_outside _ (show i < a ∨ a + m ≤ i by omega), hc i hi]

/-- The move of a block with a power. -/
def move (e : ℤ) : Move g where
  toFun := B.act e
  invFun := B.act (-e)
  map_hom f := B.map_act f e
  inv_map_hom f := B.map_act f (-e)
  same _ _ := B.same_act e
  inv_same _ _ := B.same_act (-e)
  lower P h := (B.words e P).2.trans h
  inv_lower P h := (B.words (-e) P).2.trans h
  upper P := (B.words e P).1
  left_inv P := by rw [B.act_act, neg_add_cancel, B.act_zero]
  right_inv P := by rw [B.act_act, add_neg_cancel, B.act_zero]

end BlockData

/-- A lift of the circle round an even block, translating from the right. -/
def upperData {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) : BlockData g a (2 * n) where
  left _ _ := 1
  right e P := upperWord P a n ^ (-e)
  le := h
  map_left f _ _ := map_one f
  map_right f e P := by rw [map_zpow, map_upperWord]
  left_translate c _ _ _ _ := by simp
  right_translate c e P P' hP := by
    rw [upperWord_congr (P := fun i => c * P i) hP, upperWord_mul_left]
  words e P := words_eq_of_even_block (a := a) (n := n) (by omega)
    (fun i hi => shiftPoints_outside P hi)
    (by rw [(words_shiftPoints _ _ P le_rfl).1]; group)
    (by rw [(words_shiftPoints _ _ P le_rfl).2]; group)
  left_shift _ _ _ := one_mul 1
  right_shift e e' P := by
    rw [(words_shiftPoints _ _ P le_rfl).1]
    group
  left_zero _ := rfl
  right_zero _ := by simp

/-- The other lift, translating from the left. -/
def lowerData {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) : BlockData g a (2 * n) where
  left e P := lowerWord P a n ^ e
  right _ _ := 1
  le := h
  map_left f e P := by rw [map_zpow, map_lowerWord]
  map_right f _ _ := map_one f
  left_translate c e P P' hP := by
    rw [lowerWord_congr (P := fun i => c * P i) hP, lowerWord_mul_left, conj_zpow]
  right_translate _ _ _ _ _ := rfl
  words e P := words_eq_of_even_block (a := a) (n := n) (by omega)
    (fun i hi => shiftPoints_outside P hi)
    (by rw [(words_shiftPoints _ _ P le_rfl).1]; group)
    (by rw [(words_shiftPoints _ _ P le_rfl).2]; group)
  left_shift e e' P := by
    rw [(words_shiftPoints _ _ P le_rfl).2]
    group
  right_shift _ _ _ := one_mul 1
  left_zero _ := zpow_zero _
  right_zero _ := rfl

/-- The move of the upper lift. -/
def upperMove {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) (e : ℤ) : Move g := (upperData h).move e

/-- The move of the lower lift. -/
def lowerMove {a n : ℕ} (h : a + 2 * n ≤ 2 * g + 2) (e : ℤ) : Move g := (lowerData h).move e

/-- **The twist about the upper lift of the circle round `a, …, a + 2 n - 1`**, and the identity
if these are not among the branch points. -/
def upperTwist (g a n : ℕ) : wordStabilizer g :=
  if h : a + 2 * n ≤ 2 * g + 2 then (upperMove h 1).aut else 1

/-- **The twist about the lower lift.** -/
def lowerTwist (g a n : ℕ) : wordStabilizer g :=
  if h : a + 2 * n ≤ 2 * g + 2 then (lowerMove h 1).aut else 1

/-- **The chain**: the twist about the lift of the segment between neighbouring points. -/
def chainTwist (g i : ℕ) : wordStabilizer g := upperTwist g i 1

end StableMappingClass.Twists
