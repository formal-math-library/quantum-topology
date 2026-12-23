/-
The ribbon cyclic order on the free group of a surface with one boundary circle.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.Lex
import Mathlib.Order.Basic
import Mathlib.Tactic

/-!
# The ribbon cyclic order

Cut the surface of genus `g` with one boundary circle along a rose of `2 g` loops at a point of
the boundary. The universal cover thickens the Cayley tree of the free group, the lifts of the
point are the elements of the group, and going round the boundary orders them cyclically. At each
vertex the half-edges come in the order `a₀, b₀⁻¹, a₀⁻¹, b₀, a₁, …`, with the marked point between
the last and the first.

## Main definitions

* `letterRank`: the position of a half-edge at its vertex.
* `ribbonKey`: a list of natural numbers for each element, whose lexicographic order is the order
  in which the boundary meets the elements, starting just after `1`.
* `RibbonBtw`: the cyclic order of these keys.

## Main results

* `ribbonKey_injective`, `ribbonKey_lt_one`: the keys are distinct, and `1` has the largest.
* `ribbonBtw_mul_left`: left translations preserve the cyclic order.
-/

namespace StableMappingClass.FreeModel

variable {g : ℕ}

/-- The position of a half-edge at its vertex, counted from the marked point. -/
def letterRank : (Fin g ⊕ Fin g) × Bool → ℕ
  | (.inl k, true) => 4 * k
  | (.inr k, false) => 4 * k + 1
  | (.inl k, false) => 4 * k + 2
  | (.inr k, true) => 4 * k + 3

/-- Positions are smaller than `4 g`, which is left to the marked point. -/
theorem letterRank_lt (t : (Fin g ⊕ Fin g) × Bool) : letterRank t < 4 * g := by
  rcases t with ⟨k | k, _ | _⟩ <;> have := k.isLt <;> simp only [letterRank] <;> omega

/-- Different half-edges have different positions. -/
theorem letterRank_injective : Function.Injective (letterRank (g := g)) := by
  rintro ⟨i | i, _ | _⟩ ⟨j | j, _ | _⟩ h <;> simp only [letterRank] at h <;>
    first
      | (have : i = j := Fin.ext (by omega); subst this; rfl)
      | omega

/-- The position `h` as seen from the position `r`: those before `r` come after the marked
point. -/
def turn (g r h : ℕ) : ℕ := if h < r then h + (4 * g + 1) else h

/-- Seen from the marked point, positions are unchanged. -/
@[simp] theorem turn_zero (h : ℕ) : turn g 0 h = h := by simp [turn]

/-- The turns taken along a word that is entered at the position `r`, closed by the marked
point. -/
def wordKey : ℕ → List ((Fin g ⊕ Fin g) × Bool) → List ℕ
  | _, [] => [4 * g]
  | r, t :: L => turn g r (letterRank t) :: wordKey (letterRank (t.1, !t.2)) L

/-- The key of an element of the free group: the turns along its reduced word. -/
def ribbonKey (w : FreeGroup (Fin g ⊕ Fin g)) : List ℕ := wordKey 0 w.toWord

/-- The key of a letter. -/
theorem ribbonKey_mk_singleton (t : (Fin g ⊕ Fin g) × Bool) :
    ribbonKey (FreeGroup.mk [t]) = [letterRank t, 4 * g] := by
  rw [ribbonKey, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]
  simp [wordKey]

/-- The turns determine the word. -/
theorem wordKey_injective (r : ℕ) : Function.Injective (wordKey (g := g) r) := by
  intro L L' h
  induction L generalizing r L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons t L' =>
      have := letterRank_lt t
      simp only [wordKey, turn, List.cons.injEq] at h
      split_ifs at h <;> omega
  | cons t L ih =>
    cases L' with
    | nil =>
      have := letterRank_lt t
      simp only [wordKey, turn, List.cons.injEq] at h
      split_ifs at h <;> omega
    | cons t' L' =>
      have := letterRank_lt t
      have := letterRank_lt t'
      simp only [wordKey, turn, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain rfl : t = t' := letterRank_injective (by split_ifs at h₁ <;> omega)
      rw [ih _ h₂]

/-- The key determines the element. -/
theorem ribbonKey_injective : Function.Injective (ribbonKey (g := g)) :=
  fun _ _ h => FreeGroup.toWord_injective (wordKey_injective 0 h)

/-- The key of `1`. -/
@[simp] theorem ribbonKey_one : ribbonKey (1 : FreeGroup (Fin g ⊕ Fin g)) = [4 * g] := by
  simp [ribbonKey, wordKey]

/-- The element `1` has the largest key. -/
theorem ribbonKey_lt_one {w : FreeGroup (Fin g ⊕ Fin g)} (hw : w ≠ 1) :
    ribbonKey w < ribbonKey (1 : FreeGroup (Fin g ⊕ Fin g)) := by
  rw [ribbonKey_one]
  match h : w.toWord with
  | [] => exact absurd (FreeGroup.toWord_eq_nil_iff.1 h) hw
  | t :: L =>
    simp only [ribbonKey, h, wordKey, turn_zero, List.cons_lt_cons_iff]
    exact Or.inl (letterRank_lt t)

/-- The linear order of the keys. It is not an instance. -/
@[reducible] noncomputable def ribbonLinearOrder (g : ℕ) :
    LinearOrder (FreeGroup (Fin g ⊕ Fin g)) :=
  LinearOrder.lift' ribbonKey ribbonKey_injective

/-- The cyclic order of the boundary points: the cyclic order of their keys. -/
def RibbonBtw (p q r : FreeGroup (Fin g ⊕ Fin g)) : Prop :=
  ribbonKey p < ribbonKey q ∧ ribbonKey q < ribbonKey r ∨
    ribbonKey q < ribbonKey r ∧ ribbonKey r < ribbonKey p ∨
    ribbonKey r < ribbonKey p ∧ ribbonKey p < ribbonKey q

/-- Seen from `1` the cyclic order is the order of the keys. -/
theorem ribbonBtw_one_left {q r : FreeGroup (Fin g ⊕ Fin g)} :
    RibbonBtw 1 q r ↔ q ≠ 1 ∧ r ≠ 1 ∧ ribbonKey q < ribbonKey r := by
  constructor
  · intro h
    have hle : ∀ x : FreeGroup (Fin g ⊕ Fin g), ribbonKey x ≤ ribbonKey 1 := fun x => by
      rcases eq_or_ne x 1 with rfl | hx
      exacts [le_rfl, (ribbonKey_lt_one hx).le]
    rcases h with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨-, h⟩
    · exact absurd (hle q) (not_le.2 h)
    · exact ⟨fun e => (lt_trans h h').ne (by rw [e]), fun e => h'.ne (by rw [e]), h⟩
    · exact absurd (hle q) (not_le.2 h)
  · rintro ⟨-, hr, h⟩
    exact Or.inr (Or.inl ⟨h, ribbonKey_lt_one hr⟩)

/-- Putting one letter in front of a word changes only the turns at the first two vertices. -/
theorem wordKey_letter_mul (t : (Fin g ⊕ Fin g) × Bool) (w : FreeGroup (Fin g ⊕ Fin g)) :
    ∃ h T, h ≤ 4 * g ∧
      (h ≠ letterRank (t.1, !t.2) ∧ ribbonKey w = h :: T ∧
          ribbonKey (FreeGroup.mk [t] * w) =
            letterRank t :: turn g (letterRank (t.1, !t.2)) h :: T ∨
        h ≠ letterRank t ∧ ribbonKey w = letterRank (t.1, !t.2) :: turn g (letterRank t) h :: T ∧
          ribbonKey (FreeGroup.mk [t] * w) = h :: T) := by
  classical
  have hmul : (FreeGroup.mk [t] * w).toWord = FreeGroup.reduce (t :: w.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.mul_mk, FreeGroup.toWord_mk]
    rfl
  have hred : FreeGroup.reduce w.toWord = w.toWord := FreeGroup.reduce_toWord w
  simp only [ribbonKey, hmul, FreeGroup.reduce.cons, hred]
  have hiso : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  cases hL : w.toWord with
  | nil =>
    refine ⟨4 * g, [], le_rfl, Or.inl ?_⟩
    have := letterRank_lt (t.1, !t.2)
    simp [wordKey, turn, Nat.not_lt.2 this.le]
    omega
  | cons s L =>
    by_cases hs : s = (t.1, !t.2)
    · subst hs
      simp only [Bool.not_not, and_self, if_true]
      rw [hL] at hiso
      cases L with
      | nil =>
        refine ⟨4 * g, [], le_rfl, Or.inr ⟨?_, ?_, ?_⟩⟩
        · have := letterRank_lt t; omega
        · have := letterRank_lt t
          simp [wordKey, turn, Nat.not_lt.2 this.le]
        · simp [wordKey]
      | cons s' L' =>
        refine ⟨letterRank s', wordKey (letterRank (s'.1, !s'.2)) L', (letterRank_lt s').le,
          Or.inr ⟨?_, ?_, ?_⟩⟩
        · intro h
          obtain rfl := letterRank_injective h
          have := (FreeGroup.isReduced_cons_cons.1 hiso).1
          simp at this
        · simp [wordKey]
        · simp [wordKey]
    · have hcond : ¬(t.1 = s.1 ∧ t.2 = !s.2) := fun ⟨h₁, h₂⟩ =>
        hs (Prod.ext h₁.symm (by simp [h₂]))
      simp only [hcond, if_false]
      exact ⟨letterRank s, wordKey (letterRank (s.1, !s.2)) L, (letterRank_lt s).le,
        Or.inl ⟨fun h => hs (letterRank_injective h), by simp [wordKey], by simp [wordKey]⟩⟩

/-- Translation by a letter cuts the order of the keys in one place and exchanges the two
pieces. -/
theorem ribbonKey_lt_letter_mul (t : (Fin g ⊕ Fin g) × Bool)
    (v w : FreeGroup (Fin g ⊕ Fin g)) :
    ribbonKey (FreeGroup.mk [t] * v) < ribbonKey (FreeGroup.mk [t] * w) ↔
      (ribbonKey v < [letterRank (t.1, !t.2), 4 * g + 1] ↔
          ribbonKey w < [letterRank (t.1, !t.2), 4 * g + 1]) ∧ ribbonKey v < ribbonKey w ∨
        ¬ribbonKey v < [letterRank (t.1, !t.2), 4 * g + 1] ∧
          ribbonKey w < [letterRank (t.1, !t.2), 4 * g + 1] := by
  have hρ := letterRank_lt (t.1, !t.2)
  have hτ := letterRank_lt t
  have hne : letterRank t ≠ letterRank (t.1, !t.2) := fun h => by
    have := congrArg Prod.snd (letterRank_injective h)
    simp at this
  obtain ⟨h, T, hh, hv⟩ := wordKey_letter_mul t v
  obtain ⟨h', T', hh', hw⟩ := wordKey_letter_mul t w
  have hnil : ∀ T : List ℕ, ¬T < [] := List.not_lt_nil
  rcases hv with ⟨hn, hv, hv'⟩ | ⟨hn, hv, hv'⟩ <;> rcases hw with ⟨hn', hw, hw'⟩ | ⟨hn', hw, hw'⟩
  all_goals
    rw [hv, hv', hw, hw']
    simp only [turn, List.cons_lt_cons_iff, hnil, hn, hn', Ne.symm hn',
      lt_irrefl, false_and, true_and, and_false, or_false, false_or]
    generalize (T < T') = c
    by_cases c <;> (try simp only [*, or_false, and_true, and_false]) <;> split_ifs <;> omega

/-- A letter times three points preserves their cyclic order. -/
theorem ribbonBtw_letter_mul (t : (Fin g ⊕ Fin g) × Bool) (p q r : FreeGroup (Fin g ⊕ Fin g)) :
    RibbonBtw (FreeGroup.mk [t] * p) (FreeGroup.mk [t] * q) (FreeGroup.mk [t] * r) ↔
      RibbonBtw p q r := by
  simp only [RibbonBtw, ribbonKey_lt_letter_mul]
  grind

/-- Left translations preserve the cyclic order. -/
theorem ribbonBtw_mul_left (u p q r : FreeGroup (Fin g ⊕ Fin g)) :
    RibbonBtw (u * p) (u * q) (u * r) ↔ RibbonBtw p q r := by
  rw [← FreeGroup.mk_toWord (x := u)]
  generalize u.toWord = L
  induction L generalizing p q r with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons t L ih =>
    rw [show FreeGroup.mk (t :: L) = FreeGroup.mk [t] * FreeGroup.mk L by simp [FreeGroup.mul_mk],
      mul_assoc, mul_assoc, mul_assoc, ribbonBtw_letter_mul, ih]

end StableMappingClass.FreeModel
