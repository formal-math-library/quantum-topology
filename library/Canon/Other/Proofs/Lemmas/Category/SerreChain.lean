import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeDecomposition
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeExtremal
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Ring
import Mathlib.CategoryTheory.Endomorphism

/-!
# The split complex of a strand crossing parallel strands

Let `m` parallel strands with nilHecke dots and crossings be crossed by one thick strand, `a` of
them standing to its left in the object `obj a`. Crossing a strand twice across the thick one is a
monic polynomial of degree `d` in its dot, and the difference of the two braid moves is the divided
difference of this polynomial. For `m = d + 1` the summands cut out by the nilHecke idempotents of
the two sides are joined by maps `U`, `V` with `U ≫ U = 0` and `U ≫ V + V ≫ U = 1`: the higher
quantum Serre relations. A larger `m` reduces to this case by putting dots on the moving strand.

## Main definitions

* `Canon.SerreChain`: the data and the relations.
* `Canon.SerreChain.pad`: the chain of degree `d + e`.

## Main statements

* `Canon.SerreChain.splitUp_comp_splitUp`, `Canon.SerreChain.splitUp_comp_splitDown_first`,
  `Canon.SerreChain.splitDown_comp_splitUp_add`, `Canon.SerreChain.splitDown_comp_splitUp_last`.
-/

open CategoryTheory Finset

namespace Canon

universe v u

section words

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : C} {k : X ⟶ Y} {f : ℕ → End X}
    {g : ℕ → End Y}

lemma descendingWord_comp :
    ∀ {j : ℕ}, (∀ p < j, f p ≫ k = k ≫ g p) →
      (descendingWord f j : End X) ≫ k = k ≫ (descendingWord g j : End Y)
  | 0, _ => (Category.id_comp k).trans (Category.comp_id k).symm
  | j + 1, h => by
    show ((descendingWord f j : End X) ≫ f j) ≫ k = k ≫ (descendingWord g j : End Y) ≫ g j
    rw [Category.assoc, h j (by omega), ← Category.assoc,
      descendingWord_comp fun p hp => h p (by omega), Category.assoc]

lemma ascendingWord_comp :
    ∀ {j : ℕ}, (∀ p < j, f p ≫ k = k ≫ g p) →
      (ascendingWord f j : End X) ≫ k = k ≫ (ascendingWord g j : End Y)
  | 0, _ => (Category.id_comp k).trans (Category.comp_id k).symm
  | j + 1, h => by
    show (f j ≫ (ascendingWord f j : End X)) ≫ k = k ≫ g j ≫ (ascendingWord g j : End Y)
    rw [Category.assoc, ascendingWord_comp fun p hp => h p (by omega), ← Category.assoc,
      h j (by omega), Category.assoc]

lemma longestWord_comp :
    ∀ {j : ℕ}, (∀ p, p + 1 < j → f p ≫ k = k ≫ g p) →
      (longestWord f j : End X) ≫ k = k ≫ (longestWord g j : End Y)
  | 0, _ => (Category.id_comp k).trans (Category.comp_id k).symm
  | j + 1, h => by
    show ((descendingWord f j : End X) ≫ (longestWord f j : End X)) ≫ k = k ≫
        (descendingWord g j : End Y) ≫ (longestWord g j : End Y)
    rw [Category.assoc, longestWord_comp fun p hp => h p (by omega), ← Category.assoc,
      descendingWord_comp fun p hp => h p (by omega), Category.assoc]

lemma staircase_comp :
    ∀ {j : ℕ}, (∀ p, p + 1 < j → f p ≫ k = k ≫ g p) →
      (staircase f j : End X) ≫ k = k ≫ (staircase g j : End Y)
  | 0, _ => (Category.id_comp k).trans (Category.comp_id k).symm
  | j + 1, h => by
    have hi : ∀ l ≤ j, (initialProduct f l : End X) ≫ k = k ≫ (initialProduct g l : End Y) := by
      intro l hl
      induction l with
      | zero => exact (Category.id_comp k).trans (Category.comp_id k).symm
      | succ l ih =>
        show (f l ≫ (initialProduct f l : End X)) ≫ k = k ≫ g l ≫ (initialProduct g l : End Y)
        rw [Category.assoc, ih (by omega), ← Category.assoc, h l (by omega), Category.assoc]
    show ((staircase f j : End X) ≫ (initialProduct f j : End X)) ≫ k = k ≫
        (staircase g j : End Y) ≫ (initialProduct g j : End Y)
    rw [Category.assoc, hi j le_rfl, ← Category.assoc,
      staircase_comp fun p hp => h p (by omega), Category.assoc]

end words

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A thick strand crossed by `m` parallel strands: `up a` moves the strand in position `a` from
its right to its left, `down a` moves it back. The endomorphisms `coeff a l` are the coefficients
of the double crossing. -/
structure SerreChain (m d : ℕ) where
  /-- The object with `a` strands to the left of the thick one. -/
  obj : ℕ → C
  /-- The dots. -/
  dot : ∀ a, ℕ → End (obj a)
  /-- The crossings. -/
  cross : ∀ a, ℕ → End (obj a)
  /-- A strand moves to the left. -/
  up : ∀ a, obj a ⟶ obj (a + 1)
  /-- A strand moves to the right. -/
  down : ∀ a, obj (a + 1) ⟶ obj a
  /-- The coefficients of the double crossing. -/
  coeff : ∀ a, ℕ → End (obj a)
  left : ∀ a ≤ m, NilHeckeRelations a (cross a) (dot a)
  right : ∀ a b, a + b = m →
    NilHeckeRelations b (fun p => cross a (a + p)) (fun p => dot a (a + p))
  cross_cross : ∀ {a p q}, a ≤ m → p + 1 < a → a ≤ q → q + 1 < m →
    Commute (cross a p) (cross a q)
  dot_dot : ∀ {a p q}, a ≤ m → p < m → q < m → Commute (dot a p) (dot a q)
  cross_dot : ∀ {a p q}, a ≤ m →
    (p + 1 < a ∧ a ≤ q ∧ q < m ∨ a ≤ p ∧ p + 1 < m ∧ q < a) →
      Commute (cross a p) (dot a q)
  coeff_cross : ∀ {a p l}, a ≤ m → p + 1 < m → (p + 1 < a ∨ a ≤ p) →
    Commute (coeff a l) (cross a p)
  coeff_dot : ∀ {a p l}, a ≤ m → p < m → Commute (coeff a l) (dot a p)
  coeff_top : ∀ a ≤ m, coeff a d = 1
  dot_up : ∀ {a p}, a < m → p < m → dot a p ≫ up a = up a ≫ dot (a + 1) p
  dot_down : ∀ {a p}, a < m → p < m → dot (a + 1) p ≫ down a = down a ≫ dot a p
  cross_up : ∀ {a p}, a < m → p + 1 < m → (p + 1 < a ∨ a < p) →
    cross a p ≫ up a = up a ≫ cross (a + 1) p
  cross_down : ∀ {a p}, a < m → p + 1 < m → (p + 1 < a ∨ a < p) →
    cross (a + 1) p ≫ down a = down a ≫ cross a p
  up_up : ∀ {a}, a + 1 < m →
    cross a a ≫ up a ≫ up (a + 1) = up a ≫ up (a + 1) ≫ cross (a + 1 + 1) a
  up_down : ∀ {a}, a < m →
    up a ≫ down a = (∑ l ∈ range (d + 1), coeff a l * dot a a ^ l : End (obj a))
  down_up : ∀ {a}, a < m →
    down a ≫ up a = (∑ l ∈ range (d + 1), coeff (a + 1) l * dot (a + 1) a ^ l : End (obj (a + 1)))
  braid : ∀ {a}, a + 1 < m →
    down a ≫ cross a a ≫ up a - up (a + 1) ≫ cross (a + 1 + 1) a ≫ down (a + 1) =
      (∑ l ∈ range (d + 1), coeff (a + 1) l *
        ∑ r ∈ range l, dot (a + 1) a ^ r * dot (a + 1) (a + 1) ^ (l - 1 - r) : End (obj (a + 1)))

namespace SerreChain

variable {C} {m d : ℕ} (h : SerreChain C m d)

/-- The nilHecke idempotent of the strands to the left. -/
def leftIdempotent (a : ℕ) : End (h.obj a) := nilHeckeIdempotent (h.cross a) (h.dot a) a

/-- The nilHecke idempotent of the strands to the right. -/
def rightIdempotent (a b : ℕ) : End (h.obj a) :=
  nilHeckeIdempotent (fun p => h.cross a (a + p)) (fun p => h.dot a (a + p)) b

/-- The idempotent with `a` strands on the left and `b` on the right. -/
def sideIdempotent (a b : ℕ) : End (h.obj a) := h.leftIdempotent a * h.rightIdempotent a b

/-- The word that carries the strand `a` to the front. -/
def descending (a l : ℕ) : End (h.obj a) := descendingWord (h.cross a) l

/-- The word that carries the strand `c` behind the next `b`. -/
def ascending (a c b : ℕ) : End (h.obj a) := ascendingWord (fun p => h.cross a (c + p)) b

/-- The longest word in the strands `c, …, c + b - 1`. -/
def longest (a c b : ℕ) : End (h.obj a) := longestWord (fun p => h.cross a (c + p)) b

/-- The staircase on the strands `c, …, c + b - 1`. -/
def stairs (a c b : ℕ) : End (h.obj a) := staircase (fun p => h.dot a (c + p)) b

/-- The map of summands from `a` strands on the left to `a + 1`. -/
def splitUp (a b : ℕ) : h.obj a ⟶ h.obj (a + 1) :=
  h.rightIdempotent a (b + 1) ≫ h.up a ≫
    (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1)))

/-- The map of summands from `a + 1` strands on the left to `a`, up to sign. -/
def splitDown (a b : ℕ) : h.obj (a + 1) ⟶ h.obj a :=
  h.leftIdempotent (a + 1) ≫ h.down a ≫
    (h.longest a a (b + 1) * h.stairs a (a + 1) b : End (h.obj a))

lemma leftIdempotent_eq (a : ℕ) :
    h.leftIdempotent a = h.longest a 0 a * h.stairs a 0 a := by
  simp [leftIdempotent, nilHeckeIdempotent, longest, stairs]

lemma rightIdempotent_eq (a b : ℕ) :
    h.rightIdempotent a b = h.longest a a b * h.stairs a a b := rfl

section commute

variable {a : ℕ} {z : End (h.obj a)}

lemma commute_longest {c b : ℕ} (hz : ∀ p, c ≤ p → p + 1 < c + b → Commute z (h.cross a p)) :
    Commute z (h.longest a c b) :=
  semiconjBy_longestWord fun p hp => hz (c + p) (by omega) (by omega)

lemma commute_stairs {c b : ℕ} (hz : ∀ p, c ≤ p → p + 1 < c + b → Commute z (h.dot a p)) :
    Commute z (h.stairs a c b) :=
  semiconjBy_staircase fun p hp => hz (c + p) (by omega) (by omega)

end commute

section moves

variable {a c b : ℕ}

lemma longest_up (ha : a < m) (hcb : c + b ≤ m) (hc : c + b ≤ a ∨ a < c) :
    h.longest a c b ≫ h.up a = h.up a ≫ h.longest (a + 1) c b :=
  longestWord_comp fun p hp => h.cross_up ha (by omega) (by omega)

lemma longest_down (ha : a < m) (hcb : c + b ≤ m) (hc : c + b ≤ a ∨ a < c) :
    h.longest (a + 1) c b ≫ h.down a = h.down a ≫ h.longest a c b :=
  longestWord_comp fun p hp => h.cross_down ha (by omega) (by omega)

lemma stairs_up (ha : a < m) (hcb : c + b ≤ m + 1) :
    h.stairs a c b ≫ h.up a = h.up a ≫ h.stairs (a + 1) c b :=
  staircase_comp fun p hp => h.dot_up ha (by omega)

lemma stairs_down (ha : a < m) (hcb : c + b ≤ m + 1) :
    h.stairs (a + 1) c b ≫ h.down a = h.down a ≫ h.stairs a c b :=
  staircase_comp fun p hp => h.dot_down ha (by omega)

lemma commute_longest_longest {c' b' : ℕ} (ha : a ≤ m) (h₁ : c + b ≤ a) (h₂ : a ≤ c')
    (h₃ : c' + b' ≤ m) : Commute (h.longest a c b) (h.longest a c' b') :=
  h.commute_longest fun q hq hq' => (h.commute_longest fun p hp hp' =>
    (h.cross_cross ha (by omega) (by omega) (by omega)).symm).symm

lemma commute_stairs_stairs {c' b' : ℕ} (ha : a ≤ m) (h₁ : c + b ≤ m + 1)
    (h₂ : c' + b' ≤ m + 1) : Commute (h.stairs a c b) (h.stairs a c' b') :=
  h.commute_stairs fun q hq hq' => (h.commute_stairs fun p hp hp' =>
    h.dot_dot ha (by omega) (by omega)).symm

lemma commute_longest_stairs {c' b' : ℕ} (ha : a ≤ m) (hcb : c + b ≤ m)
    (hcb' : c' + b' ≤ m + 1)
    (hs : c + b ≤ a ∧ a ≤ c' ∨ a ≤ c ∧ c' + b' ≤ a + 1) :
    Commute (h.longest a c b) (h.stairs a c' b') :=
  h.commute_stairs fun q hq hq' => (h.commute_longest fun p hp hp' =>
    (h.cross_dot ha (by omega)).symm).symm

end moves

section block

variable {a : ℕ}

lemma leftIdempotent_mul_self (ha : a ≤ m) :
    h.leftIdempotent a * h.leftIdempotent a = h.leftIdempotent a :=
  (h.left a ha).isIdempotentElem

lemma rightIdempotent_mul_self {b : ℕ} (hab : a + b = m) :
    h.rightIdempotent a b * h.rightIdempotent a b = h.rightIdempotent a b :=
  (h.right a b hab).isIdempotentElem

lemma commute_left_right {b : ℕ} (hab : a + b = m) :
    Commute (h.leftIdempotent a) (h.rightIdempotent a b) := by
  rw [leftIdempotent_eq, rightIdempotent_eq]
  exact ((h.commute_longest_longest (by omega) (by omega) le_rfl (by omega)).mul_right
      (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega))).mul_left
    ((h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).symm.mul_right
      (h.commute_stairs_stairs (by omega) (by omega) (by omega)))

lemma sideIdempotent_mul_self {b : ℕ} (hab : a + b = m) :
    h.sideIdempotent a b * h.sideIdempotent a b = h.sideIdempotent a b := by
  rw [sideIdempotent, ← mul_assoc, mul_assoc (h.leftIdempotent a),
    ← (h.commute_left_right hab).eq, ← mul_assoc, h.leftIdempotent_mul_self (by omega),
    mul_assoc, h.rightIdempotent_mul_self hab]

lemma longest_left (c : ℕ) : h.longest a 0 c = longestWord (h.cross a) c := by
  simp [longest]

lemma stairs_left (c : ℕ) : h.stairs a 0 c = staircase (h.dot a) c := by
  simp [stairs]

lemma longest_right_shift (c b : ℕ) :
    h.longest a (c + 1) b = longestWord (fun p => h.cross a (c + (p + 1))) b := by
  simp only [longest, show ∀ p, c + 1 + p = c + (p + 1) by omega]

lemma stairs_right_shift (c b : ℕ) :
    h.stairs a (c + 1) b = staircase (fun p => h.dot a (c + (p + 1))) b := by
  simp only [stairs, show ∀ p, c + 1 + p = c + (p + 1) by omega]

lemma left_LSL (ha : a ≤ m) :
    h.longest a 0 a * h.stairs a 0 a * h.longest a 0 a = h.longest a 0 a := by
  simpa only [longest_left, stairs_left] using
    (h.left a ha).longestWord_staircase_longestWord

lemma left_succ_LSL (ha : a + 1 ≤ m) :
    h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a * h.longest (a + 1) 0 a =
      h.longest (a + 1) 0 (a + 1) := by
  simpa only [longest_left, stairs_left] using
    (h.left (a + 1) ha).longestWord_staircase_longestWord_succ

lemma right_LSL {b : ℕ} (hab : a + b = m) :
    h.longest a a b * h.stairs a a b * h.longest a a b = h.longest a a b :=
  (h.right a b hab).longestWord_staircase_longestWord

lemma right_LSL_shift {b : ℕ} (hab : a + (b + 1) = m) :
    h.longest a a (b + 1) * h.stairs a (a + 1) b * h.longest a (a + 1) b =
      h.longest a a (b + 1) := by
  rw [longest_right_shift, stairs_right_shift]
  exact (h.right a (b + 1) hab).longestWord_staircase_longestWord_shift

lemma right_shift_LSL {b : ℕ} (hab : a + (b + 1) = m) :
    h.longest a (a + 1) b * h.stairs a (a + 1) b * h.longest a a (b + 1) =
      h.longest a a (b + 1) := by
  rw [longest_right_shift, stairs_right_shift]
  exact (h.right a (b + 1) hab).shift_longestWord_staircase_longestWord

end block

/-- An endomorphism of the right side crossed by a strand that moves up. -/
lemma shift_right_up {a b : ℕ} (hab : a + b + 1 = m) :
    (h.longest a (a + 1) b * h.stairs a (a + 1) b : End (h.obj a)) ≫ h.up a =
      h.up a ≫ h.rightIdempotent (a + 1) b := by
  show (h.stairs a (a + 1) b ≫ h.longest a (a + 1) b) ≫ h.up a =
    h.up a ≫ h.stairs (a + 1) (a + 1) b ≫ h.longest (a + 1) (a + 1) b
  rw [Category.assoc, h.longest_up (by omega) (by omega) (by omega), ← Category.assoc,
    h.stairs_up (by omega) (by omega), Category.assoc]

lemma shift_left_up {a b : ℕ} (hab : a + b + 1 = m) :
    h.leftIdempotent a ≫ h.up a =
      h.up a ≫ (h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) := by
  rw [leftIdempotent_eq]
  show (h.stairs a 0 a ≫ h.longest a 0 a) ≫ h.up a =
    h.up a ≫ h.stairs (a + 1) 0 a ≫ h.longest (a + 1) 0 a
  rw [Category.assoc, h.longest_up (by omega) (by omega) (by omega), ← Category.assoc,
    h.stairs_up (by omega) (by omega), Category.assoc]

lemma shift_right_down {a b : ℕ} (hab : a + b + 1 = m) :
    h.rightIdempotent (a + 1) b ≫ h.down a =
      h.down a ≫ (h.longest a (a + 1) b * h.stairs a (a + 1) b : End (h.obj a)) := by
  show (h.stairs (a + 1) (a + 1) b ≫ h.longest (a + 1) (a + 1) b) ≫ h.down a =
    h.down a ≫ h.stairs a (a + 1) b ≫ h.longest a (a + 1) b
  rw [Category.assoc, h.longest_down (by omega) (by omega) (by omega), ← Category.assoc,
    h.stairs_down (by omega) (by omega), Category.assoc]

lemma shift_left_down {a b : ℕ} (hab : a + b + 1 = m) :
    (h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫ h.down a =
      h.down a ≫ h.leftIdempotent a := by
  rw [leftIdempotent_eq]
  show (h.stairs (a + 1) 0 a ≫ h.longest (a + 1) 0 a) ≫ h.down a =
    h.down a ≫ h.stairs a 0 a ≫ h.longest a 0 a
  rw [Category.assoc, h.longest_down (by omega) (by omega) (by omega), ← Category.assoc,
    h.stairs_down (by omega) (by omega), Category.assoc]

variable {a b : ℕ}

theorem sideIdempotent_comp_splitUp (hab : a + b + 1 = m) :
    h.sideIdempotent a (b + 1) ≫ h.splitUp a b = h.splitUp a b := by
  have e₁ : (h.rightIdempotent a (b + 1) ≫ h.leftIdempotent a) ≫ h.rightIdempotent a (b + 1) =
      h.rightIdempotent a (b + 1) ≫ h.leftIdempotent a := by
    show h.rightIdempotent a (b + 1) * (h.leftIdempotent a * h.rightIdempotent a (b + 1)) =
      h.leftIdempotent a * h.rightIdempotent a (b + 1)
    rw [← mul_assoc, ← (h.commute_left_right (by omega)).eq, mul_assoc,
      h.rightIdempotent_mul_self (by omega)]
  have e₂ : ((h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫
      (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1)))) =
      (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) := by
    show h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a *
      (h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a) = _
    rw [← mul_assoc, h.left_succ_LSL (by omega)]
  show (h.rightIdempotent a (b + 1) ≫ h.leftIdempotent a) ≫ h.rightIdempotent a (b + 1) ≫ _ = _
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% h.shift_left_up hab, e₂]
  rfl

theorem splitUp_comp_sideIdempotent (hab : a + b + 1 = m) :
    h.splitUp a b ≫ h.sideIdempotent (a + 1) b = h.splitUp a b := by
  have e₁ : (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫
      h.sideIdempotent (a + 1) b = h.rightIdempotent (a + 1) b ≫
        (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) := by
    show h.leftIdempotent (a + 1) * h.rightIdempotent (a + 1) b *
      (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a) = _ * h.rightIdempotent (a + 1) b
    have hc : Commute (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a)
        (h.rightIdempotent (a + 1) b) :=
      ((h.commute_longest_longest (by omega) (by omega) le_rfl (by omega)).mul_right
        (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega))).mul_left
      ((h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).symm.mul_right
        (h.commute_stairs_stairs (by omega) (by omega) (by omega)))
    rw [mul_assoc, ← hc.eq, ← mul_assoc, ← mul_assoc, leftIdempotent_eq,
      h.left_LSL (by omega)]
  have e₂ : h.rightIdempotent a (b + 1) ≫
      (h.longest a (a + 1) b * h.stairs a (a + 1) b : End (h.obj a)) =
        h.rightIdempotent a (b + 1) := by
    show h.longest a (a + 1) b * h.stairs a (a + 1) b * h.rightIdempotent a (b + 1) = _
    rw [rightIdempotent_eq, ← mul_assoc, h.right_shift_LSL (by omega)]
  simp only [splitUp, Category.assoc]
  rw [e₁, ← reassoc_of% h.shift_right_up hab, reassoc_of% e₂]

theorem sideIdempotent_comp_splitDown (hab : a + b + 1 = m) :
    h.sideIdempotent (a + 1) b ≫ h.splitDown a b = h.splitDown a b := by
  have e₁ : h.sideIdempotent (a + 1) b ≫ h.leftIdempotent (a + 1) =
      h.leftIdempotent (a + 1) ≫ h.rightIdempotent (a + 1) b := by
    show h.leftIdempotent (a + 1) * (h.leftIdempotent (a + 1) * h.rightIdempotent (a + 1) b) =
      h.rightIdempotent (a + 1) b * h.leftIdempotent (a + 1)
    rw [← mul_assoc, h.leftIdempotent_mul_self (by omega), (h.commute_left_right (by omega)).eq]
  have e₂ : (h.longest a (a + 1) b * h.stairs a (a + 1) b : End (h.obj a)) ≫
      (h.longest a a (b + 1) * h.stairs a (a + 1) b : End (h.obj a)) =
        (h.longest a a (b + 1) * h.stairs a (a + 1) b : End (h.obj a)) := by
    show h.longest a a (b + 1) * h.stairs a (a + 1) b *
      (h.longest a (a + 1) b * h.stairs a (a + 1) b) = _
    rw [← mul_assoc, h.right_LSL_shift (by omega)]
  simp only [splitDown]
  rw [reassoc_of% e₁, reassoc_of% h.shift_right_down hab, e₂]

theorem splitDown_comp_sideIdempotent (hab : a + b + 1 = m) :
    h.splitDown a b ≫ h.sideIdempotent a (b + 1) = h.splitDown a b := by
  have e₁ : (h.longest a a (b + 1) * h.stairs a (a + 1) b : End (h.obj a)) ≫
      h.sideIdempotent a (b + 1) = h.leftIdempotent a ≫
        (h.longest a a (b + 1) * h.stairs a (a + 1) b : End (h.obj a)) := by
    show h.leftIdempotent a * h.rightIdempotent a (b + 1) *
      (h.longest a a (b + 1) * h.stairs a (a + 1) b) = _ * h.leftIdempotent a
    have hc : Commute (h.leftIdempotent a)
        (h.longest a a (b + 1) * h.stairs a (a + 1) b) := by
      rw [leftIdempotent_eq]
      exact ((h.commute_longest_longest (by omega) (by omega) le_rfl (by omega)).mul_right
          (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega))).mul_left
        ((h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).symm.mul_right
          (h.commute_stairs_stairs (by omega) (by omega) (by omega)))
    rw [mul_assoc, ← mul_assoc (h.rightIdempotent a (b + 1)), rightIdempotent_eq,
      h.right_LSL (by omega), hc.eq]
  have e₂ : h.leftIdempotent (a + 1) ≫
      (h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) =
        h.leftIdempotent (a + 1) := by
    show h.longest (a + 1) 0 a * h.stairs (a + 1) 0 a * h.leftIdempotent (a + 1) = _
    rw [leftIdempotent_eq, ← mul_assoc, longest_left, longest_left, stairs_left,
      longestWord, ← mul_assoc, ((h.left (a + 1) (by omega)).mono (by omega : a ≤ a + 1)
        ).longestWord_staircase_longestWord]
  simp only [splitDown, Category.assoc]
  rw [e₁, ← reassoc_of% h.shift_left_down hab, reassoc_of% e₂]

/-- Two steps up vanish. -/
theorem splitUp_comp_splitUp (hab : a + b + 1 + 1 = m) :
    h.splitUp a (b + 1) ≫ h.splitUp (a + 1) b = 0 := by
  have e₁ : (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫
      h.rightIdempotent (a + 1) (b + 1) = h.rightIdempotent (a + 1) (b + 1) ≫
        (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) := by
    have hc : Commute (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a)
        (h.rightIdempotent (a + 1) (b + 1)) :=
      ((h.commute_longest_longest (by omega) (by omega) le_rfl (by omega)).mul_right
        (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega))).mul_left
      ((h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).symm.mul_right
        (h.commute_stairs_stairs (by omega) (by omega) (by omega)))
    exact hc.eq.symm
  have e₂ : h.rightIdempotent a (b + 1 + 1) ≫
      (h.longest a (a + 1) (b + 1) * h.stairs a (a + 1) (b + 1) : End (h.obj a)) =
        h.rightIdempotent a (b + 1 + 1) := by
    show h.longest a (a + 1) (b + 1) * h.stairs a (a + 1) (b + 1) * _ = _
    rw [rightIdempotent_eq, ← mul_assoc, h.right_shift_LSL (by omega)]
  have e₃ : (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫
      h.up (a + 1) = h.up (a + 1) ≫
        (h.longest (a + 1 + 1) 0 (a + 1) * h.stairs (a + 1 + 1) 0 a :
          End (h.obj (a + 1 + 1))) := by
    show (h.stairs (a + 1) 0 a ≫ h.longest (a + 1) 0 (a + 1)) ≫ _ =
      h.up (a + 1) ≫ h.stairs (a + 1 + 1) 0 a ≫ h.longest (a + 1 + 1) 0 (a + 1)
    rw [Category.assoc, h.longest_up (by omega) (by omega) (by omega), ← Category.assoc,
      h.stairs_up (by omega) (by omega), Category.assoc]
  have N := h.left (a + 1 + 1) (by omega)
  obtain ⟨w, hw⟩ : ∃ w, h.longest (a + 1 + 1) 0 (a + 1 + 1) * h.stairs (a + 1 + 1) 0 a =
      w * h.cross (a + 1 + 1) a := by
    refine ⟨-(longestWord (h.cross (a + 1 + 1)) (a + 1 + 1) * h.dot (a + 1 + 1) (a + 1)) *
      h.stairs (a + 1 + 1) 0 a, ?_⟩
    have hc : Commute (h.cross (a + 1 + 1) a) (h.stairs (a + 1 + 1) 0 a) :=
      h.commute_stairs fun p _ hp =>
        N.dot_far a p (by omega) (by omega) (by omega) (by omega)
    rw [longest_left, mul_assoc _ _ (h.cross _ a), ← hc.eq, ← mul_assoc,
      ← N.longestWord_eq_mul (by omega) le_rfl]
  obtain ⟨w', hw'⟩ : ∃ w', h.rightIdempotent a (b + 1 + 1) = h.cross a a * w' :=
    ⟨_, (congrArg (· * h.stairs a a (b + 1 + 1)) ((h.right a (b + 1 + 1) (by omega)
      ).longestWord_eq_mul' (i := 0) (by omega) le_rfl)).trans (mul_assoc _ _ _)⟩
  have e₄ : (h.longest (a + 1 + 1) 0 (a + 1) * h.stairs (a + 1 + 1) 0 a :
      End (h.obj (a + 1 + 1))) ≫
      (h.longest (a + 1 + 1) 0 (a + 1 + 1) * h.stairs (a + 1 + 1) 0 (a + 1) :
        End (h.obj (a + 1 + 1))) = h.cross (a + 1 + 1) a ≫ w := by
    show h.longest _ 0 _ * h.stairs _ 0 (a + 1) * (h.longest _ 0 (a + 1) * h.stairs _ 0 a) =
      w * h.cross _ a
    rw [← mul_assoc, h.left_succ_LSL (a := a + 1) (by omega), hw]
  have e₅ : h.cross (a + 1 + 1) a ≫ h.cross (a + 1 + 1) a = 0 := N.sq a (by omega)
  simp only [splitUp, Category.assoc]
  rw [reassoc_of% e₁, ← reassoc_of% h.shift_right_up (b := b + 1) (by omega), reassoc_of% e₂,
    reassoc_of% e₃, e₄, show h.rightIdempotent a (b + 1 + 1) = w' ≫ h.cross a a from hw',
    Category.assoc, reassoc_of% h.up_up (show a + 1 < m by omega), reassoc_of% e₅,
    Limits.zero_comp, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

section extremal

/-- Between the longest word and the cycle on the left, dots survive only at the top. -/
lemma left_pow_descending {p : ℕ} (ha : a + 1 ≤ m) (hp : p ≤ a) :
    h.longest (a + 1) 0 (a + 1) *
        (h.dot (a + 1) a ^ p * h.descending (a + 1) a) =
      if p = a then (-1) ^ a * h.longest (a + 1) 0 (a + 1) else 0 := by
  rw [longest_left, descending]
  exact (h.left (a + 1) ha).longestWord_mul_pow_descendingWord a.lt_succ_self hp

/-- Between the longest word and the cycle on the right, dots survive only at the top. -/
lemma right_pow_ascending {q : ℕ} (hab : a + (b + 1) = m) (hq : q ≤ b) :
    h.longest a a (b + 1) *
        (h.dot a a ^ q * h.ascending a a b) =
      if q = b then h.longest a a (b + 1) else 0 := by
  simpa [longest, ascending] using NilHeckeRelations.longestWord_mul_pow_ascendingWord
    (h.right a (b + 1) hab) b.lt_succ_self hq

end extremal

/-- Up then down, with the crossings collected in one word. -/
lemma splitUp_comp_splitDown (hab : a + b + 1 + 1 = m) :
    h.splitUp (a + 1) b ≫ h.splitDown (a + 1) b =
      (h.stairs (a + 1) (a + 1) (b + 1) ≫
          h.ascending (a + 1) (a + 1) b ≫
          h.stairs (a + 1) 0 (a + 1) ≫ h.descending (a + 1) a) ≫
        (h.up (a + 1) ≫ h.cross (a + 1 + 1) a ≫ h.down (a + 1)) ≫
        h.longest (a + 1) 0 (a + 1) ≫ h.longest (a + 1) (a + 1) (b + 1) := by
  have e₁ : (h.longest (a + 1 + 1) 0 (a + 1 + 1) * h.stairs (a + 1 + 1) 0 (a + 1) :
      End (h.obj (a + 1 + 1))) ≫ h.leftIdempotent (a + 1 + 1) =
      h.stairs (a + 1 + 1) 0 (a + 1) ≫ (h.descending (a + 1 + 1) a ≫
        h.cross (a + 1 + 1) a) ≫ h.longest (a + 1 + 1) 0 (a + 1) := by
    show h.leftIdempotent _ * (h.longest _ 0 _ * h.stairs _ 0 (a + 1)) =
      h.longest _ 0 (a + 1) * (h.cross _ a * h.descending _ a) * h.stairs _ 0 (a + 1)
    rw [leftIdempotent_eq, ← mul_assoc, h.left_LSL (by omega), longest_left, longest_left]
    rfl
  have e₂ : h.longest (a + 1 + 1) 0 (a + 1) ≫ h.down (a + 1) =
      h.down (a + 1) ≫ h.longest (a + 1) 0 (a + 1) :=
    h.longest_down (by omega) (by omega) (by omega)
  have e₃ : h.descending (a + 1) a ≫ h.up (a + 1) =
      h.up (a + 1) ≫ h.descending (a + 1 + 1) a :=
    descendingWord_comp fun p hp => h.cross_up (by omega) (by omega) (by omega)
  have e₄ : h.stairs (a + 1) 0 (a + 1) ≫ h.up (a + 1) =
      h.up (a + 1) ≫ h.stairs (a + 1 + 1) 0 (a + 1) := h.stairs_up (by omega) (by omega)
  -- the crossings of the right side, all but the first strand
  have hT : ∀ p, a + 1 + 1 ≤ p → p + 1 < a + 1 + 1 + b →
      (h.cross (a + 1) p ≫ h.up (a + 1) ≫ h.cross (a + 1 + 1) a ≫ h.down (a + 1)) =
        (h.up (a + 1) ≫ h.cross (a + 1 + 1) a ≫ h.down (a + 1)) ≫ h.cross (a + 1) p := by
    intro p hp hp'
    rw [reassoc_of% h.cross_up (a := a + 1) (p := p) (by omega) (by omega) (by omega),
      ← Category.assoc (h.cross (a + 1 + 1) p),
      show h.cross (a + 1 + 1) p ≫ h.cross (a + 1 + 1) a =
        h.cross (a + 1 + 1) a ≫ h.cross (a + 1 + 1) p from
        (h.cross_cross (by omega) (by omega) (by omega) (by omega)).eq]
    simp only [Category.assoc]
    rw [h.cross_down (by omega) (by omega) (by omega)]
  have e₅ : h.longest (a + 1) (a + 1 + 1) b ≫
      (h.up (a + 1) ≫ h.cross (a + 1 + 1) a ≫ h.down (a + 1)) =
      (h.up (a + 1) ≫ h.cross (a + 1 + 1) a ≫ h.down (a + 1)) ≫
        h.longest (a + 1) (a + 1 + 1) b :=
    longestWord_comp fun p hp => hT (a + 1 + 1 + p) (by omega) (by omega)
  have e₆ : h.rightIdempotent (a + 1) (b + 1) =
      h.stairs (a + 1) (a + 1) (b + 1) ≫ h.ascending (a + 1) (a + 1) b ≫
        h.longest (a + 1) (a + 1 + 1) b := by
    show h.longest _ (a + 1) (b + 1) * h.stairs _ (a + 1) (b + 1) = _ * _ * _
    rw [h.longest_right_shift (a + 1) b]
    exact congrArg (· * _) ((h.right (a + 1) (b + 1) (by omega)).longestWord_eq_ascending
      b.lt_succ_self)
  have e₇ : h.longest (a + 1) (a + 1 + 1) b ≫ h.stairs (a + 1) 0 (a + 1) =
      h.stairs (a + 1) 0 (a + 1) ≫ h.longest (a + 1) (a + 1 + 1) b :=
    (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).eq.symm
  have e₈ : h.longest (a + 1) (a + 1 + 1) b ≫ h.descending (a + 1) a =
      h.descending (a + 1) a ≫ h.longest (a + 1) (a + 1 + 1) b :=
    (semiconjBy_descendingWord fun p hp => ((h.commute_longest fun q hq hq' =>
      (h.cross_cross (by omega) (by omega) (by omega) (by omega))).symm :
        Commute _ (h.cross (a + 1) p))).eq.symm
  have e₉ : h.longest (a + 1) (a + 1 + 1) b ≫ h.longest (a + 1) 0 (a + 1) ≫
      (h.longest (a + 1) (a + 1) (b + 1) * h.stairs (a + 1) (a + 1 + 1) b :
        End (h.obj (a + 1))) =
      h.longest (a + 1) 0 (a + 1) ≫ h.longest (a + 1) (a + 1) (b + 1) := by
    show h.longest _ (a + 1) (b + 1) * h.stairs _ (a + 1 + 1) b * h.longest _ 0 (a + 1) *
      h.longest _ (a + 1 + 1) b = h.longest _ (a + 1) (b + 1) * h.longest _ 0 (a + 1)
    rw [mul_assoc, (h.commute_longest_longest (by omega) (by omega) (by omega) (by omega)).eq,
      ← mul_assoc, h.right_LSL_shift (by omega)]
  simp only [splitUp, splitDown, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, ← reassoc_of% e₄, ← reassoc_of% e₃, e₆]
  simp only [Category.assoc]
  rw [reassoc_of% e₇, reassoc_of% e₈, reassoc_of% e₅, e₉]

/-- Down then up, with the crossings collected in one word. -/
lemma splitDown_comp_splitUp (hab : a + b + 1 + 1 = m) :
    h.splitDown a (b + 1) ≫ h.splitUp a (b + 1) =
      (h.stairs (a + 1) (a + 1) (b + 1) ≫
          h.ascending (a + 1) (a + 1) b ≫
          h.stairs (a + 1) 0 (a + 1) ≫ h.descending (a + 1) a) ≫
        (h.down a ≫ h.cross a a ≫ h.up a) ≫
        h.longest (a + 1) 0 (a + 1) ≫ h.longest (a + 1) (a + 1) (b + 1) := by
  have e₁ : (h.longest a a (b + 1 + 1) * h.stairs a (a + 1) (b + 1) : End (h.obj a)) ≫
      h.rightIdempotent a (b + 1 + 1) =
      h.stairs a (a + 1) (b + 1) ≫ (h.ascending a (a + 1) b ≫
        h.cross a a) ≫ h.longest a (a + 1) (b + 1) := by
    show h.rightIdempotent _ _ * (h.longest _ _ _ * h.stairs _ _ _) =
      h.longest _ _ _ * (h.cross _ _ * h.ascending _ _ b) * h.stairs _ _ _
    rw [rightIdempotent_eq, ← mul_assoc, h.right_LSL (by omega), longest_right_shift]
    refine congrArg (· * _) (((h.right a (b + 1 + 1) (by omega)).longestWord_eq_ascending
      (Nat.lt_succ_self _)).trans ?_)
    rw [ascendingWord_succ_eq, ascending]
    simp only [show ∀ p, a + 1 + p = a + (p + 1) by omega, Nat.add_zero]
  have e₂ : h.longest a (a + 1) (b + 1) ≫ h.up a =
      h.up a ≫ h.longest (a + 1) (a + 1) (b + 1) :=
    h.longest_up (by omega) (by omega) (by omega)
  have e₃ : h.ascending (a + 1) (a + 1) b ≫ h.down a =
      h.down a ≫ h.ascending a (a + 1) b :=
    ascendingWord_comp fun p hp => h.cross_down (by omega) (by omega) (by omega)
  have e₄ : h.stairs (a + 1) (a + 1) (b + 1) ≫ h.down a =
      h.down a ≫ h.stairs a (a + 1) (b + 1) := h.stairs_down (by omega) (by omega)
  have hT : ∀ p, p + 1 < a →
      (h.cross (a + 1) p ≫ h.down a ≫ h.cross a a ≫ h.up a) =
        (h.down a ≫ h.cross a a ≫ h.up a) ≫ h.cross (a + 1) p := by
    intro p hp
    rw [reassoc_of% h.cross_down (a := a) (p := p) (by omega) (by omega) (by omega),
      ← Category.assoc (h.cross a p),
      show h.cross a p ≫ h.cross a a = h.cross a a ≫ h.cross a p from
        (h.cross_cross (by omega) (by omega) (by omega) (by omega)).eq.symm]
    simp only [Category.assoc]
    rw [h.cross_up (by omega) (by omega) (by omega)]
  have e₅ : h.longest (a + 1) 0 a ≫ (h.down a ≫ h.cross a a ≫ h.up a) =
      (h.down a ≫ h.cross a a ≫ h.up a) ≫ h.longest (a + 1) 0 a :=
    longestWord_comp fun p hp => hT (0 + p) (by omega)
  have e₆ : h.leftIdempotent (a + 1) =
      h.stairs (a + 1) 0 (a + 1) ≫ h.descending (a + 1) a ≫
        h.longest (a + 1) 0 a := by
    rw [leftIdempotent_eq, longest_left, longest_left]
    rfl
  have e₇ : h.longest (a + 1) 0 a ≫ h.stairs (a + 1) (a + 1) (b + 1) =
      h.stairs (a + 1) (a + 1) (b + 1) ≫ h.longest (a + 1) 0 a :=
    (h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)).eq.symm
  have e₈ : h.longest (a + 1) 0 a ≫ h.ascending (a + 1) (a + 1) b =
      h.ascending (a + 1) (a + 1) b ≫ h.longest (a + 1) 0 a :=
    (semiconjBy_ascendingWord fun p hp => ((h.commute_longest fun q hq hq' =>
      (h.cross_cross (by omega) (by omega) (by omega) (by omega)).symm).symm :
        Commute (h.longest (a + 1) 0 a) (h.cross (a + 1) (a + 1 + p)))).eq.symm
  have e₉ : h.longest (a + 1) 0 a ≫ h.longest (a + 1) (a + 1) (b + 1) ≫
      (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) =
      h.longest (a + 1) 0 (a + 1) ≫ h.longest (a + 1) (a + 1) (b + 1) := by
    show h.longest _ 0 (a + 1) * h.stairs _ 0 a * h.longest _ (a + 1) (b + 1) *
      h.longest _ 0 a = h.longest _ (a + 1) (b + 1) * h.longest _ 0 (a + 1)
    rw [mul_assoc, ← (h.commute_longest_longest (by omega) (by omega) (by omega) (by omega)).eq,
      ← mul_assoc, h.left_succ_LSL (by omega),
      (h.commute_longest_longest (by omega) (by omega) (by omega) (by omega)).eq]
  have e₀ : (h.stairs (a + 1) 0 (a + 1) ≫ h.descending (a + 1) a) ≫
      h.stairs (a + 1) (a + 1) (b + 1) ≫
        h.ascending (a + 1) (a + 1) b =
      h.stairs (a + 1) (a + 1) (b + 1) ≫
        h.ascending (a + 1) (a + 1) b ≫
        h.stairs (a + 1) 0 (a + 1) ≫ h.descending (a + 1) a := by
    show h.ascending _ _ b * h.stairs _ _ _ * (h.descending _ a * h.stairs _ _ _) =
      h.descending _ a * h.stairs _ _ _ * h.ascending _ _ b * h.stairs _ _ _
    have hd : Commute (h.descending (a + 1) a * h.stairs (a + 1) 0 (a + 1))
        (h.ascending (a + 1) (a + 1) b *
          h.stairs (a + 1) (a + 1) (b + 1)) := by
      refine Commute.mul_left (Commute.mul_right ?_ ?_) (Commute.mul_right ?_ ?_)
      · exact (semiconjBy_descendingWord fun p hp => (semiconjBy_ascendingWord fun q hq =>
          h.cross_cross (by omega) (by omega) (by omega) (by omega) :
            Commute (h.cross (a + 1) p) (h.ascending _ _ b)).symm).symm
      · exact (semiconjBy_descendingWord fun p hp => ((h.commute_stairs fun q hq hq' =>
          h.cross_dot (by omega) (by omega)) : Commute (h.cross (a + 1) p) _).symm).symm
      · exact semiconjBy_ascendingWord fun p hp => ((h.commute_stairs fun q hq hq' =>
          h.cross_dot (by omega) (by omega)).symm :
            Commute (h.stairs (a + 1) 0 (a + 1)) (h.cross (a + 1) (a + 1 + p)))
      · exact h.commute_stairs_stairs (by omega) (by omega) (by omega)
    rw [← hd.eq]
    simp only [mul_assoc]
  simp only [splitUp, splitDown, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, ← reassoc_of% e₄, ← reassoc_of% e₃, e₆]
  simp only [Category.assoc]
  rw [reassoc_of% e₇, reassoc_of% e₈, reassoc_of% e₅, e₉]
  simp only [← Category.assoc] at e₀ ⊢
  rw [e₀]

/-- An endomorphism of every object that passes the dots, the crossings and a strand moving up
passes the map of summands. -/
lemma comp_splitUp {φ : ∀ a, End (h.obj a)} (hab : a + b + 1 = m)
    (hdot : ∀ a ≤ m, ∀ p < m, Commute (φ a) (h.dot a p))
    (hcross : ∀ a ≤ m, ∀ p, p + 1 < m → (p + 1 < a ∨ a ≤ p) → Commute (φ a) (h.cross a p))
    (hup : φ a ≫ h.up a = h.up a ≫ φ (a + 1)) :
    φ a ≫ h.splitUp a b = h.splitUp a b ≫ φ (a + 1) := by
  have e₁ : φ a ≫ h.rightIdempotent a (b + 1) = h.rightIdempotent a (b + 1) ≫ φ a :=
    ((h.commute_longest fun p hp hp' => hcross a (by omega) p (by omega) (.inr hp)).mul_right
      (h.commute_stairs fun p hp hp' => hdot a (by omega) p (by omega))).eq.symm
  have e₂ : φ (a + 1) ≫ (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a :
      End (h.obj (a + 1))) =
      (h.longest (a + 1) 0 (a + 1) * h.stairs (a + 1) 0 a : End (h.obj (a + 1))) ≫ φ (a + 1) :=
    ((h.commute_longest fun p hp hp' => hcross (a + 1) (by omega) p (by omega)
      (.inl (by omega))).mul_right
      (h.commute_stairs fun p hp hp' => hdot (a + 1) (by omega) p (by omega))).eq.symm
  simp only [splitUp, Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% hup, e₂]

section pad

/-- A sum of powers of two commuting elements of total degree `e + l - 1`, split after the first
`e` terms. -/
lemma geomSum_add {A : Type*} [Ring A] (x y : A) (e l : ℕ) :
    ∑ r ∈ range (e + l), x ^ r * y ^ (e + l - 1 - r) =
      (∑ r ∈ range e, x ^ r * y ^ (e - 1 - r)) * y ^ l +
        x ^ e * ∑ r ∈ range l, x ^ r * y ^ (l - 1 - r) := by
  rw [sum_range_add, sum_mul, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun r hr => ?_) (sum_congr rfl fun r hr => ?_)
  · rw [mem_range] at hr
    rw [mul_assoc, ← pow_add, show e + l - 1 - r = e - 1 - r + l by omega]
  · rw [← mul_assoc, ← pow_add, show e + l - 1 - (e + r) = l - 1 - r by omega]

variable (e : ℕ)

/-- The coefficients multiplied by the `e`th power of the variable. -/
def padCoeff (a l : ℕ) : End (h.obj a) := if l < e then 0 else h.coeff a (l - e)

lemma sum_padCoeff (a : ℕ) (f : ℕ → End (h.obj a)) :
    ∑ l ∈ range (d + e + 1), h.padCoeff e a l * f l =
      ∑ l ∈ range (d + 1), h.coeff a l * f (e + l) := by
  rw [show d + e + 1 = e + (d + 1) by omega, sum_range_add,
    sum_eq_zero fun l hl => by rw [padCoeff, if_pos (mem_range.1 hl), zero_mul], zero_add]
  exact sum_congr rfl fun l _ => by
    rw [padCoeff, if_neg (by omega), Nat.add_sub_cancel_left]

lemma commute_padCoeff {a : ℕ} {z : End (h.obj a)} (hz : ∀ l, Commute (h.coeff a l) z) (l : ℕ) :
    Commute (h.padCoeff e a l) z := by
  rw [padCoeff]
  split_ifs
  exacts [Commute.zero_left _, hz _]

/-- The chain of degree `d + e`, with `e` dots on the strand that moves down. -/
@[simps]
def pad : SerreChain C m (d + e) where
  obj := h.obj
  dot := h.dot
  cross := h.cross
  up := h.up
  down a := (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) ≫ h.down a
  coeff := h.padCoeff e
  left := h.left
  right := h.right
  cross_cross := h.cross_cross
  dot_dot := h.dot_dot
  cross_dot := h.cross_dot
  coeff_cross ha hp hp' := h.commute_padCoeff e (fun _ => h.coeff_cross ha hp hp') _
  coeff_dot ha hp := h.commute_padCoeff e (fun _ => h.coeff_dot ha hp) _
  coeff_top a ha := by
    rw [padCoeff, if_neg (by omega), Nat.add_sub_cancel, h.coeff_top a ha]
  dot_up := h.dot_up
  dot_down {a p} ha hp := by
    have hc : h.dot (a + 1) p ≫ (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) =
        (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) ≫ h.dot (a + 1) p :=
      ((h.dot_dot (by omega) (by omega) hp).pow_left e).eq
    rw [reassoc_of% hc, h.dot_down ha hp, Category.assoc]
  cross_up := h.cross_up
  cross_down {a p} ha hp hp' := by
    have hd : Commute (h.dot (a + 1) a) (h.cross (a + 1) p) := by
      rcases hp' with hp' | hp'
      · exact ((h.left (a + 1) (by omega)).dot_far p a (by omega) (by omega) (by omega)
          (by omega)).symm
      · exact (h.cross_dot (by omega) (by omega)).symm
    have hc : h.cross (a + 1) p ≫ (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) =
        (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) ≫ h.cross (a + 1) p := (hd.pow_left e).eq
    rw [reassoc_of% hc, h.cross_down ha hp hp', Category.assoc]
  up_up := h.up_up
  up_down {a} ha := by
    have hp : (h.dot (a + 1) a ^ e : End (h.obj (a + 1))) ≫ h.down a =
        h.down a ≫ (h.dot a a ^ e : End (h.obj a)) := by
      induction e with
      | zero => simp [End.one_def]
      | succ e ih =>
        rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
          ← Category.assoc, h.dot_down ha ha, Category.assoc]
    rw [hp, reassoc_of% h.up_down ha, sum_padCoeff]
    show h.dot a a ^ e * (∑ l ∈ range (d + 1), h.coeff a l * h.dot a a ^ l) = _
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by
      rw [← mul_assoc, ← ((h.coeff_dot (by omega) ha).pow_right e).eq, mul_assoc, ← pow_add]
  down_up {a} ha := by
    rw [Category.assoc, h.down_up ha, sum_padCoeff]
    show (∑ l ∈ range (d + 1), h.coeff (a + 1) l * h.dot (a + 1) a ^ l) * h.dot (a + 1) a ^ e = _
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by rw [mul_assoc, ← pow_add, Nat.add_comm e l]
  braid {a} ha := by
    set x := h.dot (a + 1) a with hx
    set y := h.dot (a + 1) (a + 1) with hy
    set P : End (h.obj (a + 1)) := ∑ l ∈ range (d + 1), h.coeff (a + 1) l * y ^ l with hP
    set G : End (h.obj (a + 1)) := ∑ r ∈ range e, x ^ r * y ^ (e - 1 - r) with hG
    have hpow : ∀ (p : ℕ) (n : ℕ), p < m →
        (h.dot (a + 1) p ^ n : End (h.obj (a + 1))) ≫ h.up (a + 1) =
          h.up (a + 1) ≫ (h.dot (a + 1 + 1) p ^ n : End (h.obj (a + 1 + 1))) := by
      intro p n hp
      induction n with
      | zero => simp [End.one_def]
      | succ n ih =>
        rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
          ← Category.assoc, h.dot_up (by omega) hp, Category.assoc]
    have hG' : G ≫ h.up (a + 1) = h.up (a + 1) ≫ (∑ r ∈ range e, h.dot (a + 1 + 1) a ^ r *
        h.dot (a + 1 + 1) (a + 1) ^ (e - 1 - r) : End (h.obj (a + 1 + 1))) := by
      rw [hG, Preadditive.sum_comp, Preadditive.comp_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [End.mul_def, End.mul_def, Category.assoc, hx, hy, hpow _ _ (by omega),
        ← Category.assoc, hpow _ _ (by omega), Category.assoc]
    -- the dots on the moving strand are carried through the crossing
    have hswap : h.cross (a + 1 + 1) a ≫
        (h.dot (a + 1 + 1) (a + 1) ^ e : End (h.obj (a + 1 + 1))) ≫ h.down (a + 1) =
        (h.dot (a + 1 + 1) a ^ e : End (h.obj (a + 1 + 1))) ≫ h.cross (a + 1 + 1) a ≫
            h.down (a + 1) -
          (∑ r ∈ range e, h.dot (a + 1 + 1) a ^ r *
            h.dot (a + 1 + 1) (a + 1) ^ (e - 1 - r) : End (h.obj (a + 1 + 1))) ≫
            h.down (a + 1) := by
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.sub_comp]
      refine congrArg (· ≫ h.down (a + 1)) ?_
      show h.dot (a + 1 + 1) (a + 1) ^ e * h.cross (a + 1 + 1) a =
        h.cross (a + 1 + 1) a * h.dot (a + 1 + 1) a ^ e - _
      rw [(h.left (a + 1 + 1) (by omega)).pow_dot_mul_cross (by omega) e]
      refine congrArg _ (sum_range_reflect _ e).symm |>.trans ?_
      refine congrArg _ (sum_congr rfl fun r hr => ?_)
      rw [mem_range] at hr
      rw [show e - 1 - (e - 1 - r) = r by omega]
      exact ((h.dot_dot (by omega) (by omega) (by omega)).pow_pow _ _).eq.symm
    rw [hswap, Preadditive.comp_sub, Category.assoc,
      ← reassoc_of% hpow a e (by omega), ← reassoc_of% hG', h.up_down ha, ← hP,
      ← sub_add, ← Preadditive.comp_sub, h.braid ha, sum_padCoeff]
    show (∑ l ∈ range (d + 1), h.coeff (a + 1) l *
      ∑ r ∈ range l, x ^ r * y ^ (l - 1 - r)) * x ^ e + P * G = _
    have hxy : Commute x y := h.dot_dot (by omega) (by omega) (by omega)
    rw [hP, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have h₁ : Commute (y ^ l) G := Commute.sum_right _ _ _ fun r _ =>
      (hxy.symm.pow_pow l r).mul_right (Commute.pow_pow_self y l _)
    have h₂ : Commute (∑ r ∈ range l, x ^ r * y ^ (l - 1 - r)) (x ^ e) :=
      Commute.sum_left _ _ _ fun r _ =>
        (Commute.pow_pow_self x r e).mul_left (hxy.symm.pow_pow _ e)
    rw [mul_assoc, mul_assoc, ← mul_add, geomSum_add, h₁.eq, h₂.eq, hG,
      add_comm (x ^ e * _)]

end pad

end SerreChain

section main

namespace SerreChain

variable {C : Type u} [Category.{v} C] [Preadditive C] {d : ℕ} (h : SerreChain C (d + 1) d)

/-- The middle of the split complex. -/
theorem splitDown_comp_splitUp_add {a b : ℕ} (hab : a + b + 1 = d) :
    ((-1 : ℤ) ^ a) • (h.splitDown a (b + 1) ≫ h.splitUp a (b + 1)) +
        ((-1 : ℤ) ^ (a + 1)) • (h.splitUp (a + 1) b ≫ h.splitDown (a + 1) b) =
      h.sideIdempotent (a + 1) (b + 1) := by
  have hca : ∀ {l p}, l ≤ a + 1 → p + 1 < l →
      Commute (h.cross (a + 1) p) (h.longest (a + 1) (a + 1) (b + 1)) := fun hl hp =>
    h.commute_longest fun q hq hq' => h.cross_cross (by omega) (by omega) (by omega) (by omega)
  rw [h.splitDown_comp_splitUp (by omega), h.splitUp_comp_splitDown (by omega), pow_succ,
    mul_neg_one, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Preadditive.comp_sub,
    ← Preadditive.sub_comp, h.braid (by omega)]
  set L := h.longest (a + 1) 0 (a + 1)
  set R := h.longest (a + 1) (a + 1) (b + 1)
  set D := h.descending (a + 1) a
  set A := h.ascending (a + 1) (a + 1) b
  set S := h.stairs (a + 1) 0 (a + 1)
  set S' := h.stairs (a + 1) (a + 1) (b + 1)
  set x := h.dot (a + 1) a
  set y := h.dot (a + 1) (a + 1)
  show ((-1 : ℤ) ^ a) • ((R * L) * (∑ l ∈ range (d + 1), h.coeff (a + 1) l *
    ∑ r ∈ range l, x ^ r * y ^ (l - 1 - r)) * (D * S * A * S')) = h.sideIdempotent (a + 1) (b + 1)
  have hterm : ∀ l ≤ d, ∀ r < l, R * L * (h.coeff (a + 1) l * (x ^ r * y ^ (l - 1 - r))) *
      (D * S * A * S') = if r = a ∧ l = d then
        (-1) ^ a * (h.coeff (a + 1) l * h.sideIdempotent (a + 1) (b + 1)) else 0 := by
    intro l hl r hr
    set q := l - 1 - r with hq
    have hLR : Commute L R := h.commute_longest_longest (by omega) (by omega) le_rfl (by omega)
    have hcL : Commute (h.coeff (a + 1) l) (R * L) :=
      (h.commute_longest fun p hp hp' => h.coeff_cross (by omega) (by omega) (by omega)).mul_right
        (h.commute_longest fun p hp hp' => h.coeff_cross (by omega) (by omega) (by omega))
    have hxR : Commute x R := h.commute_longest fun p hp hp' =>
      (h.cross_dot (by omega) (by omega)).symm
    have hyD : Commute y D := semiconjBy_descendingWord fun p hp =>
      (h.cross_dot (by omega) (by omega)).symm
    have hSR : Commute R S := h.commute_longest_stairs (by omega) (by omega) (by omega) (by omega)
    have hDR : Commute R D := semiconjBy_descendingWord fun p hp =>
      (h.commute_longest fun q hq hq' =>
        h.cross_cross (by omega) (by omega) (by omega) (by omega)).symm
    have hyS : Commute y S := h.commute_stairs fun p hp hp' =>
      h.dot_dot (by omega) (by omega) (by omega)
    calc R * L * (h.coeff (a + 1) l * (x ^ r * y ^ q)) * (D * S * A * S')
        = h.coeff (a + 1) l * (L * R * x ^ r * (y ^ q * D) * S * A * S') := by
          rw [← mul_assoc (R * L), ← hcL.eq, ← hLR.eq]; simp only [mul_assoc]
      _ = h.coeff (a + 1) l * (L * (R * x ^ r) * D * (y ^ q * S) * A * S') := by
          rw [(hyD.pow_left q).eq]; simp only [mul_assoc]
      _ = h.coeff (a + 1) l * (L * x ^ r * (R * D) * S * (y ^ q * A) * S') := by
          rw [← (hxR.pow_left r).eq, (hyS.pow_left q).eq]; simp only [mul_assoc]
      _ = h.coeff (a + 1) l * ((L * (x ^ r * D)) * (R * S) * (y ^ q * A) * S') := by
          rw [hDR.eq]; simp only [mul_assoc]
      _ = h.coeff (a + 1) l * ((L * (x ^ r * D)) * S * (R * (y ^ q * A)) * S') := by
          rw [hSR.eq]; simp only [mul_assoc]
      _ = _ := by
        rcases le_or_gt r a with hra | hra
        · rw [h.left_pow_descending (by omega) hra]
          by_cases hr' : r = a
          · rw [if_pos hr', h.right_pow_ascending (a := a + 1) (by omega) (by omega)]
            by_cases hl' : l = d
            · rw [if_pos (by omega), if_pos ⟨hr', hl'⟩, sideIdempotent, leftIdempotent_eq,
                rightIdempotent_eq]
              simp only [mul_assoc]
              rw [((Commute.neg_one_left (h.coeff (a + 1) l)).pow_left a).left_comm]
            · rw [if_neg (by omega), if_neg fun e => hl' e.2]
              simp
          · rw [if_neg hr', if_neg fun e => hr' e.1]
            simp
        · rw [h.right_pow_ascending (a := a + 1) (by omega) (by omega), if_neg (by omega),
            if_neg fun e => hra.ne' e.1]
          simp
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun l hl => sum_congr rfl fun r hr =>
    hterm l (by rw [mem_range] at hl; omega) r (mem_range.1 hr),
    sum_eq_single d (fun l _ hl => sum_eq_zero fun r _ => if_neg fun e => hl e.2)
      (fun hd => absurd (mem_range.2 d.lt_succ_self) hd),
    sum_eq_single a (fun r _ hr => if_neg fun e => hr e.1)
      (fun ha => absurd (mem_range.2 (by omega)) ha),
    if_pos ⟨rfl, rfl⟩, h.coeff_top _ (by omega), one_mul, ← Int.cast_smul_eq_zsmul
      (End (h.obj (a + 1))), smul_eq_mul, ← mul_assoc]
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add, Even.neg_one_pow ⟨a, rfl⟩, one_mul]

/-- The first end of the split complex. -/
theorem splitUp_comp_splitDown_first : h.splitUp 0 d ≫ h.splitDown 0 d =
    h.sideIdempotent 0 (d + 1) := by
  have h0 : ∀ a, h.longest a 0 0 = 1 := fun a => rfl
  have hs : ∀ a, h.stairs a 0 0 = 1 := fun a => rfl
  have h1 : ∀ a, h.longest a 0 1 = 1 := fun a => by simp [longest, longestWord, descendingWord]
  have hs1 : ∀ a, h.stairs a 0 1 = 1 := fun a => by simp [stairs, staircase, initialProduct]
  have e : (h.longest 1 0 1 * h.stairs 1 0 0 : End (h.obj 1)) ≫ h.leftIdempotent 1 ≫ h.down 0 =
      h.down 0 := by
    rw [leftIdempotent_eq, h1, hs, hs1, one_mul, End.one_def, Category.id_comp, Category.id_comp]
  simp only [splitUp, splitDown, Category.assoc]
  rw [reassoc_of% e, reassoc_of% h.up_down (show 0 < d + 1 by omega)]
  show h.longest 0 0 (d + 1) * h.stairs 0 (0 + 1) d *
    (∑ l ∈ range (d + 1), h.coeff 0 l * h.dot 0 0 ^ l) * h.rightIdempotent 0 (d + 1) = _
  have hterm : ∀ l ≤ d, h.longest 0 0 (d + 1) * h.stairs 0 (0 + 1) d *
      (h.coeff 0 l * h.dot 0 0 ^ l) * h.rightIdempotent 0 (d + 1) =
        h.coeff 0 l * if l = d then h.rightIdempotent 0 (d + 1) else 0 := by
    intro l hl
    have hc : Commute (h.coeff 0 l) (h.longest 0 0 (d + 1) * h.stairs 0 (0 + 1) d) :=
      (h.commute_longest fun p _ hp => h.coeff_cross (by omega) (by omega) (by omega)).mul_right
        (h.commute_stairs fun p _ hp => h.coeff_dot (by omega) (by omega))
    have hx : Commute (h.dot 0 0) (h.longest 0 (0 + 1) d) := h.commute_longest fun p hp hp' => by
      simpa using ((h.right 0 (d + 1) (by omega)).dot_far p 0 (by omega) (by omega) (by omega)
        (by omega)).symm
    have hA : h.longest 0 0 (d + 1) =
        h.longest 0 (0 + 1) d * h.ascending 0 0 d := by
      rw [longest_right_shift]
      exact (h.right 0 (d + 1) (by omega)).longestWord_eq_ascending d.lt_succ_self
    rw [rightIdempotent_eq, ← mul_assoc _ (h.coeff 0 l), ← hc.eq]
    simp only [mul_assoc]
    congr 1
    conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [hA]
    simp only [← mul_assoc]
    rw [mul_assoc _ (h.dot 0 0 ^ l), (hx.pow_left l).eq, ← mul_assoc,
      h.right_LSL_shift (by omega), mul_assoc (h.longest 0 0 (d + 1)),
      h.right_pow_ascending (a := 0) (by omega) hl]
    split_ifs <;> simp
  rw [mul_sum, sum_mul, sum_congr rfl fun l hl => hterm l (by rw [mem_range] at hl; omega)]
  simp [sum_ite_eq', h.coeff_top 0 (Nat.zero_le _), sideIdempotent, leftIdempotent_eq, h0, hs]

/-- The last end of the split complex. -/
theorem splitDown_comp_splitUp_last :
    ((-1 : ℤ) ^ d) • (h.splitDown d 0 ≫ h.splitUp d 0) = h.sideIdempotent (d + 1) 0 := by
  have h0 : ∀ a c, h.longest a c 0 = 1 := fun a c => rfl
  have hs : ∀ a c, h.stairs a c 0 = 1 := fun a c => rfl
  have h1 : ∀ a c, h.longest a c 1 = 1 := fun a c => by
    simp [longest, longestWord, descendingWord]
  have hs1 : ∀ a c, h.stairs a c 1 = 1 := fun a c => by simp [stairs, staircase, initialProduct]
  have e : (h.longest d d (0 + 1) * h.stairs d (d + 1) 0 : End (h.obj d)) ≫
      h.rightIdempotent d (0 + 1) ≫ h.up d = h.up d := by
    rw [rightIdempotent_eq, h1, hs, hs1, one_mul, End.one_def, Category.id_comp, Category.id_comp]
  simp only [splitUp, splitDown, Category.assoc]
  rw [reassoc_of% e, reassoc_of% h.down_up (show d < d + 1 by omega)]
  show ((-1 : ℤ) ^ d) • (h.longest (d + 1) 0 (d + 1) * h.stairs (d + 1) 0 d *
    (∑ l ∈ range (d + 1), h.coeff (d + 1) l * h.dot (d + 1) d ^ l) *
      h.leftIdempotent (d + 1)) = _
  have N := h.left (d + 1) le_rfl
  have hterm : ∀ l ≤ d, h.longest (d + 1) 0 (d + 1) * h.stairs (d + 1) 0 d *
      (h.coeff (d + 1) l * h.dot (d + 1) d ^ l) * h.leftIdempotent (d + 1) =
        h.coeff (d + 1) l *
          if l = d then (-1) ^ d * h.leftIdempotent (d + 1) else 0 := by
    intro l hl
    have hc : Commute (h.coeff (d + 1) l)
        (h.longest (d + 1) 0 (d + 1) * h.stairs (d + 1) 0 d) :=
      (h.commute_longest fun p _ hp => h.coeff_cross le_rfl (by omega) (by omega)).mul_right
        (h.commute_stairs fun p _ hp => h.coeff_dot le_rfl (by omega))
    have hx : Commute (h.dot (d + 1) d) (h.longest (d + 1) 0 d) :=
      h.commute_longest fun p hp hp' =>
        (N.dot_far p d (by omega) (by omega) (by omega) (by omega)).symm
    have hA : h.longest (d + 1) 0 (d + 1) =
        h.longest (d + 1) 0 d * h.descending (d + 1) d := by
      rw [longest_left, longest_left]; rfl
    rw [leftIdempotent_eq, ← mul_assoc _ (h.coeff (d + 1) l), ← hc.eq]
    simp only [mul_assoc]
    congr 1
    conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [hA]
    simp only [← mul_assoc]
    rw [mul_assoc _ (h.dot (d + 1) d ^ l), (hx.pow_left l).eq, ← mul_assoc,
      h.left_succ_LSL le_rfl, mul_assoc (h.longest (d + 1) 0 (d + 1)),
      h.left_pow_descending le_rfl hl]
    split_ifs <;> simp
  rw [mul_sum, sum_mul, sum_congr rfl fun l hl => hterm l (by rw [mem_range] at hl; omega)]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, lt_add_one, if_true, h.coeff_top _ le_rfl,
    one_mul, sideIdempotent, rightIdempotent_eq, h0, hs, mul_one, ← Int.cast_smul_eq_zsmul
      (End (h.obj (d + 1))), smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨d, rfl⟩, one_mul]

end SerreChain

end main

end Canon
