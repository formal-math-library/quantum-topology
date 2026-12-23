import Canon.Lemmas.WFoam.SKTG.Isotopy.Transfer

/-!
# Reidemeister moves at a doubled edge

The first three Reidemeister moves take place at one, two or three pieces of edges. When an edge is
doubled, some of these pieces become two parallel pieces, and the move becomes a sequence of moves.

## Main results

* `WFoamB.SKTG.cancel_run`, `WFoamB.SKTG.triangle_run`, `WFoamB.SKTG.kink_run`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- The words in a list of marked words with the given mark. -/
def marked (i : Bool) (L : List (Bool × List Mark)) : List (List Mark) :=
  (L.filter fun p => p.1 == i).map Prod.snd

/-- The copies of some words, those marked being on the edge that is doubled. -/
def doubleMarked (s : ℕ → Bool) (t : Bool) (L : List (Bool × List Mark)) : List (List Mark) :=
  doubleAll s t (marked true L) (marked false L)

/-- The signs `x`, `y` and `z` of the crossings `0`, `1` and `2`. -/
def signs (x y z : Bool) (k : ℕ) : Bool :=
  if k = 0 then x else if k = 1 then y else z

/-- Two consecutive marks, `x` first for `t` true. -/
def duo (t : Bool) (x y : Mark) : List Mark :=
  if t then [x, y] else [y, x]

/-- The copies of a piece, that with the name `i` first, if it lies on the doubled edge. -/
def copies (e i : Bool) : List Bool :=
  if e then [i, !i] else [false]

/-- **The second move** between pieces on the doubled edge or elsewhere: the crossings disappear in
pairs, the innermost first. -/
theorem cancel_run : ∀ s t t₁ t₂ e₁ e₂ : Bool,
    run 12 (fun k => signs s (!s) s (k / 4))
      ((copies e₁ (t₂ == (s == t))).flatMap fun i => (copies e₂ (t₁ != (s == t))).map fun j =>
        .cancel (copyName 0 i j) (copyName 1 i j) t₁ t₂)
      (doubleMarked (signs s (!s) s) t [(e₁, duo t₁ (Mark.over 0) (Mark.over 1)),
        (e₂, duo t₂ (Mark.under 0) (Mark.under 1))]) =
      some (doubleMarked (signs s (!s) s) t [(e₁, []), (e₂, [])]) := by
  decide +kernel

/-- **The third move** between pieces on the doubled edge or elsewhere: the triangles are turned
over one after the other, the innermost first. -/
theorem triangle_run : ∀ s₀ s₁ s₂ t t₁ t₂ t₃ e₁ e₂ e₃ : Bool,
    (s₀ == s₁) = (t₂ == t₃) → (s₁ == s₂) = (t₁ == t₂) →
    run 12 (fun k => signs s₀ s₁ s₂ (k / 4))
      ((copies e₁ (t₂ == (s₀ == t))).flatMap fun i => (copies e₂ (t₁ != (s₀ == t))).flatMap fun j =>
        (copies e₃ (t₁ == (s₁ == t))).map fun k =>
          .triangle (copyName 0 i j) (copyName 1 i k) (copyName 2 j k) t₁ t₂ t₃)
      (doubleMarked (signs s₀ s₁ s₂) t [(e₁, duo t₁ (Mark.over 0) (Mark.over 1)),
        (e₂, duo t₂ (Mark.under 0) (Mark.over 2)), (e₃, duo t₃ (Mark.under 1) (Mark.under 2))]) =
      some (doubleMarked (signs s₀ s₁ s₂) t
        [(e₁, duo t₁ (Mark.over 1) (Mark.over 0)), (e₂, duo t₂ (Mark.over 2) (Mark.under 0)),
          (e₃, duo t₃ (Mark.under 2) (Mark.under 1))]) := by
  decide +kernel

/-- The moves that turn over a doubled positive kink whose passages over come first. Three times a
kink of one strand is moved across the other strand: two crossings appear, the kink is moved across
one of them, and two crossings disappear. -/
def kinkMoves : List LocalMove :=
  [.kink 0 true, .create 1 0 4 8 true false true false, .triangle 0 4 1 false false false,
    .cancel 1 8 true true, .create 0 4 8 1 true true true false, .triangle 4 0 8 false true true,
    .triangle 2 8 0 true false true, .triangle 3 8 1 true false true,
    .triangle 8 3 4 true true false, .cancel 2 8 false false, .kink 3 true,
    .create 4 3 8 2 false true false true, .triangle 4 8 3 true false true,
    .cancel 4 8 false false, .rename 1 2]

/-- A move seen with the direction of all strands reversed, for `r` true, and in a mirror, for `m`
true. -/
def LocalMove.turn (r m : Bool) : LocalMove → LocalMove
  | kink c t => kink c (t != r)
  | cancel a b t₁ t₂ => cancel a b (t₁ != r) (t₂ != r)
  | create q z a b o o' i up =>
    if m then create z q a b o' o (i == r) !up else create q z a b o o' (i != r) up
  | triangle a b c t₁ t₂ t₃ => triangle a b c (t₁ != r) (t₂ != r) (t₃ != r)
  | rename a b => rename a b

/-- **The spun first move** at a kink on the doubled edge. -/
theorem kink_run : ∀ s t : Bool,
    run 12 (fun k => signs s s (!s) (k / 4)) (kinkMoves.map (.turn (s != t) !s))
      (doubleMarked (signs s s !s) t [(true, duo (s == t) (Mark.over 0) (Mark.under 0))]) =
      some (doubleMarked (signs s s !s) t
        [(true, duo (s == t) (Mark.under 0) (Mark.over 0))]) := by
  decide +kernel

/-- The spun first move at a kink elsewhere. -/
theorem kink_away_run : ∀ s t t₁ : Bool,
    run 12 (fun k => signs s s (!s) (k / 4)) [.kink 0 t₁]
      (doubleMarked (signs s s !s) t [(false, duo t₁ (Mark.over 0) (Mark.under 0))]) =
      some (doubleMarked (signs s s !s) t [(false, duo t₁ (Mark.under 0) (Mark.over 0))]) := by
  decide +kernel

end WFoamB.SKTG
