/-
Weight paths of sl3 and their local reductions.
-/
import Canon.Lemmas.Skein.Spider.A2.Pieces
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Weight paths and their local reductions

An end with a state is a letter with a number in `Fin 3`: `0` stands for the highest weight of
the module of the letter, `2` for the lowest. A list of such ends is a weight path if no partial
sum of the weights leaves the dominant chamber. A path that returns to zero has two neighbours
that shrink by a fork, an arc or an H-shaped piece to a shorter or lower path.

## Main definitions

* `Skein.A2Layers.weight`, `Skein.A2Layers.Fits`: weights and paths in the dominant chamber.
* `Skein.A2Layers.area`: the sum of the heights along a path.
* `Skein.A2Layers.Rule`: the three local reductions, with the layers that undo them.

## Main results

* `Skein.A2Layers.exists_rule`: a returning path has a reduction.
* `Skein.A2Layers.Rule.fits`, `Skein.A2Layers.Rule.smaller`: reduced paths are smaller paths.
-/

namespace Skein.A2Layers

/-- An end of a web with its state. -/
abbrev End := Bool × Fin 3

/-- The letters of a list of ends. -/
abbrev letters (π : List End) : List Bool := π.map Prod.fst

/-- The weight of an end in fundamental weights. -/
def weight : End → ℤ × ℤ
  | (true, 0) => (1, 0)
  | (true, 1) => (-1, 1)
  | (true, 2) => (0, -1)
  | (false, 0) => (0, 1)
  | (false, 1) => (1, -1)
  | (false, 2) => (-1, 0)

/-- The path from `w` with steps `π` stays dominant and ends at `t`. -/
def Fits : ℤ × ℤ → List End → ℤ × ℤ → Prop
  | w, [], t => w = t
  | w, e :: π, t => 0 ≤ w + weight e ∧ Fits (w + weight e) π t

/-- A path is cut into two paths. -/
theorem fits_append {w t : ℤ × ℤ} {a b : List End} :
    Fits w (a ++ b) t ↔ ∃ m, Fits w a m ∧ Fits m b t := by
  induction a generalizing w with
  | nil => simp [Fits]
  | cons e a ih => simp [Fits, ih, and_assoc]

/-- A path ends in the chamber. -/
theorem Fits.nonneg {w t : ℤ × ℤ} {a : List End} (h : Fits w a t) (hw : 0 ≤ w) : 0 ≤ t := by
  induction a generalizing w with
  | nil => exact h ▸ hw
  | cons e a ih => exact ih h.2 h.1

/-- The sum of the heights of the points of a path after its start. -/
def area : ℤ × ℤ → List End → ℕ
  | _, [] => 0
  | w, e :: π => ((w + weight e).1 + (w + weight e).2).toNat + area (w + weight e) π

/-- The area of a composite path. -/
theorem area_append {w m : ℤ × ℤ} {a : List End} (h : Fits w a m) (b : List End) :
    area w (a ++ b) = area w a + area m b := by
  induction a generalizing w with
  | nil => obtain rfl : w = m := h; simp [area]
  | cons e a ih => simp [area, ih h.2, Nat.add_assoc]

/-- The local reductions: the first path is obtained from the second, and the layers lead from
the word of the first to the word of the second. -/
inductive Rule : List End → List End → List Layer → Prop
  | fork (x : Bool) (a b c : Fin 3) (hab : a < b) (hc : (c : ℕ) + 1 = a + b) :
      Rule [(!x, c)] [(x, a), (x, b)] (fork 0 x)
  | cup (x : Bool) : Rule [] [(x, 0), (!x, 2)] [(0, .cup x)]
  | hPiece (x : Bool) (a b a' b' : Fin 3) (hab : (a, b) ∈ [(0, 1), (1, 1), (1, 2)])
      (ha : (a' : ℕ) = a + 1) (hb : (b : ℕ) = b' + 1) :
      Rule [(!x, a'), (x, b')] [(x, a), (!x, b)] (hPiece 0 x)

/-- The reduced end pairs have two ends. -/
theorem Rule.out_eq {pre out : List End} {p : List Layer} (h : Rule pre out p) :
    ∃ e f, out = [e, f] := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- The layers of a reduction fit. -/
theorem Rule.exec_eq {pre out : List End} {p : List Layer} (h : Rule pre out p) :
    exec (letters pre) p = some (letters out) := by
  cases h with
  | fork x => cases x <;> rfl
  | cup x => cases x <;> rfl
  | hPiece x => cases x <;> rfl

/-- A pair of ends has at most one reduction. -/
theorem Rule.unique {pre pre' out : List End} {p p' : List Layer} (h : Rule pre out p)
    (h' : Rule pre' out p') : pre = pre' ∧ p = p' := by
  generalize ho : out = o at h'
  cases h with
  | fork x a b c hab hc =>
    cases h' with
    | fork y a' b' c' hab' hc' =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ a = a') ∧ b = b' := by simp_all
      obtain rfl : c = c' := Fin.ext (by omega)
      exact ⟨rfl, rfl⟩
    | cup y => cases x <;> cases y <;> simp at ho
    | hPiece y => cases x <;> cases y <;> simp at ho
  | cup x =>
    cases h' with
    | fork y => cases x <;> cases y <;> simp at ho
    | cup y => obtain rfl : x = y := (by simpa using ho); exact ⟨rfl, rfl⟩
    | hPiece y a b a' b' hab =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ 0 = a) ∧ 2 = b := by simp_all
      simp at hab
  | hPiece x a b a' b' hab ha hb =>
    cases h' with
    | fork y => cases x <;> cases y <;> simp at ho
    | cup y =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ a = 0) ∧ b = 2 := by simp_all
      simp at hab
    | hPiece y c d c' d' _ hc hd =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = y ∧ a = c) ∧ b = d := by simp_all
      obtain rfl : a' = c' := Fin.ext (by omega)
      obtain rfl : b' = d' := Fin.ext (by omega)
      exact ⟨rfl, rfl⟩

/-- The reduced path is a path with the same ends. -/
theorem Rule.fits {pre out : List End} {p : List Layer} (h : Rule pre out p) {w t : ℤ × ℤ}
    (hw : 0 ≤ w) (hf : Fits w out t) : Fits w pre t := by
  obtain ⟨w₁, w₂⟩ := w
  cases h with
  | fork x a b c hab hc =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [Fits, weight, Prod.le_def, Prod.ext_iff] <;> omega
  | cup x =>
    cases x <;> simp_all [Fits, weight, Prod.ext_iff]
  | hPiece x a b a' b' hab ha hb =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp_all [Fits, weight, Prod.le_def, Prod.ext_iff] <;> omega

/-- A reduction makes the path shorter, or keeps its length and lowers it. -/
theorem Rule.smaller {pre out : List End} {p : List Layer} (h : Rule pre out p) {w t : ℤ × ℤ}
    (hw : 0 ≤ w) (hf : Fits w out t) :
    pre.length < out.length ∨ (pre.length = out.length ∧ area w pre < area w out) := by
  obtain ⟨w₁, w₂⟩ := w
  cases h with
  | fork => simp
  | cup => simp
  | hPiece x a b a' b' hab ha hb =>
    cases x <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp_all [Fits, area, weight, Prod.le_def, Prod.ext_iff] <;> omega

/-- A highest end followed by a path to zero has a reduction after it. -/
theorem exists_rule_cons {π : List End} {w : ℤ × ℤ} {x : Bool} (hw : 0 ≤ w)
    (hf : Fits w ((x, 0) :: π) 0) :
    ∃ u v pre out p, (x, 0) :: π = u ++ out ++ v ∧ Rule pre out p := by
  induction π generalizing w x with
  | nil =>
    obtain ⟨w₁, w₂⟩ := w
    cases x <;> simp [Fits, weight, Prod.le_def, Prod.ext_iff] at hf hw <;> omega
  | cons e π ih =>
    obtain ⟨y, b⟩ := e
    by_cases hb : b = 0
    · subst hb
      obtain ⟨u, v, pre, out, p, h, hr⟩ := ih hf.1 hf.2
      exact ⟨(x, 0) :: u, v, pre, out, p, by simp [h], hr⟩
    · by_cases hy : y = x
      · subst hy
        refine ⟨[], π, _, [(y, 0), (y, b)], _, rfl,
          Rule.fork y 0 b ⟨b - 1, by omega⟩ (Fin.pos_iff_ne_zero.2 hb) ?_⟩
        have := Fin.pos_iff_ne_zero.2 hb
        simp only [Fin.lt_def, Fin.val_zero] at this ⊢
        omega
      · obtain rfl : y = !x := by cases x <;> cases y <;> simp_all
        refine ⟨[], π, ?_⟩
        fin_cases b
        · exact absurd rfl hb
        · exact ⟨_, [(x, 0), (!x, 1)], _, rfl, Rule.hPiece x 0 1 1 0 (by simp) rfl rfl⟩
        · exact ⟨_, [(x, 0), (!x, 2)], _, rfl, Rule.cup x⟩

/-- A returning path with steps has a reduction. -/
theorem exists_rule {π : List End} (hπ : π ≠ []) (hf : Fits 0 π 0) :
    ∃ u v pre out p, π = u ++ out ++ v ∧ Rule pre out p := by
  obtain _ | ⟨⟨x, a⟩, π⟩ := π
  · exact absurd rfl hπ
  · obtain rfl : a = 0 := by
      have h := hf.1
      cases x <;> fin_cases a <;> simp_all [weight, Prod.le_def]
    exact exists_rule_cons le_rfl hf

end Skein.A2Layers
