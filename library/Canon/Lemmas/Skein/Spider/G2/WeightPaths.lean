/-
Weight paths of U_q(g_2) in the seven-dimensional module and their leading reductions.
-/
import Canon.QuantumGroup.RankTwoFundamental
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.TakeWhile

/-!
# Weight paths of the seven-dimensional module

The labels `0, ..., 6` stand for the weight basis of the module, `0` for the highest weight. A
list of labels is a weight path when its partial weights are dominant and the label of weight zero
only follows a weight with positive short coordinate. Paths are compared by the dominance order of
their partial weights. In a path to zero the first label outside `{0, 1, 2}` and the one before it
are the larger states of a reduction.

* `Skein.G2.wt`, `Skein.G2.Fits`: weights and paths.
* `Skein.G2.InCone`, `Skein.G2.Below`, `Skein.G2.potential`: the dominance order.
* `Skein.G2.reductions`, `Skein.G2.exists_reduction`: the reductions.
* `Skein.G2.reductions_fits`, `Skein.G2.reductions_smaller`: reduced paths are smaller paths.
-/

namespace Skein.G2

open QuantumGroup

/-- A label of a strand: an index of the weight basis of the seven-dimensional module. -/
abbrev Label := Fin 7

/-- The weight of a label in fundamental weights, the short one first. -/
def wt (a : Label) : ℤ × ℤ :=
  (G2Fundamental.weight a 0, G2Fundamental.weight a 1)

/-- The total weight of a list of labels. -/
def wsum (π : List Label) : ℤ × ℤ :=
  (π.map wt).sum

/-- The total weight of no labels. -/
@[simp] theorem wsum_nil : wsum [] = 0 := rfl

/-- The total weight of a list with a first label. -/
@[simp] theorem wsum_cons (a : Label) (π : List Label) : wsum (a :: π) = wt a + wsum π := rfl

/-- The total weight of a concatenation. -/
@[simp] theorem wsum_append (a b : List Label) : wsum (a ++ b) = wsum a + wsum b := by
  simp [wsum]

/-- Different labels have different weights. -/
theorem wt_injective : Function.Injective wt := by decide

/-- The path from `w` with steps `π` stays dominant and ends at `t`; the step of weight zero needs
a positive short coordinate. -/
def Fits : ℤ × ℤ → List Label → ℤ × ℤ → Prop
  | w, [], t => w = t
  | w, e :: π, t => 0 ≤ w + wt e ∧ (e = 3 → 0 < w.1) ∧ Fits (w + wt e) π t

/-- A path is cut into two paths. -/
theorem fits_append {w t : ℤ × ℤ} {a b : List Label} :
    Fits w (a ++ b) t ↔ ∃ m, Fits w a m ∧ Fits m b t := by
  induction a generalizing w with
  | nil => simp [Fits]
  | cons e a ih => simp [Fits, ih, and_assoc]

/-- A path ends in the chamber. -/
theorem Fits.nonneg {w t : ℤ × ℤ} {a : List Label} (h : Fits w a t) (hw : 0 ≤ w) : 0 ≤ t := by
  induction a generalizing w with
  | nil => exact h ▸ hw
  | cons e a ih => exact ih h.2.2 h.1

/-- A path ends at the start plus its total weight. -/
theorem Fits.end_eq {w t : ℤ × ℤ} {a : List Label} (h : Fits w a t) : w + wsum a = t := by
  induction a generalizing w with
  | nil => simpa [Fits] using h
  | cons e a ih =>
    rw [← ih h.2.2]
    simp [add_assoc]

/-- The cone spanned by the positive roots, in fundamental weights. -/
def InCone (d : ℤ × ℤ) : Prop :=
  0 ≤ 2 * d.1 + 3 * d.2 ∧ 0 ≤ d.1 + 2 * d.2

instance : DecidablePred InCone := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A height that is positive on the cone away from the origin. -/
def height (d : ℤ × ℤ) : ℤ :=
  3 * d.1 + 5 * d.2

/-- The height is additive. -/
theorem height_add (d d' : ℤ × ℤ) : height (d + d') = height d + height d' := by
  simp only [height, Prod.fst_add, Prod.snd_add]
  ring

/-- The cone is where both simple coordinates are nonnegative, so the height vanishes on it only
at the origin. -/
theorem InCone.height_pos {d : ℤ × ℤ} (h : InCone d) :
    0 ≤ height d ∧ (height d = 0 → d = 0) := by
  obtain ⟨a, b⟩ := d
  simp only [InCone, height, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at *
  omega

/-- From the difference `d` on, the second path stays below the first. -/
def Below : ℤ × ℤ → List Label → List Label → Prop
  | d, [], [] => InCone d
  | d, e :: π, f :: τ => InCone d ∧ Below (d + wt e - wt f) π τ
  | _, _, _ => False

/-- A path below starts below. -/
theorem Below.inCone {d : ℤ × ℤ} {π τ : List Label} (h : Below d π τ) : InCone d := by
  cases π <;> cases τ <;> first | exact h | exact h.1 | exact h.elim

/-- A path below has the same length. -/
theorem Below.length_eq {d : ℤ × ℤ} {π τ : List Label} (h : Below d π τ) :
    π.length = τ.length := by
  induction π generalizing d τ with
  | nil => cases τ <;> first | rfl | exact h.elim
  | cons e π ih => cases τ <;> first | exact h.elim | exact congrArg (· + 1) (ih h.2)

/-- The order on paths is read in two stages. -/
theorem below_append {d : ℤ × ℤ} {a a' : List Label} (b b' : List Label)
    (hl : a.length = a'.length) :
    Below d (a ++ b) (a' ++ b') ↔ Below d a a' ∧ Below (d + wsum a - wsum a') b b' := by
  induction a generalizing d a' with
  | nil =>
    obtain rfl : a' = [] := List.eq_nil_of_length_eq_zero hl.symm
    simpa [Below] using fun h : Below d b b' => h.inCone
  | cons e a ih =>
    obtain _ | ⟨f, a'⟩ := a'
    · simp at hl
    · have hl' : a.length = a'.length := by simpa using hl
      have hd : d + wt e - wt f + wsum a - wsum a' = d + wsum (e :: a) - wsum (f :: a') := by
        simp only [wsum_cons]
        abel
      simp [Below, ih hl', and_assoc, hd]

/-- The sum of the heights along a path. -/
def potential : ℤ × ℤ → List Label → ℤ
  | _, [] => 0
  | w, e :: π => height (w + wt e) + potential (w + wt e) π

/-- The potential of a composite path. -/
theorem potential_append (w : ℤ × ℤ) (a b : List Label) :
    potential w (a ++ b) = potential w a + potential (w + wsum a) b := by
  induction a generalizing w with
  | nil => simp [potential]
  | cons e a ih => simp only [List.cons_append, potential, ih, wsum_cons, add_assoc]

/-- The potential of a path in the chamber is not negative. -/
theorem Fits.potential_nonneg {w t : ℤ × ℤ} {a : List Label} (h : Fits w a t) :
    0 ≤ potential w a := by
  induction a generalizing w with
  | nil => exact le_rfl
  | cons e a ih =>
    have h₁ := Prod.le_def.1 h.1
    have h₂ := ih h.2.2
    simp only [potential, height, Prod.fst_zero, Prod.snd_zero] at *
    omega

/-- A path strictly below has smaller potential. -/
theorem Below.potential_lt {π τ : List Label} {d w : ℤ × ℤ} (h : Below d π τ) :
    potential w τ ≤ potential (w + d) π ∧
      (potential w τ = potential (w + d) π → d = 0 → π = τ) := by
  induction π generalizing d w τ with
  | nil => cases τ <;> first | exact h.elim | simp [potential]
  | cons e π ih =>
    obtain _ | ⟨f, τ⟩ := τ
    · exact h.elim
    obtain ⟨-, hb⟩ := h
    have h₁ := hb.inCone.height_pos
    have h₂ := ih (w := w + wt f) hb
    have he : w + wt f + (d + wt e - wt f) = w + d + wt e := by abel
    rw [he] at h₂
    have hh : height (w + d + wt e) = height (w + wt f) + height (d + wt e - wt f) := by
      rw [← height_add, he]
    simp only [potential]
    refine ⟨by omega, fun hp hd0 => ?_⟩
    have hef : d + wt e - wt f = 0 := h₁.2 (by omega)
    obtain rfl : e = f := wt_injective (by simpa [hd0, sub_eq_zero] using hef)
    exact congrArg (e :: ·) (h₂.2 (by omega) hef)

/-- The pictures of the reductions: an arc, a fork, an H-web, and the combination of the web that
joins two ends and forks again with the arc above an arc. -/
inductive Picture where
  | arc
  | fork
  | hWeb
  | mixed
deriving DecidableEq

/-- A reduction: the smaller states, the larger states and the picture between them. -/
abbrev Reduction := List Label × List Label × Picture

/-- The reductions. -/
def reductions : List Reduction :=
  [([], [0, 6], .arc), ([0], [0, 3], .fork), ([1], [0, 4], .fork), ([2], [0, 5], .fork),
    ([4], [1, 6], .fork), ([5], [2, 6], .fork), ([4, 0], [1, 3], .hWeb),
    ([4, 1], [1, 4], .hWeb), ([5, 0], [2, 3], .hWeb), ([5, 1], [2, 4], .hWeb),
    ([5, 2], [2, 5], .hWeb), ([6, 0], [1, 5], .mixed)]

/-- One of the labels `0`, `1`, `2` followed by one of the other four are the larger states of a
reduction. -/
theorem exists_reduction_pair : ∀ e f : Label, e.val < 3 → 3 ≤ f.val →
    ∃ r ∈ reductions, r.2.1 = [e, f] := by
  decide +kernel

/-- The labels `0`, `1`, `2` have positive height. -/
theorem height_wt_pos : ∀ e : Label, e.val < 3 → 0 < height (wt e) := by
  decide

/-- The other four labels cannot start a path. -/
theorem not_first_step : ∀ f : Label, 3 ≤ f.val →
    ¬((0 : ℤ × ℤ) ≤ 0 + wt f ∧ (f = 3 → 0 < (0 : ℤ × ℤ).1)) := by
  simp only [Prod.le_def]
  decide

/-- A path to zero with steps has a reduction. -/
theorem exists_reduction {π : List Label} (hπ : π ≠ []) (hf : Fits 0 π 0) :
    ∃ u v, ∃ r ∈ reductions, π = u ++ r.2.1 ++ v := by
  set P : Label → Bool := fun e => decide (e.val < 3) with hP
  have he : π.takeWhile P ++ π.dropWhile P = π := List.takeWhile_append_dropWhile
  have hall : ∀ e ∈ π.takeWhile P, e.val < 3 := fun e h => by
    simpa [hP] using List.mem_takeWhile_imp h
  rcases hd : π.dropWhile P with _ | ⟨f, v⟩
  · exfalso
    rw [hd, List.append_nil] at he
    have hw : wsum π = 0 := by simpa using hf.end_eq
    have key : ∀ l : List Label, (∀ e ∈ l, e.val < 3) → l ≠ [] → 0 < height (wsum l) := by
      intro l hl hne
      induction l with
      | nil => exact absurd rfl hne
      | cons e l ih =>
        have h₁ := height_wt_pos e (hl e List.mem_cons_self)
        rw [wsum_cons, height_add]
        rcases eq_or_ne l [] with rfl | hl'
        · simpa [height] using h₁
        · have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hl'
          omega
    have := key π (fun e h => hall e (by rw [he]; exact h)) hπ
    simp [hw, height] at this
  · have hf3 : 3 ≤ f.val := by
      have hne : π.dropWhile P ≠ [] := by simp [hd]
      have hnot := List.head_dropWhile_not P hne
      have hhead : (π.dropWhile P).head hne = f := by simp [hd]
      rw [hhead] at hnot
      simpa [hP] using hnot
    rcases List.eq_nil_or_concat (π.takeWhile P) with hu | ⟨u, e, hu⟩
    · exfalso
      rw [hd, hu, List.nil_append] at he
      subst he
      exact not_first_step f hf3 ⟨hf.1, hf.2.1⟩
    · rw [List.concat_eq_append] at hu
      obtain ⟨r, hr, hre⟩ := exists_reduction_pair e f
        (hall e (by simp [hu])) hf3
      refine ⟨u, v, r, hr, ?_⟩
      rw [← he, hu, hd, hre]
      simp

/-- The larger states of a reduction are two and keep the weight. -/
theorem reductions_out : ∀ r ∈ reductions,
    r.2.1.length = 2 ∧ wsum r.1 = wsum r.2.1 ∧ r.1.length ≤ 2 := by
  decide +kernel

/-- The smaller path of a reduction is a path. -/
theorem reductions_fits {r : Reduction} (hr : r ∈ reductions) {w t : ℤ × ℤ} (hw : 0 ≤ w)
    (hf : Fits w r.2.1 t) : Fits w r.1 t := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨t₁, t₂⟩ := t
  fin_cases hr <;>
    simp [Fits, wt, G2Fundamental.weight, Prod.le_def, Prod.ext_iff] at hw hf ⊢ <;> omega

/-- The smaller path of a reduction is shorter or has a smaller potential. -/
theorem reductions_smaller {r : Reduction} (hr : r ∈ reductions) (w : ℤ × ℤ) :
    r.1.length < r.2.1.length ∨
      (r.1.length = r.2.1.length ∧ potential w r.1 < potential w r.2.1) := by
  obtain ⟨w₁, w₂⟩ := w
  fin_cases hr <;>
    (simp [potential, height, wt, G2Fundamental.weight]; try omega)

end Skein.G2
