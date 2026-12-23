/-
Perfect matchings of points on a line and their crossings.
-/
import Canon.Lemmas.Skein.Spider.B2.Paths
import Mathlib.Data.List.Count

/-!
# Matchings and crossings

A matching of `n` points on a line is its involution, the identity beyond the points.  Webs of
single strands with tetravalent vertices are recorded by matchings without three chords that
cross pairwise; a double strand of a word stands for two neighbouring points.

* `Skein.B2.IsMatching`, `Skein.B2.Inside`, `Skein.B2.Crosses`, `Skein.B2.ThreeFree`.
* `Skein.B2.width`, `Skein.B2.offset`, `Skein.B2.PairsCross`: the points of a word.
-/

namespace Skein.B2

/-- A perfect matching of the points below `n`. -/
structure IsMatching (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i, i < n → f i < n
  ne : ∀ i, i < n → f i ≠ i
  invol : ∀ i, f (f i) = i
  outside : ∀ i, n ≤ i → f i = i

/-- The point `x` lies strictly between the ends of the chord at `i`. -/
def Inside (f : ℕ → ℕ) (i x : ℕ) : Prop :=
  (i < x ∧ x < f i) ∨ (f i < x ∧ x < i)

/-- The chords at `i` and `j` cross. -/
def Crosses (f : ℕ → ℕ) (i j : ℕ) : Prop :=
  (Inside f i j ↔ ¬ Inside f i (f j)) ∧ j ≠ i ∧ j ≠ f i

/-- No three chords cross pairwise. -/
def ThreeFree (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j k, i < n → j < n → k < n → Crosses f i j → Crosses f j k → ¬ Crosses f i k

namespace IsMatching

variable {n : ℕ} {f : ℕ → ℕ}

/-- A matching is injective. -/
theorem injective (h : IsMatching n f) : Function.Injective f := fun a b e => by
  rw [← h.invol a, e, h.invol]

/-- The other end is outside exactly when the point is. -/
theorem lt_iff (h : IsMatching n f) {i : ℕ} : f i < n ↔ i < n := by
  refine ⟨fun hi => ?_, h.lt i⟩
  simpa [h.invol] using h.lt _ hi

/-- Crossing depends only on the chord of the second point. -/
theorem crosses_apply_right (h : IsMatching n f) {i j : ℕ} :
    Crosses f i (f j) ↔ Crosses f i j := by
  have h₁ : f j = i ↔ j = f i := ⟨fun e => by rw [← e, h.invol], fun e => by rw [e, h.invol]⟩
  have h₂ : f j = f i ↔ j = i := h.injective.eq_iff
  simp only [Crosses, h.invol, ne_eq, h₁, h₂, iff_not_comm (a := Inside f i (f j))]
  exact and_congr_right' and_comm

/-- Crossing depends only on the chord of the first point. -/
theorem crosses_apply_left (h : IsMatching n f) {i j : ℕ} :
    Crosses f (f i) j ↔ Crosses f i j := by
  simp only [Crosses, Inside, h.invol, or_comm (a := f i < j ∧ j < i),
    or_comm (a := f i < f j ∧ f j < i)]
  tauto

/-- Crossing is symmetric. -/
theorem crosses_comm (h : IsMatching n f) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Crosses f i j ↔ Crosses f j i := by
  have := h.ne i hi
  have := h.ne j hj
  have h₁ : f i = j ↔ i = f j := ⟨fun e => by rw [← e, h.invol], fun e => by rw [e, h.invol]⟩
  have h₂ : f i = f j ↔ i = j := h.injective.eq_iff
  simp only [Crosses, Inside]
  omega

end IsMatching

/-- A point lies beside the chord at `i` and not on it. -/
theorem Crosses.ne {f : ℕ → ℕ} {i j : ℕ} (h : Crosses f i j) : j ≠ i ∧ j ≠ f i :=
  h.2

/-- The number of points of a strand. -/
def width : Strand → ℕ
  | .single => 1
  | .double => 2

/-- The number of points of a word. -/
def points (x : List Strand) : ℕ :=
  (x.map width).sum

/-- The first point of the letter at the index `k`. -/
def offset (x : List Strand) (k : ℕ) : ℕ :=
  points (x.take k)

/-- The two points of every double strand lie on crossing chords. -/
def PairsCross (x : List Strand) (f : ℕ → ℕ) : Prop :=
  ∀ k, x[k]? = some Strand.double → Crosses f (offset x k) (offset x k + 1)

end Skein.B2
