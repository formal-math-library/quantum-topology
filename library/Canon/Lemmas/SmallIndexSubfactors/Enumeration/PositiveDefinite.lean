/-
An exact test for the norm of a piece of a graph, by elimination without fractions.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Piece
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The norm of a piece by elimination

A piece of a weighted graded graph with eigenvalue `d` and adjacency `B` between two classes of
its vertices has `‖B z‖² ≤ d² ‖z‖²`, so for `d ^ 2 * q < p` the form `p ‖z‖² - q ‖B z‖²` is
positive definite. The test decides this by eliminating one variable after the other without
fractions. Off the diagonal such a form has no positive entry, and elimination keeps it so; a
form is stored by natural numbers, the negatives of those entries. Variables that no further
vertex touches are eliminated once; a further vertex is then a rank-one change of what is left.

The programs are defined by recursors on the operations of `Nat`, which the kernel evaluates
several times faster than structural recursions on the notations.

## Main results

* `SmallIndexSubfactors.Enumeration.isPosDef_withRows_reduce`: the test passes on a positive
  definite form.
-/

namespace SmallIndexSubfactors.Enumeration

/-! ### The programs -/

/-- The entries of a list times `a`. -/
noncomputable def scaleRow (a : ℕ) (s : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ t => Nat.mul a x :: t) s

/-- The combination `a * s + c * r` of two lists, the shorter one continued by zeros. -/
noncomputable def combineRow (a c : ℕ) (s : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (scaleRow c)
    (fun x s f r => List.rec (motive := fun _ => List ℕ) (scaleRow a (x :: s))
      (fun y r _ => Nat.add (Nat.mul a x) (Nat.mul c y) :: f r) r) s

/-- For a quadratic form, given by its diagonal entries each with the negatives of the rest of
its row, and a linear form `r`: `a` times the form less `c` times the square of `r`. A diagonal
entry that would be negative becomes `0`. -/
noncomputable def combineForm (a c : ℕ) (r : List ℕ) (M : List (ℕ × List ℕ)) :
    List (ℕ × List ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (ℕ × List ℕ)) (fun _ => [])
    (fun h _ f r => List.rec (motive := fun _ => List (ℕ × List ℕ))
      ((Nat.mul a h.1, scaleRow a h.2) :: f [])
      (fun x r _ => (Nat.sub (Nat.mul a h.1) (Nat.mul c (Nat.mul x x)),
        combineRow a (Nat.mul c x) h.2 r) :: f r) r) M r

/-- The first `e` variables eliminated without fractions, with the product of the pivots. -/
noncomputable def reduce : ℕ → ℕ × List (ℕ × List ℕ) → ℕ × List (ℕ × List ℕ)
  | e + 1, (c, (a, r) :: M) => reduce e (c * a, combineForm a 1 r M)
  | _, x => x

/-- The first `fuel` pivots of a quadratic form are positive. -/
noncomputable def hasPositivePivots (fuel : ℕ) : List (ℕ × List ℕ) → Bool :=
  Nat.rec (motive := fun _ => List (ℕ × List ℕ) → Bool) (fun _ => true)
    (fun _ f M => List.rec (motive := fun _ => Bool) true
      (fun h t _ => Nat.ble 1 h.1 && f (combineForm h.1 1 h.2 t)) M) fuel

/-- All pivots of a quadratic form are positive. -/
noncomputable def isPosDef (M : List (ℕ × List ℕ)) : Bool :=
  hasPositivePivots M.length M

/-- The quadratic form less `c` times the squares of the linear forms `rows`. -/
noncomputable def withRows (c : ℕ) (M : List (ℕ × List ℕ)) (rows : List (List ℕ)) :
    List (ℕ × List ℕ) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ)) M (fun r _ N => combineForm 1 c r N) rows

/-! ### What they compute -/

/-- The value of a linear form on a vector. -/
def linValue : List ℕ → List ℝ → ℝ
  | x :: r, z :: zs => x * z + linValue r zs
  | _, _ => 0

/-- The value of a quadratic form on a vector. -/
def formValue : List (ℕ × List ℕ) → List ℝ → ℝ
  | (b, s) :: M, z :: zs => b * z ^ 2 - 2 * z * linValue s zs + formValue M zs
  | _, _ => 0

/-- A linear form on a scaled vector. -/
theorem linValue_map_mul (a : ℝ) : ∀ (r : List ℕ) (z : List ℝ),
    linValue r (z.map (a * ·)) = a * linValue r z
  | [], z => by cases z <;> simp [linValue]
  | x :: r, [] => by simp [linValue]
  | x :: r, y :: z => by
    rw [List.map_cons, linValue, linValue, linValue_map_mul a r z]
    ring

/-- A scaled linear form. -/
theorem linValue_scaleRow (a : ℕ) : ∀ (r : List ℕ) (z : List ℝ),
    linValue (scaleRow a r) z = a * linValue r z
  | [], z => by cases z <;> simp [scaleRow, linValue]
  | x :: r, [] => by simp [scaleRow, linValue]
  | x :: r, y :: z => by
    rw [show scaleRow a (x :: r) = a * x :: scaleRow a r from rfl, linValue, linValue,
      linValue_scaleRow a r z]
    push_cast
    ring

/-- A quadratic form on a scaled vector. -/
theorem formValue_map_mul (a : ℝ) : ∀ (M : List (ℕ × List ℕ)) (z : List ℝ),
    formValue M (z.map (a * ·)) = a ^ 2 * formValue M z
  | [], z => by cases z <;> simp [formValue]
  | x :: M, [] => by simp [formValue]
  | (b, s) :: M, y :: z => by
    rw [List.map_cons, formValue, formValue, formValue_map_mul a M z, linValue_map_mul]
    ring

/-- The value of a combination of two rows. -/
theorem linValue_combineRow (a c : ℕ) : ∀ (s r : List ℕ) (z : List ℝ),
    linValue (combineRow a c s r) z = a * linValue s z + c * linValue r z
  | [], r, z => by
    rw [show combineRow a c [] r = scaleRow c r from rfl, linValue_scaleRow]
    cases z <;> simp [linValue]
  | x :: s, [], z => by
    rw [show combineRow a c (x :: s) [] = scaleRow a (x :: s) from rfl, linValue_scaleRow]
    cases z <;> simp [linValue]
  | x :: s, y :: r, [] => by simp [combineRow, linValue]
  | x :: s, y :: r, w :: z => by
    rw [show combineRow a c (x :: s) (y :: r) = (a * x + c * y) :: combineRow a c s r from rfl,
      linValue, linValue, linValue, linValue_combineRow a c s r z]
    push_cast
    ring

/-- The value of a combined form on vectors no longer than the form, where the result is
nonnegative. -/
theorem formValue_combineForm (a c : ℕ) : ∀ (r : List ℕ) (M : List (ℕ × List ℕ)) (z : List ℝ),
    z.length ≤ M.length →
      (∀ w : List ℝ, w.length ≤ M.length → c * linValue r w ^ 2 ≤ a * formValue M w) →
        formValue (combineForm a c r M) z = a * formValue M z - c * linValue r z ^ 2
  | r, [], z, hz, _ => by
    obtain rfl : z = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hz)
    cases r <;> simp [combineForm, formValue, linValue]
  | r, (b, s) :: M, [], _, _ => by
    cases r <;> simp [combineForm, formValue, linValue]
  | [], (b, s) :: M, w :: z, hz, h => by
    rw [show combineForm a c [] ((b, s) :: M) = (a * b, scaleRow a s) :: combineForm a c [] M
        from rfl, formValue, formValue, linValue_scaleRow,
      formValue_combineForm a c [] M z (by simpa using hz) fun v hv => by
        simpa [formValue, linValue] using h (0 :: v) (by simpa using hv)]
    cases z <;> simp [linValue] <;> ring
  | x :: r, (b, s) :: M, w :: z, hz, h => by
    have hd : c * (x * x) ≤ a * b := by
      have := h [1] (by simp)
      simp only [formValue, linValue, mul_one, mul_zero, sub_zero, add_zero, sq] at this
      exact_mod_cast this
    rw [show combineForm a c (x :: r) ((b, s) :: M) =
        (a * b - c * (x * x), combineRow a (c * x) s r) :: combineForm a c r M from rfl,
      formValue, formValue, linValue, linValue_combineRow,
      formValue_combineForm a c r M z (by simpa using hz) fun v hv => by
        simpa [formValue, linValue] using h (0 :: v) (by simpa using hv),
      Nat.cast_sub hd]
    push_cast
    ring

/-- A combined form has as many variables as the form. -/
theorem length_combineForm (a c : ℕ) : ∀ (r : List ℕ) (M : List (ℕ × List ℕ)),
    (combineForm a c r M).length = M.length
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: M => congrArg (· + 1) (length_combineForm a c [] M)
  | _ :: r, _ :: M => congrArg (· + 1) (length_combineForm a c r M)

/-- A form less squares of linear forms has as many variables. -/
theorem length_withRows (c : ℕ) : ∀ (rows : List (List ℕ)) (M : List (ℕ × List ℕ)),
    (withRows c M rows).length = M.length
  | [], _ => rfl
  | _ :: rows, M => (length_combineForm _ _ _ _).trans (length_withRows c rows M)

/-- The value of a form less squares of linear forms, where it is nonnegative. -/
theorem formValue_withRows (c : ℕ) : ∀ (rows : List (List ℕ)) (M : List (ℕ × List ℕ))
    (z : List ℝ), z.length ≤ M.length →
      (∀ w : List ℝ, w.length ≤ M.length →
        c * (rows.map fun r => linValue r w ^ 2).sum ≤ formValue M w) →
      formValue (withRows c M rows) z =
        formValue M z - c * (rows.map fun r => linValue r z ^ 2).sum
  | [], M, z, _, _ => by simp [withRows]
  | r :: rows, M, z, hz, h => by
    have hrest : ∀ w : List ℝ, w.length ≤ M.length →
        c * (rows.map fun r => linValue r w ^ 2).sum ≤ formValue M w := fun w hw => by
      have := h w hw
      rw [List.map_cons, List.sum_cons, mul_add] at this
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sq_nonneg (linValue r w))]
    rw [show withRows c M (r :: rows) = combineForm 1 c r (withRows c M rows) from rfl,
      formValue_combineForm _ _ _ _ _ (by rwa [length_withRows]) fun w hw => by
        rw [length_withRows] at hw
        have := h w hw
        rw [List.map_cons, List.sum_cons, mul_add] at this
        rw [formValue_withRows c rows M w hw hrest, Nat.cast_one, one_mul]
        linarith,
      formValue_withRows c rows M z hz hrest, List.map_cons, List.sum_cons]
    push_cast
    ring

/-! ### Soundness -/

/-- A linear form vanishes on a zero vector. -/
theorem linValue_replicate_zero : ∀ (r : List ℕ) (n : ℕ), linValue r (List.replicate n 0) = 0
  | [], n => by cases n <;> simp [linValue]
  | _ :: _, 0 => rfl
  | x :: r, n + 1 => by simp [linValue, List.replicate_succ, linValue_replicate_zero r n]

/-- A linear form that begins with zeros sees only the rest of the vector. -/
theorem linValue_replicate_zero_append : ∀ (n : ℕ) (r : List ℕ) (z : List ℝ),
    linValue (List.replicate n 0 ++ r) z = linValue r (z.drop n)
  | 0, _, _ => rfl
  | n + 1, r, [] => by cases r <;> simp [linValue, List.replicate_succ]
  | n + 1, r, x :: z => by
    simp [linValue, List.replicate_succ, linValue_replicate_zero_append n r z]

/-- A quadratic form vanishes on a zero vector. -/
theorem formValue_replicate_zero : ∀ (M : List (ℕ × List ℕ)) (n : ℕ),
    formValue M (List.replicate n 0) = 0
  | [], n => by cases n <;> simp [formValue]
  | _ :: _, 0 => rfl
  | x :: M, n + 1 => by
    simp [formValue, List.replicate_succ, linValue_replicate_zero, formValue_replicate_zero M n]

/-- The form is more than `c` times the squares of `rows` on the variables after the first `e`,
at every vector that is not zero. -/
def IsAbove (rows : List (List ℕ)) (e : ℕ) (x : ℕ × List (ℕ × List ℕ)) : Prop :=
  ∀ z : List ℝ, z.length ≤ x.2.length → (∃ w ∈ z, w ≠ 0) →
    x.1 * (rows.map fun r => linValue r (z.drop e) ^ 2).sum < formValue x.2 z

/-- At every vector the form is at least those squares. -/
theorem IsAbove.le {rows : List (List ℕ)} {e : ℕ} {x : ℕ × List (ℕ × List ℕ)}
    (h : IsAbove rows e x) (z : List ℝ) (hz : z.length ≤ x.2.length) :
    x.1 * (rows.map fun r => linValue r (z.drop e) ^ 2).sum ≤ formValue x.2 z := by
  by_cases hne : ∃ w ∈ z, w ≠ 0
  · exact (h z hz hne).le
  · push Not at hne
    rw [List.eq_replicate_of_mem hne]
    simp [formValue_replicate_zero, linValue_replicate_zero, List.drop_replicate]

/-- The form restricted to the vectors that the first pivot makes stationary. -/
theorem formValue_eliminate (a : ℕ) (r : List ℕ) (M : List (ℕ × List ℕ)) (y : List ℝ) :
    formValue ((a, r) :: M) (linValue r y :: y.map ((a : ℝ) * ·)) =
      a * (a * formValue M y - linValue r y ^ 2) := by
  rw [formValue, linValue_map_mul, formValue_map_mul]
  ring

/-- The squares of linear forms on a scaled vector. -/
theorem sum_sq_linValue_map_mul (a : ℝ) (rows : List (List ℕ)) (z : List ℝ) :
    (rows.map fun r => linValue r (z.map (a * ·)) ^ 2).sum =
      a ^ 2 * (rows.map fun r => linValue r z ^ 2).sum := by
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [linValue_map_mul]
  ring

/-- One elimination keeps `IsAbove`, and its pivot is positive. -/
theorem IsAbove.eliminate {rows : List (List ℕ)} {e : ℕ} {c a : ℕ} {r : List ℕ}
    {M : List (ℕ × List ℕ)} (h : IsAbove rows (e + 1) (c, (a, r) :: M)) :
    0 < a ∧ IsAbove rows e (c * a, combineForm a 1 r M) := by
  have ha : (0 : ℝ) < a := by
    simpa [formValue, linValue] using h [1] (by simp) ⟨1, by simp, one_ne_zero⟩
  have hexact : ∀ y : List ℝ, y.length ≤ M.length →
      formValue (combineForm a 1 r M) y = a * formValue M y - linValue r y ^ 2 := fun y hy => by
    rw [formValue_combineForm a 1 r M y hy fun w hw => ?_, Nat.cast_one, one_mul]
    have := h.le (linValue r w :: w.map ((a : ℝ) * ·)) (by simp [hw])
    rw [formValue_eliminate] at this
    have h0 : 0 ≤ (c : ℝ) * (rows.map fun r' =>
        linValue r' ((linValue r w :: w.map ((a : ℝ) * ·)).drop (e + 1)) ^ 2).sum :=
      mul_nonneg (Nat.cast_nonneg c) (List.sum_nonneg fun v hv => by
        obtain ⟨r', -, rfl⟩ := List.mem_map.1 hv
        exact sq_nonneg _)
    have h1 := nonneg_of_mul_nonneg_right (h0.trans this) ha
    rw [Nat.cast_one, one_mul]
    linarith
  refine ⟨Nat.cast_pos.1 ha, fun y hy hne => ?_⟩
  rw [length_combineForm] at hy
  obtain ⟨w, hw, hw0⟩ := hne
  have := h (linValue r y :: y.map ((a : ℝ) * ·)) (by simp [hy])
    ⟨(a : ℝ) * w, List.mem_cons_of_mem _ (List.mem_map_of_mem hw), mul_ne_zero ha.ne' hw0⟩
  rw [formValue_eliminate a r M y, List.drop_succ_cons, ← List.map_drop,
    sum_sq_linValue_map_mul] at this
  rw [hexact y hy]
  refine lt_of_mul_lt_mul_left ?_ ha.le
  push_cast
  linear_combination this

/-- Eliminating all variables that the rows do not touch keeps `IsAbove`. -/
theorem IsAbove.reduce {rows : List (List ℕ)} : ∀ {e : ℕ} {x : ℕ × List (ℕ × List ℕ)},
    IsAbove rows e x → e ≤ x.2.length → IsAbove rows 0 (Enumeration.reduce e x)
  | 0, x, h, _ => h
  | e + 1, (c, []), _, hle => absurd hle (by simp)
  | e + 1, (c, (a, r) :: M), h, hle => by
    rw [Enumeration.reduce]
    exact IsAbove.reduce h.eliminate.2 (by rw [length_combineForm]; simpa using hle)

/-- A positive definite form has positive pivots. -/
theorem hasPositivePivots_of_pos : ∀ (fuel : ℕ) {M : List (ℕ × List ℕ)},
    (∀ z : List ℝ, z.length ≤ M.length → (∃ w ∈ z, w ≠ 0) → 0 < formValue M z) →
      hasPositivePivots fuel M = true
  | 0, M, _ => rfl
  | fuel + 1, [], _ => rfl
  | fuel + 1, (a, r) :: M, h => by
    have h' : IsAbove [] 1 (0, (a, r) :: M) := fun z hz hne => by simpa using h z hz hne
    obtain ⟨ha, hstep⟩ := h'.eliminate
    change (Nat.ble 1 a && hasPositivePivots fuel (combineForm a 1 r M)) = true
    rw [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨ha, hasPositivePivots_of_pos fuel fun z hz hne => by simpa using hstep z hz hne⟩

/-- **The test passes.** If a form exceeds `c` times the squares of rows on the variables after
the first `e`, the reduced form less the rows has positive pivots. -/
theorem isPosDef_withRows_reduce {rows : List (List ℕ)} {e : ℕ} {x : ℕ × List (ℕ × List ℕ)}
    (h : IsAbove rows e x) (he : e ≤ x.2.length) :
    isPosDef (withRows (reduce e x).1 (reduce e x).2 rows) = true :=
  hasPositivePivots_of_pos _ fun z hz hne => by
    rw [length_withRows] at hz
    have := h.reduce he z hz hne
    rw [formValue_withRows _ _ _ _ hz fun w hw => by simpa using (h.reduce he).le w hw, sub_pos]
    simpa using this

end SmallIndexSubfactors.Enumeration
