import Canon.Lemmas.BMWPlanar.Programs
import Canon.Lemmas.Subfactor.TowerShiftBy
import Canon.PlanarAlgebra.Star

/-!
# Lists of slices evaluated in a Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be the levels of a Jones tower inside a star-algebra `B`, with Jones
projections `e 1, e 2, …` and `tr (e 1) = δ⁻²`. A planar tangle whose boxes are labelled by
elements of the relative commutants `(T 0)' ∩ T k`, cut into slices, is evaluated inside `B`: a
row of `c` strings is completed to `N` strings by the idempotent `padTo e c N`, a cup or a cap
becomes a word in the Jones projections, and a box labelled `x` with `i` strings on its left
becomes the shift by `i` of `x`. The element of a list of slices with `a` end points at the top
and `b` at the bottom lies in the corner `p_a * ((T 0)' ∩ T N) * p_b`.

## Main definitions

* `Subfactor.Tower.Label T k`: the labels of the boxes, the relative commutant `(T 0)' ∩ T k`.
* `Subfactor.Tower.sliceEl`: the element of a slice on a row of `c` strings completed to `N`.
* `Subfactor.Tower.eval`: the element of a list of slices.

## Main results

* `Subfactor.Tower.eval_append`: the element of a concatenation is the product.
* `Subfactor.Tower.eval_add_two`: stabilisation in `N`.
* `Subfactor.Tower.eval_congr_context`: a local equality of elements extends to lists.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (δ : ℝ)

/-- The labels of the boxes with `k` strings: the relative commutant `(T 0)' ∩ T k`. -/
abbrev Label (k : ℕ) : Type u :=
  relativeCommutant (T 0) (T k)

/-- The element of a slice on a row of `c` strings, completed to `N` strings: with `E j = δ • e j`,
a cup with `i` strings on its left gives `δ⁻¹ • E (i + 1) * ⋯ * E (c - 1)` and a cap gives
`E (c + 1) * ⋯ * E (i + 1)`, each followed by the idempotent of the longer of the two rows; a box
gives the shift by `i` of its label, followed by the idempotent of the row. -/
noncomputable def sliceEl (N c : ℕ) :
    Slice (Label T) → B
  | (i, Sum.inl false) => (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N)
  | (i, Sum.inl true) => (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N)
  | (i, Sum.inr x) => shiftBy T e tr i (x.2 : B) * padTo e c N

/-- The element of a list of slices, read from the top, on a row of `c` strings completed to `N`
strings: the product of the elements of its slices, followed by the idempotent of the last
row. -/
noncomputable def eval (N : ℕ) :
    ℕ → List (Slice (Label T)) → B
  | c, [] => padTo e c N
  | c, g :: w => sliceEl T e tr δ N c g * eval N (c - g.top + g.bot) w

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-! ### Relative commutants and rows -/

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- A factor that commutes with an idempotent `p` is absorbed: `(a * p) * (b * p) = (a * b) * p`. -/
theorem mul_mul_mul_of_comm {p a b : B} (hp : p * p = p) (hb : p * b = b * p) :
    a * p * (b * p) = a * b * p := by
  rw [mul_assoc, ← mul_assoc p b p, hb, mul_assoc b p p, hp, ← mul_assoc]

/-- A slice that fits below a row of `c` strings leaves a row of at most `c + 2` strings, of the
same parity. -/
private theorem fits_bound {L : ℕ → Type u} {s : Bool} {c : ℕ} {g : Slice L} (hg : g.Fits s c) :
    c - g.top + g.bot ≤ c + 2 ∧ Even (c + (c - g.top + g.bot)) := by
  rcases g with ⟨i, (_ | _) | x⟩
  · change i + 2 ≤ c at hg
    change c - 2 + 0 ≤ c + 2 ∧ Even (c + (c - 2 + 0))
    refine ⟨by omega, ?_⟩
    rw [Nat.even_iff]
    omega
  · change c - 0 + 2 ≤ c + 2 ∧ Even (c + (c - 0 + 2))
    refine ⟨by omega, ?_⟩
    rw [Nat.even_iff]
    omega
  · obtain ⟨hg, -⟩ : i + x.1 ≤ c ∧ shade s i = false := hg
    change c - x.1 + x.1 ≤ c + 2 ∧ Even (c + (c - x.1 + x.1))
    refine ⟨by omega, ?_⟩
    rw [Nat.even_iff]
    omega

/-! ### Rows of a valid list -/

/-- When the far-left region is unshaded, the region with `i` strings on its left is unshaded
if and only if `i` is even. -/
theorem shade_false_eq_false_iff (i : ℕ) : shade false i = false ↔ Even i := by
  induction i with
  | zero => simp [shade]
  | succ i ih =>
    rw [Nat.even_add_one, ← ih]
    simp [shade]

/-- A valid list of slices ends with at most two more end points per slice than it starts
with. -/
theorem valid_le_add_length {L : ℕ → Type u} {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w b) : b ≤ a + 2 * w.length := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := hw
    rw [hab]
    exact Nat.le_add_right _ _
  | cons g w ih =>
    obtain ⟨hg, hw⟩ : g.Fits s a ∧ Valid s (a - g.top + g.bot) w b := hw
    have h1 := ih hw
    have h2 := (fits_bound hg).1
    rw [List.length_cons]
    omega

/-- The numbers of end points at the top and at the bottom of a valid list of slices have the
same parity. -/
theorem valid_even_add {L : ℕ → Type u} {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w b) : Even (a + b) := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := hw
    rw [hab]
    exact Even.add_self b
  | cons g w ih =>
    obtain ⟨hg, hw⟩ : g.Fits s a ∧ Valid s (a - g.top + g.bot) w b := hw
    have h1 := ih hw
    have h2 := (fits_bound hg).2
    rw [Nat.even_iff] at h1 h2 ⊢
    omega

/-! ### Slices -/

/-- The shift by an even number `i` of strings of a `k`-box lies in `(T 0)' ∩ T N` for
`i + k ≤ N`. -/
private theorem shiftBy_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i k N : ℕ}
    (hi : Even i) (hN : i + k ≤ N) (x : Label T k) :
    shiftBy T e tr i (x : B) ∈ relativeCommutant (T 0) (T N) :=
  mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le _)) (h.mono_le (by omega))
    (shiftBy_mem h hi (Nat.zero_le k) x.2)

/-- The element of a slice that fits below a row of `c` strings, completed to `N` strings, lies
in `(T 0)' ∩ T N`. -/
theorem sliceEl_mem (h : IsAlgebraicJonesTower T e tr) {N c : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false c)
    (hN : Even (N + c)) (hc : c ≤ N) (hc' : c - g.top + g.bot ≤ N) :
    sliceEl T e tr δ N c g ∈ relativeCommutant (T 0) (T N) := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · change i + 2 ≤ c at hg
    exact SMulMemClass.smul_mem _ (mul_mem
      (up_mem_relativeCommutant h (Nat.le_add_left 1 i) (c - 1 - i) (by omega))
      (padTo_mem_relativeCommutant h hN hc))
  · change i ≤ c at hg
    change c - 0 + 2 ≤ N at hc'
    have hN2 : Even (N + (c + 2)) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    exact SMulMemClass.smul_mem _ (mul_mem
      (down_mem_relativeCommutant h (Nat.le_add_left 1 i) (c + 1 - i) (by omega))
      (padTo_mem_relativeCommutant h hN2 (by omega)))
  · obtain ⟨hik, hs⟩ : i + k ≤ c ∧ shade false i = false := hg
    have hi : Even i := (shade_false_eq_false_iff i).1 hs
    exact mul_mem (shiftBy_mem_relativeCommutant h hi (by omega) x)
      (padTo_mem_relativeCommutant h hN hc)

/-- The element of a slice absorbs the completion of its upper row on the left. -/
theorem padTo_mul_sliceEl (h : IsAlgebraicJonesTower T e tr) {N c : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false c) (hc' : c - g.top + g.bot ≤ N) :
    padTo e c N * sliceEl T e tr δ N c g = sliceEl T e tr δ N c g := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · change i + 2 ≤ c at hg
    change padTo e c N * ((δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N)) =
      (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N)
    have hu : up e (i + 1) (c - 1 - i) ∈ T c :=
      h.mono_le (by omega) (up_mem h (Nat.le_add_left 1 i) (c - 1 - i))
    rw [mul_smul_comm, ← mul_assoc, padTo_mul_comm_of_mem h c N hu, mul_assoc, padTo_mul_self h]
  · change i ≤ c at hg
    change c - 0 + 2 ≤ N at hc'
    change padTo e c N *
        ((δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N)) =
      (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N)
    have hd : down e (i + 1) (c + 1 - i) ∈ T (c + 2) :=
      h.mono_le (by omega) (down_mem h (Nat.le_add_left 1 i) (c + 1 - i))
    have hed : e (c + 1) * down e (i + 1) (c + 1 - i) = down e (i + 1) (c + 1 - i) := by
      have h1 : c + 1 - i = (c - i) + 1 := by omega
      have h2 : i + 1 + (c - i) = c + 1 := by omega
      rw [h1, down_succ_right, h2, ← mul_assoc, h.e_mul_self c]
    rw [mul_smul_comm, padTo_eq_e_mul e (show c + 2 ≤ N by omega), mul_assoc (e (c + 1)),
      ← mul_assoc (padTo e (c + 2) N), padTo_mul_comm_of_mem h (c + 2) N hd,
      mul_assoc (down e (i + 1) (c + 1 - i)), padTo_mul_self h, ← mul_assoc, hed]
  · obtain ⟨hik, hs⟩ : i + k ≤ c ∧ shade false i = false := hg
    have hi : Even i := (shade_false_eq_false_iff i).1 hs
    change padTo e c N * (shiftBy T e tr i (x : B) * padTo e c N) =
      shiftBy T e tr i (x : B) * padTo e c N
    have hx : shiftBy T e tr i (x : B) ∈ T c :=
      (StarSubalgebra.mem_inf.1 (shiftBy_mem_relativeCommutant h hi hik x)).2
    rw [← mul_assoc, padTo_mul_comm_of_mem h c N hx, mul_assoc, padTo_mul_self h]

/-- The element of a slice absorbs the completion of its lower row on the right. -/
theorem sliceEl_mul_padTo (h : IsAlgebraicJonesTower T e tr) {N c : ℕ}
    {g : Slice (Label T)} (hg : g.Fits false c)
    (hN : Even (N + c)) (hc : c ≤ N) (hc' : c - g.top + g.bot ≤ N) :
    sliceEl T e tr δ N c g * padTo e (c - g.top + g.bot) N = sliceEl T e tr δ N c g := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · change i + 2 ≤ c at hg
    change (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N) * padTo e (c - 2) N =
      (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N)
    have hpp : padTo e c N * padTo e (c - 2) N = padTo e (c - 2) N := by
      refine padTo_mul_padTo' h (by omega) hc ?_ ?_
      · rw [Nat.even_iff]
        omega
      · rw [Nat.even_iff] at hN ⊢
        omega
    have hpe : padTo e (c - 2) N = e (c - 1) * padTo e c N := by
      have h0 := padTo_eq_e_mul e (c := c - 2) (N := N) (by omega)
      rwa [show c - 2 + 1 = c - 1 by omega, show c - 2 + 2 = c by omega] at h0
    have hue : up e (i + 1) (c - 1 - i) * e (c - 1) = up e (i + 1) (c - 1 - i) := by
      have h1 : c - 1 - i = (c - 2 - i) + 1 := by omega
      have h2 : i + 1 + (c - 2 - i) = c - 1 := by omega
      have h3 : c - 1 = (c - 2) + 1 := by omega
      rw [h1, up_succ_right, h2, mul_assoc, h3, h.e_mul_self (c - 2)]
    rw [smul_mul_assoc, mul_assoc, hpp, hpe, ← mul_assoc, hue]
  · change (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N) *
        padTo e (c + 2) N =
      (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N)
    rw [smul_mul_assoc, mul_assoc, padTo_mul_self h]
  · obtain ⟨hik, hs⟩ : i + k ≤ c ∧ shade false i = false := hg
    change shiftBy T e tr i (x : B) * padTo e c N * padTo e (c - k + k) N =
      shiftBy T e tr i (x : B) * padTo e c N
    rw [show c - k + k = c by omega, mul_assoc, padTo_mul_self h]

/-- Stabilisation of a slice: passing from `N` to `N + 2` strings multiplies by `e (N + 1)`. -/
theorem sliceEl_add_two {N c : ℕ} {g : Slice (Label T)} (hg : g.Fits false c)
    (hN : Even (N + c)) (hc : c ≤ N) (hc' : c - g.top + g.bot ≤ N) :
    sliceEl T e tr δ (N + 2) c g = sliceEl T e tr δ N c g * e (N + 1) := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · change (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c (N + 2)) =
      (δ : ℂ) ^ (c - 2 - i) • (up e (i + 1) (c - 1 - i) * padTo e c N) * e (N + 1)
    rw [padTo_add_two e hN hc, smul_mul_assoc, mul_assoc]
  · change c - 0 + 2 ≤ N at hc'
    have hN2 : Even (N + (c + 2)) := by
      rw [Nat.even_iff] at hN ⊢
      omega
    change (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) (N + 2)) =
      (δ : ℂ) ^ (c + 1 - i) • (down e (i + 1) (c + 1 - i) * padTo e (c + 2) N) * e (N + 1)
    rw [padTo_add_two e hN2 (show c + 2 ≤ N by omega), smul_mul_assoc, mul_assoc]
  · change shiftBy T e tr i (x : B) * padTo e c (N + 2) =
      shiftBy T e tr i (x : B) * padTo e c N * e (N + 1)
    rw [padTo_add_two e hN hc, mul_assoc]

/-! ### Lists of slices -/

/-- The element of a valid list of slices lies in `(T 0)' ∩ T N`. -/
theorem eval_mem (h : IsAlgebraicJonesTower T e tr) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    eval T e tr δ N a w ∈ relativeCommutant (T 0) (T N) := by
  induction w generalizing a with
  | nil => exact padTo_mem_relativeCommutant h hN (by omega)
  | cons g w ih =>
    obtain ⟨hg, hw⟩ : g.Fits false a ∧ Valid false (a - g.top + g.bot) w b := hw
    obtain ⟨h1, h2⟩ := fits_bound hg
    rw [List.length_cons] at hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN h2 ⊢
      omega
    exact mul_mem (sliceEl_mem h hg hN (by omega) (by omega)) (ih hw hN2 (by omega))

/-- The element of a valid list of slices absorbs the completion of its top row on the
left. -/
theorem padTo_mul_eval (h : IsAlgebraicJonesTower T e tr) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b) (hN' : a + 2 * w.length ≤ N) :
    padTo e a N * eval T e tr δ N a w = eval T e tr δ N a w := by
  cases w with
  | nil => exact padTo_mul_self h a N
  | cons g w =>
    obtain ⟨hg, hw⟩ : g.Fits false a ∧ Valid false (a - g.top + g.bot) w b := hw
    obtain ⟨h1, h2⟩ := fits_bound hg
    rw [List.length_cons] at hN'
    change padTo e a N * (sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) w) =
      sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) w
    rw [← mul_assoc, padTo_mul_sliceEl h hg (by omega)]

/-- The element of a valid list of slices absorbs the completion of its bottom row on the
right. -/
theorem eval_mul_padTo (h : IsAlgebraicJonesTower T e tr) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    eval T e tr δ N a w * padTo e b N = eval T e tr δ N a w := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := hw
    rw [← hab]
    exact padTo_mul_self h a N
  | cons g w ih =>
    obtain ⟨hg, hw⟩ : g.Fits false a ∧ Valid false (a - g.top + g.bot) w b := hw
    obtain ⟨h1, h2⟩ := fits_bound hg
    rw [List.length_cons] at hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN h2 ⊢
      omega
    change sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) w * padTo e b N =
      sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) w
    rw [mul_assoc, ih hw hN2 (by omega)]

/-- The element of a concatenation of lists of slices is the product of their elements. -/
theorem eval_append (h : IsAlgebraicJonesTower T e tr) {N a b c : ℕ}
    {u v : List (Slice (Label T))} (hu : Valid false a u c)
    (hv : Valid false c v b) (hN : Even (N + a)) (hN' : a + 2 * (u ++ v).length ≤ N) :
    eval T e tr δ N a (u ++ v) = eval T e tr δ N a u * eval T e tr δ N c v := by
  induction u generalizing a with
  | nil =>
    have hac : a = c := hu
    rw [← hac] at hv ⊢
    exact (padTo_mul_eval h hv hN').symm
  | cons g u ih =>
    obtain ⟨hg, hu⟩ : g.Fits false a ∧ Valid false (a - g.top + g.bot) u c := hu
    obtain ⟨h1, h2⟩ := fits_bound hg
    rw [List.cons_append, List.length_cons] at hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN h2 ⊢
      omega
    change sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) (u ++ v) =
      sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) u * eval T e tr δ N c v
    rw [ih hu hN2 (by omega), mul_assoc]

/-- Stabilisation: passing from `N` to `N + 2` strings multiplies by `e (N + 1)`. -/
theorem eval_add_two (h : IsAlgebraicJonesTower T e tr) {N a b : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w b)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    eval T e tr δ (N + 2) a w = eval T e tr δ N a w * e (N + 1) := by
  induction w generalizing a with
  | nil => exact padTo_add_two e hN (by omega)
  | cons g w ih =>
    obtain ⟨hg, hw⟩ : g.Fits false a ∧ Valid false (a - g.top + g.bot) w b := hw
    obtain ⟨h1, h2⟩ := fits_bound hg
    rw [List.length_cons] at hN'
    have hN2 : Even (N + (a - g.top + g.bot)) := by
      rw [Nat.even_iff] at hN h2 ⊢
      omega
    have hm : eval T e tr δ N (a - g.top + g.bot) w ∈ T N :=
      (StarSubalgebra.mem_inf.1 (eval_mem h hw hN2 (by omega))).2
    change sliceEl T e tr δ (N + 2) a g * eval T e tr δ (N + 2) (a - g.top + g.bot) w =
      sliceEl T e tr δ N a g * eval T e tr δ N (a - g.top + g.bot) w * e (N + 1)
    rw [sliceEl_add_two hg hN (by omega) (by omega), ih hw hN2 (by omega),
      mul_mul_mul_of_comm (h.e_mul_self N) (h.e_commute N hm)]

/-- A local equality of elements extends to the lists that contain the two sublists. -/
theorem eval_congr_context (h : IsAlgebraicJonesTower T e tr) {N a b c c' : ℕ}
    {u v l l' : List (Slice (Label T))} (hu : Valid false a u c)
    (hl : Valid false c l c') (hl' : Valid false c l' c') (hv : Valid false c' v b)
    (hN : Even (N + a)) (hN1 : a + 2 * (u ++ l ++ v).length ≤ N)
    (hN2 : a + 2 * (u ++ l' ++ v).length ≤ N)
    (hll' : eval T e tr δ N c l = eval T e tr δ N c l') :
    eval T e tr δ N a (u ++ l ++ v) = eval T e tr δ N a (u ++ l' ++ v) := by
  simp only [List.length_append] at hN1 hN2
  rw [eval_append h (hu.append hl) hv hN (by simp only [List.length_append]; omega),
    eval_append h hu hl hN (by simp only [List.length_append]; omega),
    eval_append h (hu.append hl') hv hN (by simp only [List.length_append]; omega),
    eval_append h hu hl' hN (by simp only [List.length_append]; omega), hll']

/-- The element of a list of slices with `a` end points on both sides is `y * p` for an element
`y` of `(T 0)' ∩ T a`. -/
theorem exists_eval_eq (h : IsAlgebraicJonesTower T e tr) {N a : ℕ}
    {w : List (Slice (Label T))} (hw : Valid false a w a)
    (hN : Even (N + a)) (hN' : a + 2 * w.length ≤ N) :
    ∃ y ∈ relativeCommutant (T 0) (T a), eval T e tr δ N a w = y * padTo e a N := by
  obtain ⟨y, hy, hy'⟩ :=
    exists_padTo_mul_mul_padTo h hN (by omega) (eval_mem (δ := δ) h hw hN hN')
  refine ⟨y, hy, ?_⟩
  rw [← hy', padTo_mul_eval h hw hN', eval_mul_padTo h hw hN hN']

/-- The element of a single box. -/
theorem eval_box (h : IsAlgebraicJonesTower T e tr) {N c i k : ℕ}
    (x : Label T k) (hik : i + k ≤ c) :
    eval T e tr δ N c [Slice.box i x] = shiftBy T e tr i (x : B) * padTo e c N := by
  change shiftBy T e tr i (x : B) * padTo e c N * padTo e (c - k + k) N =
    shiftBy T e tr i (x : B) * padTo e c N
  rw [show c - k + k = c by omega, mul_assoc, padTo_mul_self h]

end Tower

end Subfactor
