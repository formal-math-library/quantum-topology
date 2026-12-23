/-
The cells of a cubical grid.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The cells of a cubical grid

The cells of the grid of mesh `2 * a` in `ι → ℝ` are indexed by integer vectors `z`: the cell
of `z` has centre `a * z` and extends by `a` in the directions of the odd entries of `z` and not
at all in the others.  A displacement is close in the grid if in every coordinate it is small or
stays deep inside one interval of the grid; this relation composes.

## Main definitions

* `Topology.CubicalGrid.box a z r`: the open `r`-neighbourhood of the cell of `z`.
* `Topology.CubicalGrid.IsFace f z`: the cell of `f` lies in that of `z`.
* `Topology.CubicalGrid.Close a g ε x x'`: `x` and `x'` are `ε`-close, or both `g`-deep inside
  one interval.

## Main results

* `Topology.CubicalGrid.isFace_of_mem`: what lies deep in one cell is near another only if the
  first is a face of the second.
* `Topology.CubicalGrid.exists_face_of_le_abs`: what is near the boundary of a cell is near a
  proper face.
-/

open Set

noncomputable section

namespace Topology.CubicalGrid

variable {ι : Type} {a g g' r ε ε' : ℝ}

/-- Half the width of a cell in a coordinate whose entry is `k`. -/
def halfWidth (a : ℝ) (k : ℤ) : ℝ := if Odd k then a else 0

theorem halfWidth_odd {k : ℤ} (h : Odd k) : halfWidth a k = a := if_pos h

theorem halfWidth_even {k : ℤ} (h : Even k) : halfWidth a k = 0 :=
  if_neg (Int.not_odd_iff_even.2 h)

theorem halfWidth_nonneg (ha : 0 ≤ a) (k : ℤ) : 0 ≤ halfWidth a k := by
  unfold halfWidth
  split_ifs <;> linarith

theorem halfWidth_le (ha : 0 ≤ a) (k : ℤ) : halfWidth a k ≤ a := by
  unfold halfWidth
  split_ifs <;> linarith

/-- The open `r`-neighbourhood of the cell of `z`. -/
def box (a : ℝ) (z : ι → ℤ) (r : ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |x i - a * z i| < halfWidth a (z i) + r}

theorem box_mono {z : ι → ℤ} {r' : ℝ} (h : r ≤ r') : box a z r ⊆ box a z r' :=
  fun _ hx i => (hx i).trans_le (by linarith)

theorem isOpen_box [Finite ι] (z : ι → ℤ) : IsOpen (box a z r) := by
  have h : box a z r = ⋂ i, {x | |x i - a * z i| < halfWidth a (z i) + r} := by
    ext x
    simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (((continuous_apply i).sub continuous_const).abs) continuous_const

/-- The cell of `f` lies in that of `z`. -/
def IsFace (f z : ι → ℤ) : Prop := ∀ i, |f i - z i| ≤ 1 ∧ (Even (z i) → f i = z i)

theorem IsFace.refl (z : ι → ℤ) : IsFace z z := fun _ => ⟨by simp, fun _ => rfl⟩

/-- A smaller integer than two of the parity of zero is zero. -/
theorem eq_zero_of_even {k : ℤ} (hk : |k| < 2) (h : Even k) : k = 0 := by
  obtain ⟨l, rfl⟩ := h
  rw [abs_lt] at hk
  omega

theorem IsFace.trans {f z w : ι → ℤ} (h : IsFace f z) (h' : IsFace z w) : IsFace f w := by
  intro i
  rcases Int.even_or_odd (z i) with hz | hz
  · rw [(h i).2 hz]
    exact h' i
  · have hw : ¬Even (w i) := fun hw => Int.not_even_iff_odd.2 hz ((h' i).2 hw ▸ hw)
    have he : z i = w i := sub_eq_zero.1 (eq_zero_of_even (by linarith [(h' i).1])
      (hz.sub_odd (Int.not_even_iff_odd.1 hw)))
    exact ⟨he ▸ (h i).1, fun h2 => absurd h2 hw⟩

/-- Near a face is near the cell. -/
theorem IsFace.box_subset {f z : ι → ℤ} (h : IsFace f z) (ha : 0 ≤ a) :
    box a f r ⊆ box a z r := by
  intro x hx i
  rcases Int.even_or_odd (z i) with hz | hz
  · rw [← (h i).2 hz]
    exact hx i
  · rw [halfWidth_odd hz]
    have h1 := hx i
    rcases Int.even_or_odd (f i) with hf | hf
    · rw [halfWidth_even hf, zero_add] at h1
      have h2 : |a * f i - a * z i| ≤ a := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ha, ← Int.cast_sub, ← Int.cast_abs]
        exact mul_le_of_le_one_right ha (by exact_mod_cast (h i).1)
      rw [abs_lt] at h1 ⊢
      rw [abs_le] at h2
      constructor <;> linarith
    · rw [halfWidth_odd hf] at h1
      rwa [← sub_eq_zero.1 (eq_zero_of_even (by linarith [(h i).1]) (hf.sub_odd hz))]

theorem IsFace.odd {f z : ι → ℤ} (h : IsFace f z) {i : ι} (hf : Odd (f i)) : Odd (z i) := by
  by_contra hz
  rw [Int.not_odd_iff_even] at hz
  exact Int.not_even_iff_odd.2 hf ((h i).2 hz ▸ hz)

/-- The number of odd entries, the dimension of the cell. -/
def dim [Fintype ι] (z : ι → ℤ) : ℕ := (Finset.univ.filter fun i => Odd (z i)).card

theorem IsFace.dim_lt [Fintype ι] {f z : ι → ℤ} (h : IsFace f z) (hne : f ≠ z) :
    dim f < dim z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hz : Odd (z i) := Int.not_even_iff_odd.1 fun hz => hi ((h i).2 hz)
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h.odd hj
  · simpa using hz
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hf
    exact hi (sub_eq_zero.1 (eq_zero_of_even (by linarith [(h i).1]) (hf.sub_odd hz)))

/-- An integer times `a` which is smaller than `a` times a natural number is smaller than it. -/
theorem abs_lt_of_abs_mul_lt (ha : 0 < a) {k : ℤ} {n : ℕ} (h : |a * k| < a * n) :
    |k| < (n : ℤ) := by
  rw [abs_mul, abs_of_pos ha, ← Int.cast_abs] at h
  exact_mod_cast lt_of_mul_lt_mul_left h ha.le

/-- Two entries near one number differ by little. -/
theorem abs_lt_of_near (ha : 0 < a) {k l : ℤ} {x c d : ℝ} {n : ℕ} (hk : |x - a * k| < c)
    (hl : |x - a * l| ≤ d) (h : c + d ≤ a * n) : |k - l| < (n : ℤ) := by
  refine abs_lt_of_abs_mul_lt ha ?_
  push_cast
  rw [abs_lt] at hk ⊢
  rw [abs_le] at hl
  constructor <;> linarith [mul_sub a (k : ℝ) (l : ℝ)]

/-- What lies in the cell of `z` deep inside is near the cell of `f` only if `z` is a face of
`f`. -/
theorem isFace_of_mem (ha : 0 < a) {z f : ι → ℤ} {x : ι → ℝ} (hr : r ≤ g) (hg : g + r ≤ a)
    (hx : ∀ i, |x i - a * z i| < if Odd (z i) then a - g else g) (hf : x ∈ box a f r) :
    IsFace z f := by
  intro i
  have h1 := hx i
  have h2 := (hf i).le
  rcases Int.even_or_odd (f i) with he | ho
  · rw [halfWidth_even he, zero_add] at h2
    split_ifs at h1 with hz
    · have h : |z i - f i| < ((1 : ℕ) : ℤ) :=
        abs_lt_of_near ha h1 h2 (by push_cast; linarith)
      have : z i = f i := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by simpa using h))
      exact ⟨by simp [this], fun _ => this⟩
    · have h : |z i - f i| < ((2 : ℕ) : ℤ) :=
        abs_lt_of_near ha h1 h2 (by push_cast; linarith)
      have : z i = f i := sub_eq_zero.1
        (eq_zero_of_even (by simpa using h) ((Int.not_odd_iff_even.1 hz).sub he))
      exact ⟨by simp [this], fun _ => this⟩
  · rw [halfWidth_odd ho] at h2
    refine ⟨?_, fun he => absurd ho (Int.not_odd_iff_even.2 he)⟩
    have h : |z i - f i| < ((2 : ℕ) : ℤ) := abs_lt_of_near ha h1 h2 (by
      push_cast
      split_ifs <;> linarith)
    generalize |z i - f i| = d at h ⊢
    omega

/-- What is near the boundary of a cell is near a proper face of it. -/
theorem exists_face_of_le_abs [DecidableEq ι] {z : ι → ℤ} {x : ι → ℝ} {i : ι}
    (hx : x ∈ box a z r) (hi : Odd (z i)) (h : a - r < |x i - a * z i|) :
    ∃ f, IsFace f z ∧ f ≠ z ∧ x ∈ box a f r := by
  have key : ∀ s : ℤ, |s| = 1 → |x i - a * ((z i : ℝ) + s)| < r →
      ∃ f, IsFace f z ∧ f ≠ z ∧ x ∈ box a f r := by
    intro s hs hxs
    have he : Even (z i + s) := by
      rcases (abs_eq (zero_le_one' ℤ)).1 hs with rfl | rfl
      · exact hi.add_odd odd_one
      · exact hi.add_odd (by decide)
    refine ⟨Function.update z i (z i + s), fun j => ?_, fun he => ?_, fun j => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · refine ⟨?_, fun h2 => absurd h2 (Int.not_even_iff_odd.2 hi)⟩
        rw [Function.update_self]
        simp [hs]
      · simp [Function.update_of_ne hj]
    · have := congrFun he i
      simp only [Function.update_self, add_eq_left] at this
      simp [this] at hs
    · rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, halfWidth_even he, zero_add]
        push_cast
        exact hxs
      · rw [Function.update_of_ne hj]
        exact hx j
  have h2 := hx i
  rw [halfWidth_odd hi, abs_lt] at h2
  rcases lt_abs.1 h with h1 | h1
  · refine key 1 rfl ?_
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  · refine key (-1) rfl ?_
    push_cast
    rw [abs_lt]
    constructor <;> linarith

/-- The numbers are `ε`-close, or both at least `g` deep inside one interval of the grid. -/
def Close (a g ε x x' : ℝ) : Prop :=
  |x - x'| < ε ∨ ∃ k : ℤ, Odd k ∧ |x - a * k| ≤ a - g ∧ |x' - a * k| ≤ a - g

theorem Close.refl (hε : 0 < ε) (x : ℝ) : Close a g ε x x := Or.inl (by simpa using hε)

theorem Close.mono {x x' : ℝ} (h : Close a g ε x x') (hg : g' ≤ g) (hε : ε ≤ ε') :
    Close a g' ε' x x' :=
  h.imp (fun h => h.trans_le hε) fun ⟨k, hk, h1, h2⟩ =>
    ⟨k, hk, h1.trans (by linarith), h2.trans (by linarith)⟩

theorem Close.trans (ha : 0 < a) {x y z g₁ g₂ ε₁ ε₂ : ℝ} (h₁ : Close a g₁ ε₁ x y)
    (h₂ : Close a g₂ ε₂ y z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hg : 0 < g) (hg₁ : g + ε₂ ≤ g₁)
    (hg₂ : g + ε₁ ≤ g₂) : Close a g (ε₁ + ε₂) x z := by
  rcases h₁ with h₁ | ⟨k, hk, hx, hy⟩ <;> rcases h₂ with h₂ | ⟨l, hl, hy', hz⟩
  · refine Or.inl ?_
    rw [abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith
  · refine Or.inr ⟨l, hl, ?_, hz.trans (by linarith)⟩
    rw [abs_lt] at h₁
    rw [abs_le] at hy' ⊢
    constructor <;> linarith
  · refine Or.inr ⟨k, hk, hx.trans (by linarith), ?_⟩
    rw [abs_lt] at h₂
    rw [abs_le] at hy ⊢
    constructor <;> linarith
  · have h : |k - l| < ((2 : ℕ) : ℤ) :=
      abs_lt_of_near ha (hy.trans_lt (b := a - g₁) (c := a) (by linarith)) hy'
        (by push_cast; linarith)
    have := sub_eq_zero.1 (eq_zero_of_even (by simpa using h) (hk.sub_odd hl))
    subst this
    exact Or.inr ⟨k, hk, hx.trans (by linarith), hz.trans (by linarith)⟩

theorem Close.lt {x x' : ℝ} (h : Close a g ε x x') (hg : 0 < g) :
    |x - x'| < max ε (2 * a) := by
  rcases h with h | ⟨k, -, h1, h2⟩
  · exact h.trans_le (le_max_left _ _)
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [abs_le] at h1 h2
    rw [abs_lt]
    constructor <;> linarith

/-- Near a point of the lattice the displacement is small. -/
theorem Close.lt_of_even (ha : 0 < a) {x x' : ℝ} {k : ℤ} (h : Close a g ε x x') (hk : Even k)
    (hx : |x' - a * k| < g) : |x - x'| < ε := by
  rcases h with h | ⟨l, hl, -, h2⟩
  · exact h
  · have h3 := abs_lt_of_near ha (n := 1) hx h2 (by push_cast; linarith)
    have := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by simpa using h3))
    exact absurd (this ▸ hk) (Int.not_even_iff_odd.2 hl)

/-- Inside an interval of the grid the displacement stays in it. -/
theorem Close.abs_le_of_odd (ha : 0 < a) {x x' : ℝ} {k : ℤ} (h : Close a g ε x x') (hk : Odd k)
    (hx : |x' - a * k| ≤ a - ε) (hg : 0 < g) (hε : 0 ≤ ε) : |x - a * k| ≤ a := by
  rcases h with h | ⟨l, hl, h1, h2⟩
  · rw [abs_lt] at h
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  · by_cases hkl : k = l
    · subst hkl
      exact h1.trans (by linarith)
    · exfalso
      have h3 := abs_lt_of_near ha (n := 2) (hx.trans_lt (b := a - ε) (c := a + g) (by linarith))
        h2 (by push_cast; linarith)
      exact hkl (sub_eq_zero.1 (eq_zero_of_even (by simpa using h3) (hk.sub_odd hl)))

/-- Every point is in a top cell. -/
theorem exists_odd_near (ha : 0 < a) (x : ι → ℝ) :
    ∃ w : ι → ℤ, (∀ i, Odd (w i)) ∧ ∀ i, |x i - a * w i| ≤ a := by
  refine ⟨fun i => 2 * ⌊x i / (2 * a)⌋ + 1, fun i => odd_two_mul_add_one _, fun i => ?_⟩
  have h1 := Int.floor_le (x i / (2 * a))
  have h2 := Int.lt_floor_add_one (x i / (2 * a))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Only finitely many cells have centres in a bounded set. -/
theorem finite_setOf_abs_le [Finite ι] (ha : 0 < a) (R : ℝ) :
    {z : ι → ℤ | ∀ i, |a * z i| ≤ R}.Finite := by
  refine (Set.Finite.pi' (t := fun _ : ι => Icc (-⌈R / a⌉) ⌈R / a⌉)
    fun _ => finite_Icc _ _).subset fun z hz i => ?_
  have h := (hz i).trans (le_of_eq (mul_div_cancel₀ R ha.ne').symm)
  rw [abs_mul, abs_of_pos ha] at h
  have h' := (le_of_mul_le_mul_left h ha).trans (Int.le_ceil _)
  rw [← Int.cast_abs, Int.cast_le, abs_le] at h'
  exact h'

end Topology.CubicalGrid
