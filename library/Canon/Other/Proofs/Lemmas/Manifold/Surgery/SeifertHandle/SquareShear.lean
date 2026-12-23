import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Charts
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Shears

/-!
# The walls of the square domain as graphs

In the half-space the sides of the square domain lie over three vertical lines. A shear tilts
these, the middle one against the two others, and then the two kinds of sides lie over and under
one graph.

## Main definitions

* `Canon.SeifertHandle.squareShear`: the shear;
* `Canon.SeifertHandle.squareGraph`: the graph;
* `Canon.SeifertHandle.graphSquareWall`: the walls after the shear.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The zigzag through `(-2, 0)`, `(-1, 1)`, `(0, -1)`, `(1, 1)` and `(2, 0)`. -/
def zigzag (w : ℝ) : ℝ := min (2 * |w| - 1) (max 0 (2 - |w|))

theorem abs_zigzag_sub_le (x y : ℝ) : |zigzag x - zigzag y| ≤ 2 * |x - y| := by
  have h := abs_abs_sub_abs_le_abs_sub x y
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show 2 * |x| - 1 - (2 * |y| - 1) = 2 * (|x| - |y|) by ring, abs_mul, abs_two]
    linarith
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    · rw [show 2 - |x| - (2 - |y|) = -(|x| - |y|) by ring, abs_neg]
      linarith [abs_nonneg (x - y)]

theorem zigzag_of_two_le {w : ℝ} (h : 2 ≤ |w|) : zigzag w = 0 := by
  rw [zigzag, max_eq_left (by linarith), min_eq_right (by linarith)]

/-- The tilt of the vertical lines. -/
def squareTilt : FibreShear (ℝ × ℝ) where
  toFun x w := w + (2 * clampUnit x.1 - 1) / 4 * taper x.1 x.2 * zigzag w
  continuous := by unfold clampUnit taper zigzag; fun_prop
  strictMono x w w' h := by
    have h1 := clampUnit_nonneg x.1
    have h2 := clampUnit_le_one x.1
    obtain ⟨h3, h4⟩ := taper_mem x.1 x.2
    have hc : |(2 * clampUnit x.1 - 1) / 4 * taper x.1 x.2| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg h3]
      have : |(2 * clampUnit x.1 - 1) / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg ((2 * clampUnit x.1 - 1) / 4)]
    have hz := abs_zigzag_sub_le w w'
    rw [abs_of_nonpos (by linarith : w - w' ≤ 0)] at hz
    have := abs_mul ((2 * clampUnit x.1 - 1) / 4 * taper x.1 x.2) (zigzag w - zigzag w')
    have := le_abs_self ((2 * clampUnit x.1 - 1) / 4 * taper x.1 x.2 * (zigzag w - zigzag w'))
    have := mul_le_mul hc hz (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  exists_bound x := exists_bound_of_eq_self (by unfold zigzag; fun_prop) 2 fun w hw => by
    rw [zigzag_of_two_le hw, mul_zero, add_zero]

/-- The shear of space by the tilt. -/
def squareShear : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ := alongShear squareTilt

theorem squareShear_apply (p : ℝ × ℝ × ℝ) : squareShear p =
    (p.1 + (2 * clampUnit p.2.1 - 1) / 4 * taper p.2.1 p.2.2 * zigzag p.1, p.2) := rfl

/-- The graph through `(-5/4, 0)`, `(-3/4, 1)`, `(-1/4, 1)`, `(1/4, 0)`, `(3/4, 0)` and
`(5/4, 1)`. -/
def squareGraph (w : ℝ) : ℝ :=
  clampUnit (2 * w + 5 / 2) - clampUnit (2 * w + 1 / 2) + clampUnit (2 * w - 3 / 2)

theorem continuous_squareGraph : Continuous squareGraph := by
  unfold squareGraph clampUnit; fun_prop

theorem squareGraph_cases (w : ℝ) :
    (w ≤ -(5 / 4) ∧ squareGraph w = 0) ∨
    (w ∈ Icc (-(5 / 4) : ℝ) (-(3 / 4)) ∧ squareGraph w = 2 * w + 5 / 2) ∨
    (w ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4)) ∧ squareGraph w = 1) ∨
    (w ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧ squareGraph w = 1 / 2 - 2 * w) ∨
    (w ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ squareGraph w = 0) ∨
    (w ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧ squareGraph w = 2 * w - 3 / 2) ∨
    (5 / 4 ≤ w ∧ squareGraph w = 1) := by
  unfold squareGraph
  rcases le_total w (-(5 / 4)) with h₁ | h₁
  · left
    rw [clampUnit_of_nonpos (by linarith), clampUnit_of_nonpos (by linarith),
      clampUnit_of_nonpos (by linarith)]
    exact ⟨h₁, by norm_num⟩
  rcases le_total w (-(3 / 4)) with h₂ | h₂
  · right; left
    rw [clampUnit_of_mem ⟨by linarith, by linarith⟩, clampUnit_of_nonpos (by linarith),
      clampUnit_of_nonpos (by linarith)]
    exact ⟨⟨h₁, h₂⟩, by ring⟩
  rcases le_total w (-(1 / 4)) with h₃ | h₃
  · right; right; left
    rw [clampUnit_of_one_le (by linarith), clampUnit_of_nonpos (by linarith),
      clampUnit_of_nonpos (by linarith)]
    exact ⟨⟨h₂, h₃⟩, by norm_num⟩
  rcases le_total w (1 / 4) with h₄ | h₄
  · right; right; right; left
    rw [clampUnit_of_one_le (by linarith), clampUnit_of_mem ⟨by linarith, by linarith⟩,
      clampUnit_of_nonpos (by linarith)]
    exact ⟨⟨h₃, h₄⟩, by ring⟩
  rcases le_total w (3 / 4) with h₅ | h₅
  · right; right; right; right; left
    rw [clampUnit_of_one_le (by linarith), clampUnit_of_one_le (by linarith),
      clampUnit_of_nonpos (by linarith)]
    exact ⟨⟨h₄, h₅⟩, by norm_num⟩
  rcases le_total w (5 / 4) with h₆ | h₆
  · right; right; right; right; right; left
    rw [clampUnit_of_one_le (by linarith), clampUnit_of_one_le (by linarith),
      clampUnit_of_mem ⟨by linarith, by linarith⟩]
    exact ⟨⟨h₅, h₆⟩, by ring⟩
  · right; right; right; right; right; right
    rw [clampUnit_of_one_le (by linarith), clampUnit_of_one_le (by linarith),
      clampUnit_of_one_le (by linarith)]
    exact ⟨h₆, by norm_num⟩

theorem squareGraph_mem (w : ℝ) : squareGraph w ∈ Icc (0 : ℝ) 1 := by
  rcases squareGraph_cases w with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ |
    ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor <;> linarith

/-- The parts of the line under which the first kind of sides lies. -/
def squareUpper : Set ℝ := Iic (-(3 / 4)) ∪ Icc (-(1 / 4)) (5 / 4)

/-- The parts of the line over which the second kind of sides lies. -/
def squareLower : Set ℝ := Icc (-(5 / 4)) (1 / 4) ∪ Ici (3 / 4)

/-- The walls of the square domain after the shear. -/
def graphSquareWall : Fin 3 → Set (ℝ × ℝ × ℝ) :=
  ![{q | q.2.2 = 0 ∧ q.2.1 ∈ Icc (squareGraph q.1) 1 ∧ q.1 ∈ squareUpper},
    {q | q.2.2 = 0 ∧ q.2.1 ∈ Icc 0 (squareGraph q.1) ∧ q.1 ∈ squareLower},
    {q | q.2.2 = 0 ∧ (q.2.1 ≤ 0 ∨ 1 ≤ q.2.1)}]

theorem mem_squareUpper_iff {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ Icc (squareGraph t) 1 ∧ t ∈ squareUpper ↔
      t ≤ s / 2 - 5 / 4 ∨ (1 / 4 - s / 2 ≤ t ∧ t ≤ s / 2 + 3 / 4) := by
  obtain ⟨hs0, hs1⟩ := hs
  simp only [squareUpper, mem_union, mem_Iic, mem_Icc]
  rcases squareGraph_cases t with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ |
    ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor
  all_goals first
    | (rintro ⟨⟨h₁, -⟩, hd | ⟨hd, hd'⟩⟩ <;>
        first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, by linarith⟩)
    | (rintro (hd | ⟨hd, hd'⟩) <;> refine ⟨⟨by linarith, hs1⟩, ?_⟩ <;>
        first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, by linarith⟩)

theorem mem_squareLower_iff {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ Icc 0 (squareGraph t) ∧ t ∈ squareLower ↔
      s / 2 + 3 / 4 ≤ t ∨ (s / 2 - 5 / 4 ≤ t ∧ t ≤ 1 / 4 - s / 2) := by
  obtain ⟨hs0, hs1⟩ := hs
  simp only [squareLower, mem_union, mem_Ici, mem_Icc]
  rcases squareGraph_cases t with ⟨h, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ |
    ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨h, e⟩ <;> rw [e] <;> constructor
  all_goals first
    | (rintro ⟨⟨-, h₁⟩, ⟨hd, hd'⟩ | hd⟩ <;>
        first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, by linarith⟩)
    | (rintro (hd | ⟨hd, hd'⟩) <;> refine ⟨⟨hs0, by linarith⟩, ?_⟩ <;>
        first | exact Or.inr (by linarith) | exact Or.inl ⟨by linarith, by linarith⟩)

theorem squareShear_mem_graphSquareWall_iff (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    squareShear p ∈ graphSquareWall i ↔ p ∈ halfSquareWall i := by
  obtain ⟨w, s, τ⟩ := p
  by_cases hτ : τ = 0
  swap
  · fin_cases i <;> exact ⟨fun h => absurd h.1 hτ, fun h => absurd h.1 hτ⟩
  subst hτ
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  swap
  · fin_cases i
    · exact ⟨fun h => absurd ⟨(squareGraph_mem _).1.trans h.2.1.1, h.2.1.2⟩ hs,
        fun h => absurd h.2.1 hs⟩
    · exact ⟨fun h => absurd ⟨h.2.1.1, h.2.1.2.trans (squareGraph_mem _).2⟩ hs,
        fun h => absurd h.2.1 hs⟩
    · exact Iff.rfl
  set c := (2 * s - 1) / 4 with hc
  set f : ℝ → ℝ := fun x => x + c * zigzag x with hf
  have hval : squareShear (w, s, 0) = (f w, s, 0) := by
    rw [squareShear_apply]
    simp only [clampUnit_of_mem hs, taper_of_mem hs, mul_one, hf, hc]
  have hm : StrictMono f := by
    have h := squareTilt.strictMono (s, 0)
    simpa [squareTilt, clampUnit_of_mem hs, taper_of_mem hs, hf, hc] using h
  obtain ⟨hs0, hs1⟩ := hs
  have e₁ : f (-1) = s / 2 - 5 / 4 := by norm_num [hf, hc, zigzag]; ring
  have e₂ : f 0 = 1 / 4 - s / 2 := by norm_num [hf, hc, zigzag]; ring
  have e₃ : f 1 = s / 2 + 3 / 4 := by norm_num [hf, hc, zigzag]; ring
  have i₁ := hm.le_iff_le (a := w) (b := -1)
  have i₂ := hm.le_iff_le (a := 0) (b := w)
  have i₃ := hm.le_iff_le (a := w) (b := 1)
  have i₄ := hm.le_iff_le (a := -1) (b := w)
  have i₅ := hm.le_iff_le (a := w) (b := 0)
  have i₆ := hm.le_iff_le (a := 1) (b := w)
  rw [e₁] at i₁ i₄
  rw [e₂] at i₂ i₅
  rw [e₃] at i₃ i₆
  rw [hval]
  fin_cases i
  · show (0 : ℝ) = 0 ∧ s ∈ Icc (squareGraph (f w)) 1 ∧ f w ∈ squareUpper ↔
      (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ (w ≤ -1 ∨ w ∈ Icc (0 : ℝ) 1)
    simp only [true_and, mem_Icc, ← i₁, ← i₂, ← i₃]
    rw [← mem_Icc, ← mem_Icc, mem_squareUpper_iff ⟨hs0, hs1⟩]
    exact ⟨fun h => ⟨⟨hs0, hs1⟩, h⟩, And.right⟩
  · show (0 : ℝ) = 0 ∧ s ∈ Icc 0 (squareGraph (f w)) ∧ f w ∈ squareLower ↔
      (0 : ℝ) = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ (1 ≤ w ∨ w ∈ Icc (-1 : ℝ) 0)
    simp only [true_and, mem_Icc, ← i₄, ← i₅, ← i₆]
    rw [← mem_Icc, ← mem_Icc, mem_squareLower_iff ⟨hs0, hs1⟩]
    exact ⟨fun h => ⟨⟨hs0, hs1⟩, h⟩, And.right⟩
  · exact Iff.rfl

end Canon.SeifertHandle

end
