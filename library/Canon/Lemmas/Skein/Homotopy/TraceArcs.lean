/-
The cores of the standard crossing and of its two smoothings, as curves in the standard ball.
-/
import Canon.Lemmas.Skein.Kauffman.ColumnArcs
import Canon.Lemmas.Skein.Pictures

/-!
# The cores of the standard pictures as curves

The cores of the two bands of the standard crossing are the curves `x ↦ overStrip (x, 0)` and
`y ↦ underStrip (y, 0)`, `x, y ∈ [-3, 3]`, which enter and leave the standard ball at the four
*ports* `(±3, 0, 0)` and `(0, ±3, 0)`.  The cores of a standard smoothing inside the standard ball
are two arcs, the *branches* `u ↦ KauffmanSphere.smoothingArc α β u`, `u ∈ [-3, 3]`, `β = ±1`
(`α = 1` for the `0`-smoothing and `α = -1` for the `∞`-smoothing), each joining two ports:

* for the `0`-smoothing, the west port to the north port and the south port to the east port;
* for the `∞`-smoothing, the east port to the north port and the south port to the west port.

This file records these curves as continuous maps and proves what the computation of the classes
of the cores of a smoothing needs: the branches are injective, disjoint, lie in the standard ball,
exhaust the cores of the smoothing there, and end at the ports.

## Main definitions and results

* `Skein.Homotopy.overCore`, `Skein.Homotopy.underCore`: the cores of the standard crossing.
* `Skein.Homotopy.branch`: the branches of the standard smoothings.
* `Skein.Homotopy.branch_mem`, `Skein.Homotopy.exists_eq_branch`: the branches are the cores of
  the smoothing in the standard ball.
* `Skein.Homotopy.branch_injective`, `Skein.Homotopy.branch_ne`: they are disjoint arcs.
* `Skein.Homotopy.branch_one_one_neg_three` and the seven lemmas after it: the end points.
-/

open Set

noncomputable section

namespace Skein.Homotopy

open KauffmanSphere (E3 smoothingArcs)

/-- The core of the upper band of the standard crossing, as a curve: `x ↦ (x, 0, hill x)`. -/
def overCore : C(ℝ, E3) :=
  ⟨fun x => overStrip (x, 0), continuous_overStrip.comp (by fun_prop)⟩

/-- The core of the lower band of the standard crossing, as a curve: `y ↦ (0, y, -hill y)`. -/
def underCore : C(ℝ, E3) :=
  ⟨fun y => underStrip (y, 0), continuous_underStrip.comp (by fun_prop)⟩

/-- The branch of sign `β` of the cores of a standard smoothing, as a curve: the `0`-smoothing
for `α = 1` and the `∞`-smoothing for `α = -1`. -/
def branch (α β : ℝ) : C(ℝ, E3) :=
  ⟨KauffmanSphere.smoothingArc α β, by
    unfold KauffmanSphere.smoothingArc
    have := contDiff_smoothAbs.continuous
    fun_prop⟩

@[simp]
theorem overCore_apply (x : ℝ) : overCore x = overStrip (x, 0) :=
  rfl

@[simp]
theorem underCore_apply (y : ℝ) : underCore y = underStrip (y, 0) :=
  rfl

@[simp]
theorem branch_apply (α β u : ℝ) : branch α β u = KauffmanSphere.smoothingArc α β u :=
  rfl

/-- The core of the upper band lies in the standard ball for parameters in `[-3, 3]`. -/
theorem overCore_mem_standardBall {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    overCore x ∈ standardBall :=
  overStrip_mem_standardBall ⟨hx, by norm_num, by norm_num⟩

/-- The core of the lower band lies in the standard ball for parameters in `[-3, 3]`. -/
theorem underCore_mem_standardBall {y : ℝ} (hy : y ∈ Icc (-3 : ℝ) 3) :
    underCore y ∈ standardBall :=
  underStrip_mem_standardBall ⟨hy, by norm_num, by norm_num⟩

/-- The core of the upper band is an injective curve. -/
theorem overCore_injective : Function.Injective overCore := fun _ _ h =>
  congrArg Prod.fst (overStrip_injective h)

/-- The core of the lower band is an injective curve. -/
theorem underCore_injective : Function.Injective underCore := fun _ _ h =>
  congrArg Prod.fst (underStrip_injective h)

/-- The cores of the two bands of the standard crossing are disjoint. -/
theorem overCore_ne_underCore (x y : ℝ) : overCore x ≠ underCore y :=
  overStrip_ne_underStrip ⟨by norm_num, by norm_num⟩

/-- The points of a branch of parameter in `[-3, 3]` are points of the cores of the smoothing
in the standard ball. -/
theorem branch_mem {α β : ℝ} (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1) {u : ℝ}
    (hu : u ∈ Icc (-3 : ℝ) 3) : branch α β u ∈ smoothingArcs α ∩ standardBall := by
  have hu' : |u| ≤ 3 := abs_le.2 hu
  refine ⟨⟨KauffmanSphere.smoothingArc_apply_two α β u, ?_⟩, fun k =>
    (KauffmanSphere.abs_smoothingArc_le hα hβ u k).trans
      (KauffmanSphere.abs_add_smoothAbs_le (by norm_num) hu')⟩
  have h1 : branch α β u 1 - α * branch α β u 0 = β * smoothAbs u := by
    rw [branch_apply, KauffmanSphere.smoothingArc_apply_zero,
      KauffmanSphere.smoothingArc_apply_one]
    rcases hα with rfl | rfl <;> ring
  have h2 : branch α β u 1 + α * branch α β u 0 = u := by
    rw [branch_apply, KauffmanSphere.smoothingArc_apply_zero,
      KauffmanSphere.smoothingArc_apply_one]
    rcases hα with rfl | rfl <;> ring
  rw [h1, h2]
  rcases hβ with rfl | rfl <;> simp [abs_of_pos (smoothAbs_pos u)]

/-- A point of the cores of a smoothing in the standard ball is a point of a branch, of
parameter in `[-3, 3]`. -/
theorem exists_eq_branch {α : ℝ} (hα : α = 1 ∨ α = -1) {p : E3}
    (hp : p ∈ smoothingArcs α ∩ standardBall) :
    ∃ β : ℝ, (β = 1 ∨ β = -1) ∧ ∃ u ∈ Icc (-3 : ℝ) 3, p = branch α β u := by
  obtain ⟨⟨hp2, hp⟩, hball⟩ := hp
  obtain ⟨h0, h1, -⟩ := (mem_standardBall_iff p).1 hball
  have hβ : ∃ β : ℝ, (β = 1 ∨ β = -1) ∧ p 1 - α * p 0 = β * smoothAbs (p 1 + α * p 0) := by
    rcases le_total 0 (p 1 - α * p 0) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hp, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← hp, abs_of_nonpos h, neg_neg]⟩
  obtain ⟨β, hβ, hw⟩ := hβ
  refine ⟨β, hβ, p 1 + α * p 0, abs_le.1 ?_, KauffmanSphere.ext3 ?_ ?_ ?_⟩
  · by_cases h : 3 / 2 ≤ |p 1 + α * p 0|
    · rw [smoothAbs_eq_abs_of_le h] at hp
      rcases abs_eq_abs.1 hp with h' | h'
      · have hz : p 0 = 0 := by
          rcases hα with rfl | rfl <;> linarith
        rw [hz, mul_zero, add_zero]
        exact h1
      · have hz : p 1 = 0 := by linarith
        rw [hz, zero_add]
        rcases hα with rfl | rfl
        · rwa [one_mul]
        · rwa [neg_one_mul, abs_neg]
    · linarith [not_le.1 h]
  · rw [branch_apply, KauffmanSphere.smoothingArc_apply_zero, ← hw]
    rcases hα with rfl | rfl <;> ring
  · rw [branch_apply, KauffmanSphere.smoothingArc_apply_one, ← hw]
    ring
  · rw [branch_apply, KauffmanSphere.smoothingArc_apply_two, hp2]

/-- The parameter of a point of a branch is recovered from its coordinates. -/
theorem branch_apply_one_add {α : ℝ} (hα : α = 1 ∨ α = -1) (β u : ℝ) :
    branch α β u 1 + α * branch α β u 0 = u := by
  rw [branch_apply, KauffmanSphere.smoothingArc_apply_zero, KauffmanSphere.smoothingArc_apply_one]
  rcases hα with rfl | rfl <;> ring

/-- A branch of a standard smoothing is an injective curve. -/
theorem branch_injective {α : ℝ} (hα : α = 1 ∨ α = -1) (β : ℝ) :
    Function.Injective (branch α β) := by
  intro u u' h
  rw [← branch_apply_one_add hα β u, ← branch_apply_one_add hα β u', h]

/-- The two branches of a standard smoothing are disjoint. -/
theorem branch_ne {α : ℝ} (hα : α = 1 ∨ α = -1) (u u' : ℝ) : branch α 1 u ≠ branch α (-1) u' := by
  intro h
  have hu : u = u' := by
    rw [← branch_apply_one_add hα 1 u, ← branch_apply_one_add hα (-1) u', h]
  subst hu
  have h1 : branch α 1 u 1 = branch α (-1) u 1 := by rw [h]
  rw [branch_apply, branch_apply, KauffmanSphere.smoothingArc_apply_one,
    KauffmanSphere.smoothingArc_apply_one] at h1
  linarith [smoothAbs_pos u]

/-- The rounded absolute value of `3`. -/
theorem smoothAbs_three : smoothAbs 3 = 3 := by
  rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]

/-- The rounded absolute value of `-3`. -/
theorem smoothAbs_neg_three : smoothAbs (-3) = 3 := by
  rw [smoothAbs_neg, smoothAbs_three]

/-- The hill vanishes at `3`. -/
theorem hill_three : hill 3 = 0 :=
  hill_of_one_le (by rw [abs_of_pos] <;> norm_num)

/-- The hill vanishes at `-3`. -/
theorem hill_neg_three : hill (-3) = 0 :=
  hill_of_one_le (by rw [abs_neg, abs_of_pos] <;> norm_num)

/-- The positive branch of the `0`-smoothing starts at the west port. -/
theorem branch_one_one_neg_three : branch 1 1 (-3) = overCore (-3) := by
  apply KauffmanSphere.ext3
  · simp only [branch_apply, KauffmanSphere.smoothingArc_apply_zero, smoothAbs_neg_three,
      overCore_apply, overStrip_apply_zero]
    norm_num
  · simp [smoothAbs_neg_three]
  · simp [hill_neg_three]

/-- The positive branch of the `0`-smoothing ends at the north port. -/
theorem branch_one_one_three : branch 1 1 3 = underCore 3 := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_three, hill_three]

/-- The negative branch of the `0`-smoothing starts at the south port. -/
theorem branch_one_neg_one_neg_three : branch 1 (-1) (-3) = underCore (-3) := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_neg_three, hill_neg_three]

/-- The negative branch of the `0`-smoothing ends at the east port. -/
theorem branch_one_neg_one_three : branch 1 (-1) 3 = overCore 3 := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_three, hill_three]

/-- The positive branch of the `∞`-smoothing starts at the east port. -/
theorem branch_neg_one_one_neg_three : branch (-1) 1 (-3) = overCore 3 := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_neg_three, hill_three]

/-- The positive branch of the `∞`-smoothing ends at the north port. -/
theorem branch_neg_one_one_three : branch (-1) 1 3 = underCore 3 := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_three, hill_three]

/-- The negative branch of the `∞`-smoothing starts at the south port. -/
theorem branch_neg_one_neg_one_neg_three : branch (-1) (-1) (-3) = underCore (-3) := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_neg_three, hill_neg_three]

/-- The negative branch of the `∞`-smoothing ends at the west port. -/
theorem branch_neg_one_neg_one_three : branch (-1) (-1) 3 = overCore (-3) := by
  apply KauffmanSphere.ext3 <;> simp [smoothAbs_three, hill_neg_three]

end Skein.Homotopy
