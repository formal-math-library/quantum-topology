/-
The link of a linear subspace as a deformation retract.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.Direction

/-!
# The link of `ℝ^d` is a deformation retract

The link of `ℝ^d` in `ℝ^n` is a strong deformation retract of the part of `ℝ^n` off `ℝ^d`.  A point
moves on a straight line to its direction from `ℝ^d`.

## Main definitions and results

* `FurtherTheory.LinkManifold.linkIncl`: the inclusion of the link.
* `FurtherTheory.LinkManifold.linkRetraction`: the deformation, with the values
  `linkRetraction_zero`, `linkRetraction_one` and `linkRetraction_linkIncl`.
-/

open ChainFactorization SliceExtension
open scoped unitInterval

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

/-- The link of `ℝ^d` lies off `ℝ^d`. -/
def linkIncl (d n : ℕ) : C(Link d n, {x : Fin n → ℝ // rest d n x ≠ 0}) :=
  ⟨fun v => ⟨v.1, Collar.normalSphere_ne_zero (mem_normalSphere_iff.2 v.2)⟩,
    continuous_subtype_val.subtype_mk _⟩

@[simp]
theorem direction_linkIncl (v : Link d n) : direction d n (linkIncl d n v) = v :=
  direction_link v _

theorem rest_linkRetraction_ne_zero (s : I) {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    rest d n ((1 - s : ℝ) • x + (s : ℝ) • Collar.direction d x) ≠ 0 := by
  have h : 0 < (1 - s : ℝ) + s * Real.exp (-Collar.logRadius d x) := by
    rcases (unitInterval.le_one s).eq_or_lt with h | h
    · rw [h, sub_self, zero_add, one_mul]
      exact Real.exp_pos _
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
        (mul_nonneg (unitInterval.nonneg s) (Real.exp_pos _).le)
  rw [map_add, map_smul, map_smul, Collar.rest_direction, Collar.direction, smul_smul, ← add_smul]
  exact smul_ne_zero h.ne' hx

/-- Every point off `ℝ^d` moves on a straight line to its direction from `ℝ^d`. -/
def linkRetraction (d n : ℕ) :
    C(I × {x : Fin n → ℝ // rest d n x ≠ 0}, {x : Fin n → ℝ // rest d n x ≠ 0}) :=
  ⟨fun p => ⟨(1 - p.1 : ℝ) • p.2.1 + (p.1 : ℝ) • (direction d n p.2).1,
    rest_linkRetraction_ne_zero p.1 p.2.2⟩, by
      have h : Continuous fun p : I × {x : Fin n → ℝ // rest d n x ≠ 0} => (direction d n p.2).1 :=
        continuous_subtype_val.comp ((direction d n).continuous.comp continuous_snd)
      exact Continuous.subtype_mk (by fun_prop) _⟩

@[simp]
theorem linkRetraction_zero (x : {x : Fin n → ℝ // rest d n x ≠ 0}) :
    linkRetraction d n (0, x) = x :=
  Subtype.ext (by simp [linkRetraction])

@[simp]
theorem linkRetraction_one (x : {x : Fin n → ℝ // rest d n x ≠ 0}) :
    linkRetraction d n (1, x) = linkIncl d n (direction d n x) :=
  Subtype.ext <| by
    change (1 - (1 : I) : ℝ) • x.1 + ((1 : I) : ℝ) • (direction d n x).1 = (direction d n x).1
    simp

/-- The points of the link do not move. -/
@[simp]
theorem linkRetraction_linkIncl (s : I) (v : Link d n) :
    linkRetraction d n (s, linkIncl d n v) = linkIncl d n v :=
  Subtype.ext <| by
    change (1 - s : ℝ) • v.1 + (s : ℝ) • (direction d n (linkIncl d n v)).1 = v.1
    rw [direction_linkIncl, ← add_smul, sub_add_cancel, one_smul]

end FurtherTheory.LinkManifold
