/-
Two strands, the second dipping towards the first and across it.
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# Two strands whose pictures cross twice

The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 16/3 sin² u · s (1 - s), s (1 - s), s)` form a tangle
for every `u`: the second strand passes behind the first. For `u = 0` both are vertical and
their pictures in the `(x, z)`-plane are disjoint; when `sin² u = 3/4` the pictures touch at
`(1, 1/2)`; for `u = π/2` they cross at `(1, 1/4)` and at `(1, 3/4)`. The family is a second
Reidemeister move.

## Main definitions

* `Tangle.dippedStrands u`: the two strands.
* `Tangle.dippedTangle u`: their tangle.

## Main statements

* `Tangle.dippedTangle_picture_eq_iff`: the points of the two strands over one point of the
  plane.
* `Tangle.deriv_dippedTangle_arc`: the velocity of the strands.
* `Tangle.fixedEndIsotopic_dippedTangle`: the tangles of the family are isotopic with fixed end
  points.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-- The strands `s ↦ (1, 0, s)` and `s ↦ (2 - 16/3 sin² u · s (1 - s), s (1 - s), s)`. The
second strand dips towards the first by at most `4/3`, behind it. -/
def dippedStrands (u : ℝ) : Strands 2 where
  perm := 1
  x k s := (k : ℕ) + 1 - 16 / 3 * Real.sin u ^ 2 * (k : ℕ) * (s * (1 - s))
  y k s := (k : ℕ) * (s * (1 - s))
  z s := s
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp
  x_one k := by simp
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hu : Real.sin u ^ 2 * (s * (1 - s)) ≤ 1 / 4 := by
      nlinarith [Real.sin_sq_le_one u, sq_nonneg (Real.sin u)]
    have hu' : 0 ≤ Real.sin u ^ 2 * (s * (1 - s)) := by positivity
    refine ⟨?_, ?_, h0, h1⟩
    · fin_cases k <;> constructor <;> norm_num <;> linarith
    · fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), rfl⟩
    linear_combination hx + 16 / 3 * Real.sin u ^ 2 * hy

/-- The tangle of the dipped strands, on the skeleton of two arcs from the bottom to the top. -/
def dippedTangle (u : ℝ) : Tangle (TangleSkeleton.permStrands (1 : Equiv.Perm (Fin 2))) :=
  (dippedStrands u).toTangle

/-- The tangles of the dipped strands lie in one box and have the same end points. -/
theorem dippedTangle_box (u u' : ℝ) :
    (dippedTangle u).width = (dippedTangle u').width ∧
      (dippedTangle u).height = (dippedTangle u').height ∧
      (dippedTangle u).topX = (dippedTangle u').topX ∧
      (dippedTangle u).bottomX = (dippedTangle u').bottomX := by
  have key : ∀ S : Strands 2, S.toTangle.width = ((2 : ℕ) : ℝ) + 1 ∧ S.toTangle.height = 1 ∧
      (∀ k, S.toTangle.topX k = ((k : ℕ) : ℝ) + 1) ∧
      ∀ k, S.toTangle.bottomX k = ((k : ℕ) : ℝ) + 1 := fun S =>
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := key (dippedStrands u)
  obtain ⟨b1, b2, b3, b4⟩ := key (dippedStrands u')
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, funext fun k => (a3 k).trans (b3 k).symm,
    funext fun k => (a4 k).trans (b4 k).symm⟩

/-- A point of the skeleton of the dipped strands lies on an arc. -/
theorem dippedTangle_exists_eq_inr
    (p : (TangleSkeleton.permStrands (1 : Equiv.Perm (Fin 2))).Point) :
    ∃ (k : Fin 2) (s : unitInterval), p = .inr (k, s) := by
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · exact ⟨k, s, rfl⟩

/-- The arcs of the dipped strands depend smoothly on the point and on the parameter, which
runs from `u` to `u'`. -/
theorem contDiff_dippedTangle_arc (u u' : ℝ) (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (dippedTangle (u + p.1 * (u' - u))).arc k p.2 := by
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    (!₂[(k : ℕ) + 1 - 16 / 3 * Real.sin (u + p.1 * (u' - u)) ^ 2 * (k : ℕ) * (p.2 * (1 - p.2)),
      (k : ℕ) * (p.2 * (1 - p.2)), p.2] : EuclideanSpace ℝ (Fin 3))
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- The tangles of the dipped strands are isotopic with fixed end points: the family over the
parameters between `u` and `u'` joins them. -/
theorem fixedEndIsotopic_dippedTangle (u u' : ℝ) :
    (dippedTangle u).FixedEndIsotopic (dippedTangle u') := by
  refine ⟨fun v => dippedTangle (u + v * (u' - u)), ?_, ?_, fun v => dippedTangle_box _ _,
    fun i => i.elim0, contDiff_dippedTangle_arc u u'⟩
  · show dippedTangle (u + 0 * (u' - u)) = dippedTangle u
    rw [zero_mul, add_zero]
  · show dippedTangle (u + 1 * (u' - u)) = dippedTangle u'
    rw [one_mul, add_sub_cancel]

/-- The velocity of the dipped strands. -/
theorem deriv_dippedTangle_arc (u : ℝ) (k : Fin 2) (s : ℝ) :
    deriv ((dippedTangle u).arc k) s =
      !₂[-(16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * (1 - 2 * s)),
        ((k : ℕ) : ℝ) * (1 - 2 * s), 1] := by
  have e : deriv ((dippedTangle u).arc k) s = !₂[deriv ((dippedStrands u).x k) s,
      deriv ((dippedStrands u).y k) s, deriv (dippedStrands u).z s] :=
    (dippedStrands u).deriv_toTangle_arc k s
  rw [e, show deriv ((dippedStrands u).x k) s =
        -(16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ) * (1 - 2 * s)) from
      (((hasDerivAt_mul_one_sub s).const_mul (16 / 3 * Real.sin u ^ 2 * ((k : ℕ) : ℝ))).const_sub
        (((k : ℕ) : ℝ) + 1)).deriv,
    show deriv ((dippedStrands u).y k) s = ((k : ℕ) : ℝ) * (1 - 2 * s) from
      ((hasDerivAt_mul_one_sub s).const_mul ((k : ℕ) : ℝ)).deriv,
    show deriv (dippedStrands u).z s = 1 from (hasDerivAt_id' s).deriv]

/-- Two points of the dipped strands lie over one point of the `(x, z)`-plane exactly when they
have one parameter `s` and are equal or `16/3 sin² u · s (1 - s) = 1`. -/
theorem dippedTangle_picture_eq_iff (u : ℝ) (k l : Fin 2) (s t : unitInterval) :
    (dippedTangle u).toFun (.inr (k, s)) 0 = (dippedTangle u).toFun (.inr (l, t)) 0 ∧
        (dippedTangle u).toFun (.inr (k, s)) 2 = (dippedTangle u).toFun (.inr (l, t)) 2 ↔
      s = t ∧ (k = l ∨ 16 / 3 * Real.sin u ^ 2 * ((s : ℝ) * (1 - s)) = 1) := by
  constructor
  · rintro ⟨hx, hz⟩
    obtain rfl : s = t := Subtype.ext hz
    refine ⟨rfl, ?_⟩
    have hx' : ((k : ℕ) : ℝ) + 1 - 16 / 3 * Real.sin u ^ 2 * (k : ℕ) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 - 16 / 3 * Real.sin u ^ 2 * (l : ℕ) * ((s : ℝ) * (1 - s)) := hx
    have h0 : (((k : ℕ) : ℝ) - (l : ℕ)) *
        (1 - 16 / 3 * Real.sin u ^ 2 * ((s : ℝ) * (1 - s))) = 0 := by
      linear_combination hx'
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h)))
    · exact .inr (by linarith)
  · rintro ⟨rfl, rfl | h⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      show ((k : ℕ) : ℝ) + 1 - 16 / 3 * Real.sin u ^ 2 * (k : ℕ) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 - 16 / 3 * Real.sin u ^ 2 * (l : ℕ) * ((s : ℝ) * (1 - s))
      linear_combination (((l : ℕ) : ℝ) - (k : ℕ)) * h

end Tangle
