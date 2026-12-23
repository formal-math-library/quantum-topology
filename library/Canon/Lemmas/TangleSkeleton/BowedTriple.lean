/-
Three strands, the middle one bowed past the crossing of the other two.
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# Three strands on the two sides of a triple point

The strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2 + 3/2 sin u · s (1 - s), 0, s)` and
`s ↦ (3 - 2 s, - s (1 - s), s)` form a tangle for every `u`. The pictures of the first and of the
third strand cross at `(2, 1/2)`; the picture of the middle strand passes through this point
when `sin u = 0`, to the right of it when `sin u > 0` and to the left when `sin u < 0`. The
family is a third Reidemeister move: for `u = π/2` the first strand meets the third and then
the second, for `u = -π/2` the second and then the third.

## Main definitions

* `Tangle.bowedTriple u`: the three strands.
* `Tangle.bowedTripleTangle u`: their tangle.

## Main statements

* `Tangle.bowedTripleTangle_picture_eq_iff`: the points of the strands over one point of the
  plane.
* `Tangle.deriv_bowedTripleTangle_arc`: the velocity of the strands.
* `Tangle.bowedTripleTangle_transverse`: the pictures of two of the strands are nowhere
  tangent.
* `Tangle.fixedEndIsotopic_bowedTripleTangle`: the tangles of the family are isotopic with
  fixed end points.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-- The strands `s ↦ (1 + 2 s, s (1 - s), s)`, `s ↦ (2 + 3/2 sin u · s (1 - s), 0, s)` and
`s ↦ (3 - 2 s, - s (1 - s), s)`: the first passes in front of the middle one and the third
behind it. -/
def bowedTriple (u : ℝ) : Strands 3 where
  perm := Fin.revPerm
  x k s := (k : ℕ) + 1 + 2 * (1 - (k : ℕ)) * s +
    3 / 2 * Real.sin u * ((k : ℕ) * (2 - (k : ℕ))) * (s * (1 - s))
  y k s := (1 - (k : ℕ)) * (s * (1 - s))
  z s := s
  contDiff_x _ := by fun_prop
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp
  x_one k := by
    fin_cases k <;> simp [Fin.revPerm] <;> norm_num
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem k s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hb1 : Real.sin u * (s * (1 - s)) ≤ 1 / 4 := by
      nlinarith [Real.sin_le_one u, Real.neg_one_le_sin u]
    have hb2 : -(1 / 4) ≤ Real.sin u * (s * (1 - s)) := by
      nlinarith [Real.sin_le_one u, Real.neg_one_le_sin u]
    refine ⟨?_, ?_, h0, h1⟩
    · fin_cases k <;> constructor <;> norm_num <;> linarith
    · fin_cases k <;> constructor <;> norm_num <;> linarith
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ hx hy hz := by
    obtain rfl : s = t := hz
    refine ⟨Fin.ext (Nat.cast_injective (R := ℝ) ?_), rfl⟩
    linear_combination (1 - 2 * s) * hx -
      (4 - 3 / 2 * Real.sin u * (2 - (k : ℕ) - (l : ℕ)) * (1 - 2 * s)) * hy

/-- The tangle of the three strands, on the skeleton of three arcs from the bottom to the top
that reverse their order. -/
def bowedTripleTangle (u : ℝ) :
    Tangle (TangleSkeleton.permStrands (Fin.revPerm : Equiv.Perm (Fin 3))) :=
  (bowedTriple u).toTangle

/-- The tangles of the three strands lie in one box and have the same end points. -/
theorem bowedTripleTangle_box (u u' : ℝ) :
    (bowedTripleTangle u).width = (bowedTripleTangle u').width ∧
      (bowedTripleTangle u).height = (bowedTripleTangle u').height ∧
      (bowedTripleTangle u).topX = (bowedTripleTangle u').topX ∧
      (bowedTripleTangle u).bottomX = (bowedTripleTangle u').bottomX := by
  have key : ∀ S : Strands 3, S.toTangle.width = ((3 : ℕ) : ℝ) + 1 ∧ S.toTangle.height = 1 ∧
      (∀ k, S.toTangle.topX k = ((k : ℕ) : ℝ) + 1) ∧
      ∀ k, S.toTangle.bottomX k = ((k : ℕ) : ℝ) + 1 := fun S =>
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := key (bowedTriple u)
  obtain ⟨b1, b2, b3, b4⟩ := key (bowedTriple u')
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, funext fun k => (a3 k).trans (b3 k).symm,
    funext fun k => (a4 k).trans (b4 k).symm⟩

/-- A point of the skeleton of the three strands lies on an arc. -/
theorem bowedTripleTangle_exists_eq_inr
    (p : (TangleSkeleton.permStrands (Fin.revPerm : Equiv.Perm (Fin 3))).Point) :
    ∃ (k : Fin 3) (s : unitInterval), p = .inr (k, s) := by
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · exact ⟨k, s, rfl⟩

/-- The arcs of the three strands depend smoothly on the point and on the parameter, which
runs from `u` to `u'`. -/
theorem contDiff_bowedTripleTangle_arc (u u' : ℝ) (k : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (bowedTripleTangle (u + p.1 * (u' - u))).arc k p.2 := by
  show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    (!₂[(k : ℕ) + 1 + 2 * (1 - (k : ℕ)) * p.2 +
        3 / 2 * Real.sin (u + p.1 * (u' - u)) * ((k : ℕ) * (2 - (k : ℕ))) * (p.2 * (1 - p.2)),
      (1 - (k : ℕ)) * (p.2 * (1 - p.2)), p.2] : EuclideanSpace ℝ (Fin 3))
  exact contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- The tangles of the three strands are isotopic with fixed end points: the family over the
parameters between `u` and `u'` joins them. -/
theorem fixedEndIsotopic_bowedTripleTangle (u u' : ℝ) :
    (bowedTripleTangle u).FixedEndIsotopic (bowedTripleTangle u') := by
  refine ⟨fun v => bowedTripleTangle (u + v * (u' - u)), ?_, ?_,
    fun v => bowedTripleTangle_box _ _, fun i => i.elim0, contDiff_bowedTripleTangle_arc u u'⟩
  · show bowedTripleTangle (u + 0 * (u' - u)) = bowedTripleTangle u
    rw [zero_mul, add_zero]
  · show bowedTripleTangle (u + 1 * (u' - u)) = bowedTripleTangle u'
    rw [one_mul, add_sub_cancel]

/-- The velocity of the three strands. -/
theorem deriv_bowedTripleTangle_arc (u : ℝ) (k : Fin 3) (s : ℝ) :
    deriv ((bowedTripleTangle u).arc k) s =
      !₂[2 * (1 - ((k : ℕ) : ℝ)) +
          3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * (1 - 2 * s),
        (1 - ((k : ℕ) : ℝ)) * (1 - 2 * s), 1] := by
  have e : deriv ((bowedTripleTangle u).arc k) s = !₂[deriv ((bowedTriple u).x k) s,
      deriv ((bowedTriple u).y k) s, deriv (bowedTriple u).z s] :=
    (bowedTriple u).deriv_toTangle_arc k s
  rw [e, show deriv ((bowedTriple u).x k) s = 2 * (1 - ((k : ℕ) : ℝ)) +
        3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * (1 - 2 * s) from
      ((((hasDerivAt_id' s).const_mul (2 * (1 - ((k : ℕ) : ℝ)))).const_add
        (((k : ℕ) : ℝ) + 1)).add ((hasDerivAt_mul_one_sub s).const_mul
          (3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ)))))).deriv.trans (by ring),
    show deriv ((bowedTriple u).y k) s = (1 - ((k : ℕ) : ℝ)) * (1 - 2 * s) from
      ((hasDerivAt_mul_one_sub s).const_mul (1 - ((k : ℕ) : ℝ))).deriv,
    show deriv (bowedTriple u).z s = 1 from (hasDerivAt_id' s).deriv]

/-- Two points of the three strands lie over one point of the `(x, z)`-plane exactly when they
have one parameter `s` and are equal or lie on the strands `k ≠ l` with
`1 - 2 s + 3/2 sin u · (2 - k - l) · s (1 - s) = 0`. -/
theorem bowedTripleTangle_picture_eq_iff (u : ℝ) (k l : Fin 3) (s t : unitInterval) :
    (bowedTripleTangle u).toFun (.inr (k, s)) 0 = (bowedTripleTangle u).toFun (.inr (l, t)) 0 ∧
        (bowedTripleTangle u).toFun (.inr (k, s)) 2 =
          (bowedTripleTangle u).toFun (.inr (l, t)) 2 ↔
      s = t ∧ (k = l ∨ 1 - 2 * (s : ℝ) +
        3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) = 0) := by
  constructor
  · rintro ⟨hx, hz⟩
    obtain rfl : s = t := Subtype.ext hz
    refine ⟨rfl, ?_⟩
    have hx' : ((k : ℕ) : ℝ) + 1 + 2 * (1 - (k : ℕ)) * (s : ℝ) +
        3 / 2 * Real.sin u * ((k : ℕ) * (2 - (k : ℕ))) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 + 2 * (1 - (l : ℕ)) * (s : ℝ) +
          3 / 2 * Real.sin u * ((l : ℕ) * (2 - (l : ℕ))) * ((s : ℝ) * (1 - s)) := hx
    have h0 : (((k : ℕ) : ℝ) - (l : ℕ)) * (1 - 2 * (s : ℝ) +
        3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s))) = 0 := by
      linear_combination hx'
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h)))
    · exact .inr h
  · rintro ⟨rfl, rfl | h⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      show ((k : ℕ) : ℝ) + 1 + 2 * (1 - (k : ℕ)) * (s : ℝ) +
        3 / 2 * Real.sin u * ((k : ℕ) * (2 - (k : ℕ))) * ((s : ℝ) * (1 - s)) =
        ((l : ℕ) : ℝ) + 1 + 2 * (1 - (l : ℕ)) * (s : ℝ) +
          3 / 2 * Real.sin u * ((l : ℕ) * (2 - (l : ℕ))) * ((s : ℝ) * (1 - s))
      linear_combination (((k : ℕ) : ℝ) - (l : ℕ)) * h

/-- The pictures of two of the three strands are nowhere tangent to each other, for every
`u`. -/
theorem bowedTripleTangle_transverse (u : ℝ) {k l : Fin 3} (hkl : k ≠ l) (s : unitInterval)
    (h : 1 - 2 * (s : ℝ) +
      3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * ((s : ℝ) * (1 - s)) = 0) :
    deriv ((bowedTripleTangle u).arc k) s 0 * deriv ((bowedTripleTangle u).arc l) s 2 -
      deriv ((bowedTripleTangle u).arc k) s 2 * deriv ((bowedTripleTangle u).arc l) s 0 ≠ 0 := by
  rw [deriv_bowedTripleTangle_arc, deriv_bowedTripleTangle_arc]
  show (2 * (1 - ((k : ℕ) : ℝ)) +
      3 / 2 * Real.sin u * (((k : ℕ) : ℝ) * (2 - ((k : ℕ) : ℝ))) * (1 - 2 * (s : ℝ))) * 1 -
    1 * (2 * (1 - ((l : ℕ) : ℝ)) +
      3 / 2 * Real.sin u * (((l : ℕ) : ℝ) * (2 - ((l : ℕ) : ℝ))) * (1 - 2 * (s : ℝ))) ≠ 0
  have hkl' : ((k : ℕ) : ℝ) - (l : ℕ) ≠ 0 := fun e =>
    hkl (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 e)))
  have hq : 0 ≤ (s : ℝ) * (1 - s) := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  intro e
  have e' : (((k : ℕ) : ℝ) - (l : ℕ)) * (-2 + 3 / 2 * Real.sin u *
      (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (1 - 2 * (s : ℝ))) = 0 := by
    linear_combination e
  have e'' := (mul_eq_zero.1 e').resolve_left hkl'
  nlinarith [sq_nonneg (3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))),
    mul_nonneg (sq_nonneg (3 / 2 * Real.sin u * (2 - ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)))) hq]

end Tangle
