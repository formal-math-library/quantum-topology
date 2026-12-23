/-
A vertical strand lifted out of the plane of the picture.
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# A strand lifted out of the plane of the picture

The strands `s ↦ (1, sin c · s (1 - s), s)` form a tangle for every `c`. Their pictures in the
`(x, z)`-plane are one vertical segment; the strand lies in the plane of the picture exactly
when `sin c = 0`.

## Main definitions

* `Tangle.liftedStrand c`: the strand.
* `Tangle.liftedStrandTangle c`: its tangle.

## Main statements

* `Tangle.liftedStrandTangle_picture`: the coordinates `x` and `z` of the points of the strand.
* `Tangle.liftedStrandTangle_apply_one`: their coordinate `y`.
* `Tangle.deriv_liftedStrandTangle_arc`: the velocity of the strand.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Tangle

/-- The strand `s ↦ (1, sin c · s (1 - s), s)`. -/
def liftedStrand (c : ℝ) : Strands 1 where
  perm := 1
  x _ _ := 1
  y _ s := Real.sin c * (s * (1 - s))
  z s := s
  contDiff_x _ := contDiff_const
  contDiff_y _ := by fun_prop
  contDiff_z := contDiff_id
  x_zero k := by simp [Fin.val_eq_zero]
  x_one k := by simp [Fin.val_eq_zero]
  y_zero _ := by simp
  y_one _ := by simp
  z_zero := rfl
  z_one := rfl
  mem _ s hs := by
    obtain ⟨h0, h1⟩ := hs
    have hq : 0 < s * (1 - s) := mul_pos h0 (sub_pos.2 h1)
    have hq' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, h0, h1⟩
    · nlinarith [Real.neg_one_le_sin c, Real.sin_le_one c]
    · nlinarith [Real.neg_one_le_sin c, Real.sin_le_one c]
  regular _ s _ := Or.inr (Or.inr (by simp))
  injective k l s _ t _ _ _ hz := ⟨Subsingleton.elim k l, hz⟩

/-- The tangle of the strand, on the skeleton of one arc from the bottom to the top. -/
def liftedStrandTangle (c : ℝ) : Tangle (TangleSkeleton.permStrands (1 : Equiv.Perm (Fin 1))) :=
  (liftedStrand c).toTangle

/-- The tangles of the strand lie in boxes of the height `1`. -/
theorem liftedStrandTangle_height (c : ℝ) : (liftedStrandTangle c).height = 1 :=
  rfl

/-- A point of the skeleton of the strand lies on the arc. -/
theorem liftedStrandTangle_exists_eq_inr
    (p : (TangleSkeleton.permStrands (1 : Equiv.Perm (Fin 1))).Point) :
    ∃ (k : Fin 1) (s : unitInterval), p = .inr (k, s) := by
  rcases p with ⟨i, _⟩ | ⟨k, s⟩
  · exact i.elim0
  · exact ⟨k, s, rfl⟩

/-- The coordinates `x` and `z` of the points of the strand: its picture is the vertical
segment over `x = 1`, for every `c`. -/
theorem liftedStrandTangle_picture (c : ℝ) (k : Fin 1) (s : unitInterval) :
    (liftedStrandTangle c).toFun (.inr (k, s)) 0 = 1 ∧
      (liftedStrandTangle c).toFun (.inr (k, s)) 2 = s :=
  ⟨rfl, rfl⟩

/-- The coordinate `y` of the points of the strand. -/
theorem liftedStrandTangle_apply_one (c : ℝ) (k : Fin 1) (s : unitInterval) :
    (liftedStrandTangle c).toFun (.inr (k, s)) 1 = Real.sin c * ((s : ℝ) * (1 - s)) :=
  rfl

/-- The velocity of the strand. -/
theorem deriv_liftedStrandTangle_arc (c : ℝ) (k : Fin 1) (s : ℝ) :
    deriv ((liftedStrandTangle c).arc k) s = !₂[0, Real.sin c * (1 - 2 * s), 1] := by
  have e : deriv ((liftedStrandTangle c).arc k) s = !₂[deriv ((liftedStrand c).x k) s,
      deriv ((liftedStrand c).y k) s, deriv (liftedStrand c).z s] :=
    (liftedStrand c).deriv_toTangle_arc k s
  rw [e, show deriv ((liftedStrand c).x k) s = 0 from (hasDerivAt_const s (1 : ℝ)).deriv,
    show deriv ((liftedStrand c).y k) s = Real.sin c * (1 - 2 * s) from
      ((hasDerivAt_mul_one_sub s).const_mul (Real.sin c)).deriv,
    show deriv (liftedStrand c).z s = 1 from (hasDerivAt_id' s).deriv]

end Tangle
