/-
Two arcs of the half-plane that end at one marked point: the two orders of stacking them give
different elements of the skein module of the marked surface.
-/
import Canon.Lemmas.Skein.HalfPlaneGraphArcs
import Canon.Lemmas.Skein.ArcPairing

/-!
# The two stacks of two arcs ending at one marked point are different

Let the near arc and the far arc be the two arcs of the closed half-plane of
`Skein.HalfPlaneCrossing.nearArc` and `Skein.HalfPlaneCrossing.farArc`: the first joins the
boundary points `(0, -8)` and `(0, 9)`, the second joins `(0, -10)` and `(0, 9)`, and they meet
only in their common end point `(0, 9)`.  When the marked points lie on the boundary line and
their second coordinates take countably many values, the near arc stacked above the far arc and
the far arc stacked above the near arc have different classes in the skein module of the marked
half-plane, over every nontrivial ring where `3 = 0`, at `q = -1`: the pairing functional
`Skein.MullerSkein.pairingFunctional` takes the values `1` and `-1` on them.

## Main statements

* `Skein.HalfPlaneCrossing.connectedComponentIn_pt_eq_singleton`: a marked point is isolated.
* `Skein.HalfPlaneCrossing.mk_stack_nearArc_farArc_ne`: the two stacks have different classes.
* `Skein.HalfPlaneCrossing.mk_stack_farArc_nearArc_ne_mk_zeroTangle`: the far arc stacked above
  the near arc is not the `0`-smoothing of the crossing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand

variable {Z : Set (EuclideanHalfSpace 2)}

/-- A point of a set of boundary points of the half-plane whose second coordinates take countably
many values is a connected component of this set. -/
theorem connectedComponentIn_pt_eq_singleton
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    (hZ0 : ∀ y ∈ Z, y.val 0 = 0) {y : ℝ} (hy : pt 0 y ∈ Z) :
    connectedComponentIn Z (pt 0 y) = {pt 0 y} := by
  ext x
  constructor
  · intro hx
    have h1 := val_one_eq_of_mem_connectedComponentIn hZc hx
    rw [pt_val_one] at h1
    rw [mem_singleton_iff, eq_pt x, hZ0 x (connectedComponentIn_subset Z _ hx), h1]
  · intro hx
    rw [mem_singleton_iff.1 hx]
    exact mem_connectedComponentIn hy

variable (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

/-- **The two stacks of two arcs ending at one marked point are different.**  In the skein module
of the half-plane with marked points `Z` on its boundary line, among them `(0, -10)`, `(0, -8)`
and `(0, 9)`, over a nontrivial ring where `3 = 0`, at `q = -1`: the class of the near arc, from
`(0, -8)` to `(0, 9)`, stacked above the far arc, from `(0, -10)` to `(0, 9)`, is different from
the class of the far arc stacked above the near arc. -/
theorem mk_stack_nearArc_farArc_ne
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    (hZ0 : ∀ y ∈ Z, y.val 0 = 0) (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ} (hq : (q : R) = -1) (h3 : (3 : R) = 0) :
    MullerSkein.mk o Z R q ((nearArc hZ).stack (farArc hZ)) ≠
      MullerSkein.mk o Z R q ((farArc hZ).stack (nearArc hZ)) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hne : ∀ {y y' : ℝ}, y ≠ y' → pt 0 y ≠ pt 0 y' := by
    intro y y' hyy h
    have := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
    simp only [pt_val_one] at this
    exact hyy this
  have ha0 : (ribbonBand (fun w => Real.exp (-smoothAbs w)) (fun w => w) (fun w => smoothAbs w)
      (-8) 9 (0, 0)).1 = pt 0 (-8) :=
    curve_zero (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-8) 9
  have ha1 : (ribbonBand (fun w => Real.exp (-smoothAbs w)) (fun w => w) (fun w => smoothAbs w)
      (-8) 9 (1, 0)).1 = pt 0 9 :=
    curve_one (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-8) 9
  have hb0 : (ribbonBand (fun w => Real.exp (smoothAbs w)) (fun w => w) (fun w => -smoothAbs w)
      (-10) 9 (0, 0)).1 = pt 0 (-10) :=
    curve_zero (fun w => Real.exp (smoothAbs w)) (fun w => w) (-10) 9
  have hb1 : (ribbonBand (fun w => Real.exp (smoothAbs w)) (fun w => w) (fun w => -smoothAbs w)
      (-10) 9 (1, 0)).1 = pt 0 9 :=
    curve_one (fun w => Real.exp (smoothAbs w)) (fun w => w) (-10) 9
  exact MullerSkein.mk_stack_ne_mk_stack_swap o
    (isTangleParam_graphRibbon (X := fun w => Real.exp (-smoothAbs w))
      (H := fun w => smoothAbs w) (p := -8) (q := 9)
      (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
      contDiff_smoothAbs (by norm_num) half_lt_abs_near ⟨hZ.1, hZ.2.1⟩) rfl
    (isTangleParam_graphRibbon (X := fun w => Real.exp (smoothAbs w))
      (H := fun w => -smoothAbs w) (p := -10) (q := 9)
      (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
      contDiff_smoothAbs.neg (by norm_num) half_lt_abs_far ⟨hZ.2.2.1, hZ.2.2.2⟩) rfl
    ha0 ha1 hb0 hb1
    (connectedComponentIn_pt_eq_singleton hZc hZ0 hZ.1)
    (connectedComponentIn_pt_eq_singleton hZc hZ0 hZ.2.2.1)
    (connectedComponentIn_pt_eq_singleton hZc hZ0 hZ.2.1)
    (hne (by norm_num)) (hne (by norm_num)) (hne (by norm_num)) hq h3

/-- The far arc stacked above the near arc is not the `0`-smoothing of the crossing, which is the
near arc stacked above the far arc: their classes in the skein module of the marked half-plane
are different, over a nontrivial ring where `3 = 0`, at `q = -1`. -/
theorem mk_stack_farArc_nearArc_ne_mk_zeroTangle
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    (hZ0 : ∀ y ∈ Z, y.val 0 = 0) (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    {R : Type*} [CommRing R] [Nontrivial R] {q : Rˣ} (hq : (q : R) = -1) (h3 : (3 : R) = 0) :
    MullerSkein.mk o Z R q ((farArc hZ).stack (nearArc hZ)) ≠
      MullerSkein.mk o Z R q (zeroTangle le_rfl half_lt_abs_nine_sub_ten hZ () () () ()) := by
  intro h
  refine mk_stack_nearArc_farArc_ne hZ hZc hZ0 o hq h3 ?_
  rw [h]
  unfold MullerSkein.mk
  rw [Quot.sound (stack_nearArc_farArc_isotopic hZ)]

end Skein.HalfPlaneCrossing
