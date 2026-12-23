/-
Twists of the plane do not change the winding number of a loop about a point.
-/
import Canon.Lemmas.Topology.CircleWinding
import Canon.Lemmas.Topology.DiscTwist

/-!
# Twists and winding numbers

A twist of the plane (`DiscTwist.rotate`) is joined to the identity by the twists with the same
centre and radius and a smaller angle.  Along this family the difference of the images of a loop
and of a point off the loop never vanishes, so its direction has a constant degree: a twist does
not change the winding number of a loop about a point.

## Main results

* `DiscTwist.rotate_sub_rotate_ne_zero`: a twist maps different points to different points.
* `DiscTwist.degree_direction_rotate_sub`: the direction of `rotate c ρ a (g u) - rotate c ρ a p`
  has the same degree as the direction of `g u - p`, for a loop `g` that avoids the point `p`.
-/

open unitInterval

namespace DiscTwist

/-- A twist maps different points to different points. -/
theorem rotate_sub_rotate_ne_zero (c : ℂ) (ρ a : ℝ) {z p : ℂ} (h : z ≠ p) :
    rotate c ρ a z - rotate c ρ a p ≠ 0 := by
  intro h0
  apply h
  have h' := congrArg (rotate c ρ (-a)) (sub_eq_zero.1 h0)
  rwa [rotate_rotate, rotate_rotate, neg_add_cancel, rotate_zero, rotate_zero] at h'

/-- A twist does not change the winding number of a loop about a point: for a loop `g` that
avoids the point `p`, the direction of the difference of the images of `g u` and of `p` under a
twist has the same degree as the direction of `g u - p`. -/
theorem degree_direction_rotate_sub (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (a : ℝ) {g : Circle → ℂ}
    (hg : Continuous g) {p : ℂ} (hp : ∀ u, g u ≠ p)
    (h0 : ∀ u, rotate c ρ a (g u) - rotate c ρ a p ≠ 0) :
    Circle.degree ⟨fun u => Circle.direction (rotate c ρ a (g u) - rotate c ρ a p) (h0 u),
        Circle.continuous_direction (((continuous_rotate c ρ a).comp hg).sub continuous_const)
          h0⟩ =
      Circle.degree ⟨fun u => Circle.direction (g u - p) (sub_ne_zero.2 (hp u)),
        Circle.continuous_direction (hg.sub continuous_const) fun u => sub_ne_zero.2 (hp u)⟩ := by
  have hG : Continuous fun q : I × Circle =>
      rotate c ρ ((q.1 : ℝ) * a) (g q.2) - rotate c ρ ((q.1 : ℝ) * a) p := by
    refine (continuous_rotate_comp c continuous_const ?_ (hg.comp continuous_snd)
      fun _ => hρ).sub (continuous_rotate_comp c continuous_const ?_ continuous_const fun _ => hρ)
    all_goals fun_prop
  have hG0 : ∀ q : I × Circle,
      rotate c ρ ((q.1 : ℝ) * a) (g q.2) - rotate c ρ ((q.1 : ℝ) * a) p ≠ 0 := fun q =>
    rotate_sub_rotate_ne_zero c ρ _ (hp q.2)
  have key : ∀ (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0), z = w →
      Circle.direction z hz = Circle.direction w hw := by
    intro z w hz hw h
    subst h
    rfl
  symm
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => Circle.direction _ (hG0 q),
    Circle.continuous_direction hG hG0⟩, fun u => ?_, fun u => ?_⟩⟩
  · show Circle.direction _ (hG0 (0, u)) = Circle.direction (g u - p) (sub_ne_zero.2 (hp u))
    exact key _ _ _ _ (by simp only [Set.Icc.coe_zero, zero_mul, rotate_zero])
  · show Circle.direction _ (hG0 (1, u)) = Circle.direction _ (h0 u)
    exact key _ _ _ _ (by simp only [Set.Icc.coe_one, one_mul])

end DiscTwist
