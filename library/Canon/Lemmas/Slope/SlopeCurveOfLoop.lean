/-
An embedded circle of the torus is a slope curve on the boundary torus of a tube.
-/
import Canon.Slope.BoundarySlope
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Topology.CircleDegree

/-!
# From a loop of the torus to a slope curve

The `i`-th boundary torus of a tube `T` has the angular coordinates `(u, w) ↦ T i (arg u, w)`,
with `(u, w)` in the torus `Circle × Circle`.  An injective loop of the torus whose coordinates
have degrees `q` and `p`, with `p` and `q` coprime, is carried by these coordinates to a simple
closed curve of slope `p/q` in the sense of `Knot.Tube.IsSlopeCurve`: the lifts of the two
coordinates of the loop to the real line are the functions `a` and `b` of that definition.

## Main result

* `Knot.Tube.isSlopeCurve_of_loop`: the image of an injective loop of the torus with coprime
  degrees is a slope curve.
-/

open scoped Manifold
open Set

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **An embedded circle of the torus is a slope curve.**  Let `γ` be an injective loop of the
torus `Circle × Circle` whose first coordinate has degree `q` and whose second coordinate has
degree `p`, with `p` and `q` coprime.  Its image in the angular coordinates
`(u, w) ↦ T i (arg u, w)` of the `i`-th boundary torus of a tube is a simple closed curve of
slope `p/q`. -/
theorem isSlopeCurve_of_loop (T : Tube L) (i : Fin n) {p q : ℤ} (hpq : IsCoprime p q)
    (γ : C(Circle, Circle × Circle)) (hγ : Function.Injective γ)
    (hq : Circle.degree (ContinuousMap.fst.comp γ) = q)
    (hp : Circle.degree (ContinuousMap.snd.comp γ) = p) :
    T.IsSlopeCurve i
      (range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) p q := by
  -- lifts of the two coordinates of the loop to the real line
  obtain ⟨a, ha⟩ := Circle.exists_lift (ContinuousMap.fst.comp γ)
  obtain ⟨b, hb⟩ := Circle.exists_lift (ContinuousMap.snd.comp γ)
  have ha' : ∀ t, Circle.exp (a t) = (γ (Circle.exp t)).1 := ha
  have hb' : ∀ t, Circle.exp (b t) = (γ (Circle.exp t)).2 := hb
  -- the point of the curve at the parameter `t`
  have hpt : ∀ t, T i (Complex.arg ((γ (Circle.exp t)).1 : ℂ), ((γ (Circle.exp t)).2 : ℂ)) =
      T i (a t, Complex.exp (b t * Complex.I)) := by
    intro t
    rw [← ha' t, ← hb' t, T.apply_arg_exp, Circle.coe_exp]
  refine ⟨hpq, a, b, a.continuous, b.continuous, fun t => ?_, fun t => ?_, fun s t h => ?_, ?_⟩
  · rw [Circle.lift_add_two_pi a.continuous ha t, hq]
  · rw [Circle.lift_add_two_pi b.continuous hb t, hp]
  · -- equal points of the curve come from equal points of the loop
    obtain ⟨-, hw, k, hk⟩ := T.injective h
    have h1 : Circle.exp (a s) = Circle.exp (a t) := Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    have h2 : Circle.exp (b s) = Circle.exp (b t) := by
      apply Circle.ext
      rw [Circle.coe_exp, Circle.coe_exp]
      exact hw
    have h3 : γ (Circle.exp s) = γ (Circle.exp t) :=
      Prod.ext (by rw [← ha' s, ← ha' t, h1]) (by rw [← hb' s, ← hb' t, h2])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ h3)
    exact ⟨m, by linarith⟩
  · ext y
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨t, (hpt t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, hpt t⟩

end Knot.Tube
