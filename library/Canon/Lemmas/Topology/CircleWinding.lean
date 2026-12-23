/-
A family of loops in the punctured plane cannot join a loop in a half plane to a simple loop
around the puncture.
-/
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Loops around a puncture

A continuous family of loops in the plane without the origin has a constant winding number about
the origin.  A loop in the right half plane has winding number zero, and a simple loop that fills
a circle about the origin has winding number `1` or `-1`.  So no such family joins a loop of the
first kind to a loop of the second kind.

The winding number of a loop `u ↦ G u` is taken as the degree (`Circle.degree`) of the
self-map `u ↦ G u / ‖G u‖` of the circle.

## Main results

* `Circle.degree_direction_eq_zero_of_re_pos`: a loop in the right half plane has winding number zero.
* `Circle.degree_direction_eq_one_or_neg_one`: a simple loop onto a circle about the origin has
  winding number `1` or `-1`.
* `Circle.false_of_homotopy_punctured`: no continuous family of loops in the punctured plane,
  over a path connected parameter space, contains a loop of each kind.
-/

open Topology unitInterval

namespace Circle

/-- The direction `z / ‖z‖` of a non-zero complex number, as a point of the circle. -/
noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]⟩

/-- The direction of a non-zero complex number, as a complex number. -/
theorem coe_direction (z : ℂ) (hz : z ≠ 0) : (direction z hz : ℂ) = z / ‖z‖ := rfl

/-- The direction of a family of non-zero complex numbers depends continuously on the
parameter. -/
theorem continuous_direction {A : Type*} [TopologicalSpace A] {G : A → ℂ} (hG : Continuous G)
    (h0 : ∀ a, G a ≠ 0) : Continuous fun a => direction (G a) (h0 a) := by
  refine Continuous.subtype_mk ?_ _
  exact hG.div (Complex.continuous_ofReal.comp hG.norm) fun a =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 a))

/-- A loop in the right half plane has winding number zero about the origin. -/
theorem degree_direction_eq_zero_of_re_pos {g : Circle → ℂ} (hg : Continuous g) (h0 : ∀ u, g u ≠ 0)
    (hre : ∀ u, 0 < (g u).re) :
    degree ⟨fun u => direction (g u) (h0 u), continuous_direction hg h0⟩ = 0 := by
  have hF : Continuous fun t : ℝ => Complex.arg (g (Circle.exp t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt (fun t : ℝ => g (Circle.exp t)) t :=
      (hg.comp Circle.exp.continuous).continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => g (Circle.exp t))
      (Complex.continuousAt_arg (Or.inl (hre _))) h1
  refine degree_eq_of_lift hF (fun t => ?_) (d := 0) (t := 0) ?_
  · refine Subtype.ext ?_
    change ((Circle.exp (Complex.arg (g (Circle.exp t))) : Circle) : ℂ) =
      g (Circle.exp t) / ‖g (Circle.exp t)‖
    rw [Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _))),
      mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  · simp [Circle.exp_two_pi]

/-- A simple loop whose image is a circle about the origin has winding number `1` or `-1` about
the origin. -/
theorem degree_direction_eq_one_or_neg_one {g : Circle → ℂ} (hg : Continuous g)
    (h0 : ∀ u, g u ≠ 0) {R : ℝ} (hR : 0 < R) (hinj : Function.Injective g)
    (hrange : Set.range g = {ζ : ℂ | ‖ζ‖ = R}) :
    degree ⟨fun u => direction (g u) (h0 u), continuous_direction hg h0⟩ = 1 ∨
      degree ⟨fun u => direction (g u) (h0 u), continuous_direction hg h0⟩ = -1 := by
  have hnorm : ∀ u, ‖g u‖ = R := fun u => by
    have : g u ∈ {ζ : ℂ | ‖ζ‖ = R} := hrange ▸ Set.mem_range_self u
    exact this
  have hbij : Function.Bijective fun u => direction (g u) (h0 u) := by
    constructor
    · intro u v huv
      have h1 : g u / ‖g u‖ = g v / ‖g v‖ := congrArg Subtype.val huv
      rw [hnorm, hnorm] at h1
      exact hinj ((div_left_inj' (Complex.ofReal_ne_zero.2 hR.ne')).1 h1)
    · intro ζ
      have h1 : (R : ℂ) * ζ ∈ Set.range g := by
        rw [hrange]
        change ‖(R : ℂ) * ζ‖ = R
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR.le]
      obtain ⟨u, hu⟩ := h1
      refine ⟨u, Subtype.ext ?_⟩
      change g u / ‖g u‖ = ζ
      rw [hnorm, hu, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  have h2 := degree_homeomorph ((continuous_direction hg h0).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij))
  exact h2

/-- No continuous family of loops in the plane without the origin, over a path connected
parameter space, contains both a loop in the right half plane and a simple loop whose image is a
circle about the origin: the first has winding number zero, the second has winding number `1`
or `-1`, and the winding number is constant in the family. -/
theorem false_of_homotopy_punctured {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {G : X × Circle → ℂ} (hG : Continuous G) (h0 : ∀ p, G p ≠ 0) {a b : X}
    (ha : ∀ u, 0 < (G (a, u)).re) {R : ℝ} (hR : 0 < R)
    (hinj : Function.Injective fun u => G (b, u))
    (hb : (Set.range fun u => G (b, u)) = {ζ : ℂ | ‖ζ‖ = R}) : False := by
  have hGa : Continuous fun u : Circle => G (a, u) := hG.comp (by fun_prop)
  have hGb : Continuous fun u : Circle => G (b, u) := hG.comp (by fun_prop)
  have h1 := degree_direction_eq_zero_of_re_pos hGa (fun u => h0 (a, u)) ha
  have h2 := degree_direction_eq_one_or_neg_one hGb (fun u => h0 (b, u)) hR hinj hb
  let γ : Path a b := PathConnectedSpace.somePath a b
  have hcont : Continuous fun p : I × Circle => direction (G (γ p.1, p.2)) (h0 _) :=
    continuous_direction (G := fun p : I × Circle => G (γ p.1, p.2)) (hG.comp (by fun_prop))
      fun p => h0 _
  have h3 : degree ⟨fun u => direction (G (a, u)) (h0 (a, u)),
      continuous_direction hGa fun u => h0 (a, u)⟩ =
      degree ⟨fun u => direction (G (b, u)) (h0 (b, u)),
        continuous_direction hGb fun u => h0 (b, u)⟩ := by
    refine degree_eq_of_homotopic ⟨⟨⟨fun p => direction (G (γ p.1, p.2)) (h0 _), hcont⟩,
      fun u => ?_, fun u => ?_⟩⟩
    · change direction (G (γ 0, u)) (h0 _) = direction (G (a, u)) (h0 _)
      simp only [γ.source]
    · change direction (G (γ 1, u)) (h0 _) = direction (G (b, u)) (h0 _)
      simp only [γ.target]
  rw [h3] at h1
  rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> norm_num at h2

end Circle
