import Canon.Models.BridgeTrefoil.Defs
import Canon.Topology.Knot.ConnectedSum

noncomputable section

open Function Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- (1a) A continuous `2π`-periodic function takes a greatest value. -/
def owed_1a_top : Prop :=
  ∀ h : ℝ → ℝ, Continuous h → Periodic h (2 * π) → ∃ t₀ : ℝ, ∀ t : ℝ, h t ≤ h t₀

/-- (1b) If a continuous `2π`-periodic function has its greatest value at `t₀` and no local
maximum off `t₀ + 2πℤ`, it falls strictly from `t₀` to some `m` and rises strictly from `m` to
`t₀ + 2π`. -/
def owed_1b_valley : Prop :=
  ∀ (h : ℝ → ℝ) (t₀ : ℝ), Continuous h → Periodic h (2 * π) → (∀ t : ℝ, h t ≤ h t₀) →
    (∀ t : ℝ, IsLocalMax h t → ∃ n : ℤ, t = t₀ + n * (2 * π)) → ∃ m : ℝ, IsValley h t₀ m

/-- (1c) The bottom of a valley is unique, and lies strictly below the top. -/
def owed_1c_bottom : Prop :=
  ∀ (h : ℝ → ℝ) (t₀ m m' : ℝ), IsValley h t₀ m → IsValley h t₀ m' → m = m' ∧ h m < h t₀

/-- (2p) For a knot `f` and a nonzero linear form `ℓ` some linear automorphism `A` of `ℝ³` makes
`ℓ` the third coordinate, `(A x)₂ = ℓ x`, and `A ∘ f` is a knot. -/
def owed_2p_height_coordinate : Prop :=
  ∀ (f : Circle → ℝ³) (ℓ : ℝ³ →ₗ[ℝ] ℝ), IsRawKnot f → ℓ ≠ 0 →
    ∃ A : ℝ³ ≃L[ℝ] ℝ³, IsRawKnot (fun z : Circle => A (f z)) ∧ ∀ x : ℝ³, A x 2 = ℓ x

/-- (2a, the inverse functions) On one valley of a continuous periodic `h`, the parameter at the
height `c` along the falling arc `[t₀, m]` and along the rising arc `[m, t₀ + 2π]` depends
continuously on `c` in `[h m, h t₀]`. -/
def owed_2a_tau_continuous : Prop :=
  ∀ (h : ℝ → ℝ) (t₀ m : ℝ), Continuous h → Periodic h (2 * π) → IsValley h t₀ m →
    ContinuousOn (arcParam h t₀ m) (Icc (h m) (h t₀)) ∧
      ContinuousOn (arcParam h m (t₀ + 2 * π)) (Icc (h m) (h t₀))

/-- (2a, the arcs) For a knot `f` whose height has one valley (top `t₀`, bottom `m`), the
horizontal positions of the falling and the rising arc form a pair of arcs over the heights
`[a, b] = [height at m, height at t₀]`, and the image of `f` is the union of the two arcs.
The continuity of the two inverse functions is taken as a hypothesis (the step before). -/
def owed_2a_arcs : Prop :=
  ∀ (f : Circle → ℝ³) (t₀ m : ℝ), IsRawKnot f → IsValley (knotHeight f) t₀ m →
    ContinuousOn (arcParam (knotHeight f) t₀ m) (Icc (knotHeight f m) (knotHeight f t₀)) →
    ContinuousOn (arcParam (knotHeight f) m (t₀ + 2 * π))
      (Icc (knotHeight f m) (knotHeight f t₀)) →
    IsArcPair (arc₁ f t₀ m) (arc₂ f t₀ m) (knotHeight f m) (knotHeight f t₀) ∧
      range f = arcsSet (arc₁ f t₀ m) (arc₂ f t₀ m) (knotHeight f m) (knotHeight f t₀)

/-- (2b) For a pair of arcs, the chord width is a lens width and the chord midpoint is
continuous. -/
def owed_2b_chord : Prop :=
  ∀ (p₁ p₂ : ℝ → ℂ) (a b : ℝ), IsArcPair p₁ p₂ a b →
    IsLensWidth (chordWidth p₁ p₂) a b ∧ ContinuousOn (chordMid p₁ p₂) (Icc a b)

/-- (3a) For a knot `f` whose height has one valley, the direction of the chord from the falling
to the rising arc, given strictly between the heights of the bottom and the top, extends to a
map into the circle continuous on the closed interval of heights. The facts of Chapter 2 are
taken as hypotheses. -/
def owed_3a_chord_direction : Prop :=
  ∀ (f : Circle → ℝ³) (t₀ m : ℝ), IsRawKnot f → IsValley (knotHeight f) t₀ m →
    ContinuousOn (arcParam (knotHeight f) t₀ m) (Icc (knotHeight f m) (knotHeight f t₀)) →
    ContinuousOn (arcParam (knotHeight f) m (t₀ + 2 * π))
      (Icc (knotHeight f m) (knotHeight f t₀)) →
    IsArcPair (arc₁ f t₀ m) (arc₂ f t₀ m) (knotHeight f m) (knotHeight f t₀) →
    ∃ u : ℝ → Circle, ContinuousOn u (Icc (knotHeight f m) (knotHeight f t₀)) ∧
      ∀ c : ℝ, c ∈ Ioo (knotHeight f m) (knotHeight f t₀) →
        (u c : ℂ) = (arc₂ f t₀ m c - arc₁ f t₀ m c) /
          (chordWidth (arc₁ f t₀ m) (arc₂ f t₀ m) c : ℂ)

/-- (3b) A map of a closed interval into the circle, continuous there, has a continuous angle:
`u c = e^{i α c}`. -/
def owed_3b_angle_lift : Prop :=
  ∀ (u : ℝ → Circle) (a b : ℝ), ContinuousOn u (Icc a b) →
    ∃ α : ℝ → ℝ, ContinuousOn α (Icc a b) ∧ ∀ c : ℝ, c ∈ Icc a b → Circle.exp (α c) = u c

/-- (4a) If the chord of a pair of arcs has a continuous angle `α`, the homeomorphism
`(x, c) ↦ (e^{-i α c} (x - mid c), c)` of `ℝ³` carries the two arcs onto the lens of the chord
widths: some homeomorphism of `ℝ³` does. -/
def owed_4a_level_isometries : Prop :=
  ∀ (p₁ p₂ : ℝ → ℂ) (a b : ℝ) (α : ℝ → ℝ), IsArcPair p₁ p₂ a b → ContinuousOn α (Icc a b) →
    (∀ c : ℝ, c ∈ Ioo a b →
      p₂ c - p₁ c = (chordWidth p₁ p₂ c : ℂ) * (Circle.exp (α c) : ℂ)) →
    HomeoEquiv (arcsSet p₁ p₂ a b) (lensSet (chordWidth p₁ p₂) a b)

/-- (5a) Some homeomorphism of `ℝ³` (in the plan, one that keeps every height and stretches
each level oddly and piecewise linearly) carries a lens onto the round lens over the same
heights. -/
def owed_5a_round_lens : Prop :=
  ∀ (d : ℝ → ℝ) (a b : ℝ), IsLensWidth d a b →
    HomeoEquiv (lensSet d a b) (lensSet (roundWidth a b) a b)

/-- (5b) An affine map of `ℝ³` carries the round lens over the heights `[a, b]` onto the plane
circle. -/
def owed_5b_affine_circle : Prop :=
  ∀ a b : ℝ, a < b → HomeoEquiv (lensSet (roundWidth a b) a b) (range circleR3)

/-- (6a) A knot of the trefoil's knot type has an image onto which some homeomorphism of `ℝ³`
carries the trefoil's image. -/
def owed_6a_homeoEquiv_of_mk_eq : Prop :=
  ∀ k : ParametrizedKnot, KnotType.mk k = KnotType.mk ParametrizedKnot.trefoil →
    HomeoEquiv (range trefoilR3) (range k)

/-- (6b) No homeomorphism of `ℝ³` carries the image of the smooth trefoil onto the image of the
plane circle. -/
def owed_6b_no_homeomorph : Prop :=
  ¬ HomeoEquiv (range trefoilR3) (range circleR3)

end BridgeTrefoil
