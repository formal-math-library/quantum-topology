import Canon.Lemmas.Topology.Conical.Folds.Basic
import Canon.Lemmas.Topology.Conical.Folds.PolarHeight

/-!
# Polar coordinates of an open mapping cylinder at a wall

Let `p` be a fold over a wall.  In a chart of its source the points over the point `u` of the wall
are given by a coordinate `r`, and the height of the image over the wall is `g (u, r)`.  The open
mapping cylinder has the further coordinate `t`.  It is the union of rays which leave the wall; the
coordinate along them is `ρ`, and a ray is given by its label `l`, the quotient by `t` of the polar
height `Topology.Fold.polarHeight`.

## Main definitions

* `Topology.Fold.IsPolar`: a function that inverts the polar heights of a chart.
* `Topology.Fold.IsPolarCover`: charts that cover the source, with such functions.
* `Topology.Fold.ray`: the points of the rays.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Topology.Fold

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The points `(u, G, t)` where the heights of a chart with the sides `s` are inverted; over the
sides that are not in `Q` the chart is flat. -/
def region (E : Type) [NormedAddCommGroup E] (s Q : Set ℤˣ) (η δ : ℝ) : Set (E × ℝ × ℝ) :=
  {x | ‖x.1‖ < η ∧ 0 ≤ x.2.2 ∧ x.2.2 < η ∧ (x.2.1 = 0 → 0 < x.2.2) ∧
    ∀ ε : ℤˣ, 0 < (ε : ℤ) * x.2.1 → ε ∈ s ∧ (ε ∈ Q → |x.2.1| < η) ∧ (ε ∉ Q → |x.2.1| < δ * x.2.2)}

/-- The function `S` inverts the polar heights of the chart `C`, which is flat over the sides that
are not in `Q`. -/
structure IsPolar (C : Chart E V) (Q : Set ℤˣ) (S : E × ℝ × ℝ → ℝ) (η δ : ℝ) : Prop where
  pos : 0 < η
  lt : η < δ
  subset : Q ⊆ C.sides
  height_eq : ∀ ε ∈ C.sides \ Q, ∀ z ∈ sideBox E C.sides δ, 0 < (ε : ℤ) * z.2 → C.height z = 0
  height_ne : ∀ ε ∈ Q, ∀ z ∈ sideBox E C.sides δ, 0 < (ε : ℤ) * z.2 → C.height z ≠ 0
  mem : ∀ x ∈ region E C.sides Q η δ, (x.1, S x) ∈ sideBox E C.sides δ ∧
    polarHeight C.height ((x.1, S x), x.2.2) = x.2.1
  eq : ∀ u r t, (u, r) ∈ sideBox E C.sides δ →
    (u, polarHeight C.height ((u, r), t), t) ∈ region E C.sides Q η δ →
      S (u, polarHeight C.height ((u, r), t), t) = r
  contDiffOn : ContDiffOn ℝ ∞ S (region E C.sides Q η δ)
  tendsto : ∀ ε ∈ Q, ∀ u, ‖u‖ < η →
    Tendsto S (𝓝[{x ∈ region E C.sides Q η δ | 0 < (ε : ℤ) * x.2.1}] (u, 0, 0)) (𝓝 0)

/-- The labels of the rays in a chart with the sides `s` which is flat over those not in `Q`. -/
def labels (s Q : Set ℤˣ) (δ : ℝ) : Set ℝ :=
  {l | ∀ ε : ℤˣ, 0 < (ε : ℤ) * l → ε ∈ s ∧ (ε ∉ Q → |l| < δ)}

/-- A smooth function that is zero up to `1/2` and the identity from `1` on. -/
def ramp (x : ℝ) : ℝ := x * Real.smoothTransition (2 * x - 1)

/-- The speed with which `t` grows on the ray with the label `l`. -/
def speed (Q : Set ℤˣ) (l : ℝ) : ℝ :=
  (√(1 + ∑ ε : ℤˣ, Q.indicator (fun ε => ramp ((ε : ℤ) * l) ^ 2) ε))⁻¹

/-- The point at the time `ρ` of the ray with the label `l` over the point `u` of the wall. -/
def ray (C : Chart E V) (Q : Set ℤˣ) (S : E × ℝ × ℝ → ℝ) (x : (E × ℝ) × ℝ) : V × ℝ :=
  (C.param (x.1.1, S (x.1.1, x.2 * (x.1.2 * speed Q x.2), x.1.2 * speed Q x.2)),
    x.1.2 * speed Q x.2)

/-- The coordinates `(u, ρ)` in the ball and the interval of size `η`, as functions on the whole
space. -/
def stretch {n : ℕ} (η : ℝ) (w : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (OpenPartialHomeomorph.univBall 0 η w.1, η * (Real.exp w.2 / (1 + Real.exp w.2)))

/-- A cover with the inverses of the polar heights of its charts, all of size `η`.  The charts
contain all points over the box of this size. -/
structure IsPolarCover (X₀ A₀ : Set V') (U A : Set V) (p : V → V') (s₀ : Set ℤˣ) (δ₀ : ℝ)
    (c₀ : E × ℝ → V') (φ₀ : V' → E × ℝ) {J : Type} (C : J → Chart E V) (Q : J → Set ℤˣ)
    (S : J → E × ℝ × ℝ → ℝ) (δ η : ℝ) : Prop where
  isCover : IsCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C δ
  isPolar : ∀ j, IsPolar (C j) (Q j) (S j) η δ
  pos : 0 < η
  le_one : η ≤ 1
  lt : η < δ
  covers : ∀ y ∈ U, p y ∈ c₀ '' sideBox E s₀ η → ∃ j, ∃ z ∈ sideBox E (C j).sides (δ / 2),
    (C j).param z = y

end Topology.Fold

end
