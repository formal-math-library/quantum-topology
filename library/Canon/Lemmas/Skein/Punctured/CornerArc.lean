/-
Corner arcs and resolved states: the vocabulary of the resolution of crossings of the thickened
once-punctured torus, read in the plane.
-/
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.Punctured.Basic

/-!
# Corner arcs and resolved states

The resolution of a crossing of the shadows of a system of curves of the thickened once-punctured
torus is followed in the plane, through the covering `Skein.Punctured.proj`.  This file fixes the
vocabulary.

## Main definitions

* `Skein.Punctured.sqBox`: the closed square of half side `r` about the origin.
* `Skein.Punctured.zeroArcs2`, `Skein.Punctured.inftyArcs2`: the arcs of the two smoothings of
  the standard crossing, in the plane.
* `Skein.Punctured.shadowSet`: the shadow of a system of curves.
* `Skein.Punctured.IsCornerArc`: an arc of a smoothing in a corner between two rays.
* `Skein.Punctured.IsResolved`: a state of a resolution of a crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-! ### Planar vocabulary -/

/-- The closed square of half side `r` about the origin of the plane. -/
def sqBox (r : ℝ) : Set (ℝ × ℝ) := {q | |q.1| ≤ r ∧ |q.2| ≤ r}

/-- The two arcs of the standard `0`-smoothing, in the plane. -/
def zeroArcs2 : Set (ℝ × ℝ) := {q | |q.2 - q.1| = smoothAbs (q.1 + q.2)}

/-- The two arcs of the standard `∞`-smoothing, in the plane. -/
def inftyArcs2 : Set (ℝ × ℝ) := {q | |q.1 + q.2| = smoothAbs (q.2 - q.1)}

/-- The shadow on the punctured torus of a system of curves of the thickened punctured torus. -/
def shadowSet {n : ℕ} (c : Fin n → ℝ → Surface.puncturedTorus × ℝ) : Set Surface.puncturedTorus :=
  {y | ∃ i s, (c i s).1 = y}

/-- The set `Y` is an arc of a smoothing in the corner at `X` between the rays of directions `ν`
and `ν'`: it is compact and connected, lies in the ball and in the closed cone off `X`, contains
the points `X + t ν` and `X + t' ν'`, and the part `G` of the chart removed by the smoothing meets
the two rays in the segments up to these points. -/
structure IsCornerArc (X ν ν' : ℝ × ℝ) (ρ : ℝ) (G Y : Set (ℝ × ℝ)) (t t' : ℝ) : Prop where
  /-- The arc is compact. -/
  isCompact : IsCompact Y
  /-- The arc is connected. -/
  isConnected : IsConnected Y
  /-- The arc lies in the ball. -/
  subset_ball : Y ⊆ Metric.ball X ρ
  /-- The first end lies on the open ray. -/
  pos : 0 < t
  /-- The second end lies on the open ray. -/
  pos' : 0 < t'
  /-- The first end. -/
  mem : X + t • ν ∈ Y
  /-- The second end. -/
  mem' : X + t' • ν' ∈ Y
  /-- The arc lies in the closed cone, off its apex. -/
  cone : ∀ z ∈ Y, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ¬ (a = 0 ∧ b = 0) ∧ z = X + a • ν + b • ν'
  /-- The removed part of the first ray. -/
  ray : ∀ r : ℝ, 0 ≤ r → X + r • ν ∈ Metric.ball X ρ → (X + r • ν ∈ G ↔ r ≤ t)
  /-- The removed part of the second ray. -/
  ray' : ∀ r : ℝ, 0 ≤ r → X + r • ν' ∈ Metric.ball X ρ → (X + r • ν' ∈ G ↔ r ≤ t')

/-- The first end of a corner arc in a ball of the plane with the sup metric lies at distance
less than the radius, if the direction of the first ray has first coordinate `± 1`. -/
theorem IsCornerArc.lt {X ν ν' : ℝ × ℝ} {ρ : ℝ} {G Y : Set (ℝ × ℝ)} {t t' : ℝ}
    (h : IsCornerArc X ν ν' ρ G Y t t') (hν : |ν.1| = 1) : t < ρ := by
  have h1 := h.subset_ball h.mem
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at h1
  have h2 : (X + t • ν).1 - X.1 = t * ν.1 := by
    simp
  rw [h2, abs_mul, hν, mul_one, abs_of_pos h.pos] at h1
  exact h1.1

/-- The second end of a corner arc in a ball of the plane with the sup metric lies at distance
less than the radius, if the direction of the second ray has first coordinate `± 1`. -/
theorem IsCornerArc.lt' {X ν ν' : ℝ × ℝ} {ρ : ℝ} {G Y : Set (ℝ × ℝ)} {t t' : ℝ}
    (h : IsCornerArc X ν ν' ρ G Y t t') (hν' : |ν'.1| = 1) : t' < ρ := by
  have h1 := h.subset_ball h.mem'
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at h1
  have h2 : (X + t' • ν').1 - X.1 = t' * ν'.1 := by
    simp
  rw [h2, abs_mul, hν', mul_one, abs_of_pos h.pos'] at h1
  exact h1.1

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The framed link `L'`, swept out by the bands `b'`, is a state of a resolution of the cores `c`
at a crossing over the ball of radius `ρ` about `X`: its cores have regular shadows with fewer
crossings, and they contain every point of the cores `c` whose shadow lies off the image of the
ball. -/
structure IsResolved {n : ℕ} (c : Fin n → ℝ → Surface.puncturedTorus × ℝ) (X : ℝ × ℝ) (ρ : ℝ)
    {n' : ℕ} (b' : Fin n' → ℝ × ℝ → Surface.puncturedTorus × ℝ)
    (L' : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)) :
    Prop where
  /-- The bands form a family of bands. -/
  isBandFamily : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b'
  /-- The framed link is swept out by the bands. -/
  coe_eq : (L' : Set (Surface.puncturedTorus × ℝ)) = bandSet b'
  /-- The cores have regular shadows. -/
  isRegularOver : Fibred.IsRegularOver (thickenedOrientation o')
    (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) (fun i s => b' i (s, 0)) univ
  /-- The shadows of the cores have fewer crossings. -/
  ncard_lt : (Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
    fun i s => b' i (s, 0)).ncard <
      (Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
        c).ncard
  /-- The points of the cores `c` off the ball are kept. -/
  retain : ∀ x, (∃ i s, c i s = x) → x.1 ∉ proj '' Metric.ball X ρ → ∃ i s, b' i (s, 0) = x

end Skein.Punctured
