import Canon.Manifold3.HeegaardCode
import Canon.Lemmas.Checks.Heegaard.CrossingFrame
import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.CodeUnique
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardFinger
import Canon.Lemmas.Manifold3.HeegaardProjective
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for signed crossings and codes of Heegaard diagrams

* The 3-sphere in genus one: on the Clifford torus of the unit sphere of `ℝ⁴` the lower circle
  `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2` cross at the angle `π` of both,
  with sign `1` for the standard orientation of the sphere and not with sign `-1`. The sign
  becomes `-1` when the upper circle is run backwards and when the orientation of the sphere is
  reversed; it stays `1` when the picture is turned upside down. The two circles do not cross
  at their base points.
* The curves of a crossing are simple closed curves on the Heegaard surface of a Heegaard
  splitting: a curve which runs twice around a closed curve has no crossing of any sign; the
  lower circle has no crossing on the splitting of the sphere into two hemispheres; flat
  3-space, which has no Heegaard splitting, has no crossings.
* For a lower and an upper circle of a Heegaard diagram, the case of the source, a crossing of
  sign `ε` is a map which straightens the picture, and nothing more.
* The sign changes when the direction of the upper curve or of the lower curve is reversed and
  when the orientation of the manifold is reversed; it does not change when both curves are
  reversed, nor when the two handlebodies are exchanged together with the two curves.
* The sign is that of a frame of tangent vectors: the velocities of the two curves, followed by
  that of a path into the upper handlebody, form a positive frame exactly when the sign is `1`.
  Two smooth circles cross at a common point exactly when they are transversal there.
* At a crossing the two curves meet, the lower handlebody is not contained in the upper one, and
  the lower curve runs on the Heegaard surface; the manifold is compact.
* The sign is well defined: a crossing has one sign only, whichever map straightens it. The code
  is well defined: two codes of one Heegaard diagram differ by a bijection of the names of the
  crossings.
* Codes in genus one: the standard Heegaard diagram of genus one of the 3-sphere has the code
  with one crossing of sign `1`; the sign is `-1` for the opposite orientation, and the list
  without crossings is not a code of this diagram.
* Codes with several crossings, which show the order of the lists: real projective three-space
  has a diagram whose two circles meet two crossings of sign `1` in the same order, and the
  3-sphere one whose two circles meet three crossings, of signs `1`, `-1`, `1`, in opposite
  orders.
* Codes: the diagram without circles on the 3-sphere has the empty code; a code of genus zero
  has no crossings; every crossing occurs once in the lower and once in the upper lists; no base
  point of a lower circle is a crossing; reversing the orientation changes all signs; a manifold
  with a code is compact.
-/

namespace Manifold3

open scoped Manifold ContDiff Real RealInnerProductSpace
open Set Metric

section CliffordCrossing

/-- Example (the 3-sphere, genus one). On the Clifford torus of the unit sphere of `ℝ⁴`, which
separates the solid torus `x₀² + x₁² ≤ x₂² + x₃²` (lower) from the solid torus
`x₂² + x₃² ≤ x₀² + x₁²` (upper), the circle `u ↦ (u, -1) / √2` and the circle
`u ↦ (-1, u) / √2` cross at the angle `π` of both, with sign `1` for the standard orientation
of the sphere. -/
theorem isHeegaardCrossing_clifford {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      a b (Circle.exp π) (Circle.exp π) 1 :=
  isHeegaardCrossing_clifford_of_im_eq_zero (Circle.exp π) (Circle.exp π) circle_exp_pi_im
    circle_exp_pi_im
    (fun u => by rw [ha, circle_exp_pi_re, circle_exp_pi_im, zero_div])
    (fun u => by rw [hb, circle_exp_pi_re, circle_exp_pi_im, zero_div])

/-- Example (the curves exist). There are curves with the coordinates of the two circles of the
standard diagram of genus one of the 3-sphere, and they cross with sign `1`. -/
theorem exists_isHeegaardCrossing_clifford :
    ∃ a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) ∧
      (∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) ∧
      IsHeegaardCrossing (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        a b (Circle.exp π) (Circle.exp π) 1 := by
  have ha : ∀ u, (cliffordLower (Circle.exp π) u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := fun u => by
    rw [coe_cliffordLower, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hb : ∀ u, (cliffordUpper (Circle.exp π) u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun u => by
    rw [coe_cliffordUpper, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  exact ⟨_, _, ha, hb, isHeegaardCrossing_clifford ha hb⟩

/-- Non-example (the sign is determined). The two circles of the standard diagram of genus one
of the 3-sphere do not cross with sign `-1`, for the standard orientation of the sphere. -/
theorem not_isHeegaardCrossing_clifford_neg {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ¬ IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      a b (Circle.exp π) (Circle.exp π) (-1) := fun h =>
  absurd ((isHeegaardCrossing_clifford ha hb).sign_eq h) (by decide)

/-- Value (reversing the upper circle). With the upper circle of the standard diagram of genus
one run backwards, the sign of the crossing is `-1`. -/
theorem isHeegaardCrossing_clifford_reverse {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      a (fun u => b u⁻¹) (Circle.exp π) (Circle.exp π)⁻¹ (-1) :=
  (isHeegaardCrossing_clifford ha hb).reverse_upper

/-- Value (reversing the orientation). For the opposite orientation of the 3-sphere the two
circles of the standard diagram of genus one cross with sign `-1`. -/
theorem isHeegaardCrossing_clifford_neg_orientation
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCrossing (-Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      a b (Circle.exp π) (Circle.exp π) (-1) :=
  (isHeegaardCrossing_clifford ha hb).neg_orientation

/-- Value (turning the picture upside down). With the two solid tori exchanged, the circle
`u ↦ (-1, u) / √2` as lower curve and the circle `u ↦ (u, -1) / √2` as upper curve cross with
sign `1`. -/
theorem isHeegaardCrossing_clifford_symm {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      b a (Circle.exp π) (Circle.exp π) 1 :=
  (isHeegaardCrossing_clifford ha hb).symm

/-- Non-example (no crossing away from the common point). The two circles of the standard
diagram of genus one do not cross at their base points, with any sign and for any orientation
of the sphere: the two base points are different. -/
theorem not_isHeegaardCrossing_clifford_one
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {a b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hb : ∀ u, (b u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (ε : ℤˣ) :
    ¬ IsHeegaardCrossing o
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      a b 1 1 ε := fun h => by
  have h1 : (a 1 : EuclideanSpace ℝ (Fin 4)) 0 = (b 1 : EuclideanSpace ℝ (Fin 4)) 0 := by
    rw [h.eq]
  rw [ha, hb] at h1
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  have h3 : (1 : ℝ) / √2 = -1 / √2 := by simpa using h1
  rw [neg_div] at h3
  linarith

/-- Non-example (curves off the Heegaard surface). On the splitting of the 3-sphere into the two
hemispheres `x₀ ≥ 0` and `x₀ ≤ 0`, whose Heegaard surface is the equator `x₀ = 0`, the lower
circle of the standard diagram of genus one has no crossing with any curve: it does not lie on
the equator. -/
theorem not_isHeegaardCrossing_hemispheres
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {a : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ha : ∀ u, (a u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (b : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s t : Circle) (ε : ℤˣ) :
    ¬ IsHeegaardCrossing o
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
      a b s t ε := fun h => by
  obtain ⟨-, -, -, hsub, -⟩ := h
  have h1 : (a 1 : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := (hsub ⟨1, rfl⟩).2
  rw [ha] at h1
  have h2 : (0 : ℝ) < 1 / √2 := by positivity
  have h3 : (1 : ℝ) / √2 ≤ 0 := by simpa using h1
  linarith

/-- Non-example (no Heegaard splitting). Flat 3-space is not compact, so it has no Heegaard
splitting and no crossings: the local picture of a crossing alone, two coordinate axes in a
coordinate plane, is not a crossing. -/
theorem not_isHeegaardCrossing_euclidean
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (H₁ H₂ : Set (EuclideanSpace ℝ (Fin 3))) (a b : Circle → EuclideanSpace ℝ (Fin 3))
    (s t : Circle) (ε : ℤˣ) : ¬ IsHeegaardCrossing o H₁ H₂ a b s t ε := fun h => by
  obtain ⟨⟨_, g, hsp⟩, -⟩ := h
  exact not_compactSpace_iff.2 inferInstance hsp.compactSpace

end CliffordCrossing

section Crossing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {H₁ H₂ : Set M} {a b : Circle → M}
  {s t : Circle} {ε : ℤˣ}

/-- Property (the source's case). For a lower circle and an upper circle of a Heegaard diagram, a
crossing of sign `ε` at the point `α i s = β j t` is exactly a smooth embedding of `ℝ³` which
preserves orientation, sends the origin to that point, the two half spaces to the two
handlebodies and the first two coordinate axes into the two circles, with the directions given
by the sign. -/
theorem IsHeegaardDiagram.isHeegaardCrossing_iff [T2Space M] {g : ℕ}
    {α β : Fin g → Circle → M} (hd : IsHeegaardDiagram g H₁ H₂ α β) (i j : Fin g) :
    IsHeegaardCrossing o H₁ H₂ (α i) (β j) s t ε ↔
      ∃ ψ : EuclideanSpace ℝ (Fin 3) → M,
        ContMDiff (𝓡 3) I ∞ ψ ∧ Function.Injective ψ ∧
        (Manifold.Orientation.euclidean 3).Preserves o ψ ∧
        ψ 0 = α i s ∧ ψ 0 = β j t ∧
        (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
        (∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ x * θ ∧ ψ !₂[x, 0, 0] = α i (s * Circle.exp θ)) ∧
        (∀ y : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ (ε : ℤ) * y * θ ∧
          ψ !₂[0, y, 0] = β j (t * Circle.exp θ)) :=
  ⟨fun h => h.exists_chart, fun h => hd.isHeegaardCrossing i j h⟩

/-- Property. The two curves of a crossing are simple closed curves on the Heegaard surface of a
Heegaard splitting, and the manifold is compact. -/
theorem IsHeegaardCrossing.isEmbedding_and_subset [T2Space M]
    (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    (∃ g : ℕ, IsHeegaardSplitting g H₁ H₂) ∧ CompactSpace M ∧
      (Topology.IsEmbedding a ∧ range a ⊆ H₁ ∩ H₂) ∧
      (Topology.IsEmbedding b ∧ range b ⊆ H₁ ∩ H₂) := by
  obtain ⟨⟨_, g, hsp⟩, hae, hbe, har, hbr, -⟩ := h
  exact ⟨⟨g, hsp⟩, hsp.compactSpace, ⟨hae, har⟩, hbe, hbr⟩

/-- Non-example (a curve which is not simple). A curve `u ↦ b (u * u)`, which runs twice around
a closed curve `b`, is not a simple closed curve, so it has no crossing with any curve, at any
pair of parameters and with any sign. Were the curves not required to be simple, the curve
running twice around the upper circle of the standard diagram of genus one of the 3-sphere would
cross the lower circle with sign `1` and also with sign `-1`. -/
theorem not_isHeegaardCrossing_double (o : Manifold.Orientation I M) (H₁ H₂ : Set M)
    (a b : Circle → M) (s t : Circle) (ε : ℤˣ) :
    ¬ IsHeegaardCrossing o H₁ H₂ a (fun u => b (u * u)) s t ε := fun h => by
  obtain ⟨-, -, hemb, -⟩ := h
  have h1 : Circle.exp π = 1 := hemb.injective (by
    simp only [← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_mul])
  have h2 := congrArg (fun u : Circle => (u : ℂ).re) h1
  simp only [circle_exp_pi_re, Circle.coe_one, Complex.one_re] at h2
  norm_num at h2

/-- Property. At a crossing the two curves pass through the same point, which lies in both
handlebodies. -/
theorem IsHeegaardCrossing.eq_and_mem (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    a s = b t ∧ a s ∈ H₁ ∩ H₂ := by
  refine ⟨h.eq, ?_⟩
  obtain ⟨ψ, -, -, -, h0a, -, hH₁, hH₂, -, -⟩ := h.exists_chart
  rw [← h0a]
  exact ⟨(hH₁ 0).2 (by simp), (hH₂ 0).2 (by simp)⟩

/-- Property. At a crossing the lower handlebody has a point outside the upper handlebody. -/
theorem IsHeegaardCrossing.exists_mem_lower_notMem_upper
    (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) : ∃ p ∈ H₁, p ∉ H₂ := by
  obtain ⟨ψ, -, -, -, -, -, hH₁, hH₂, -, -⟩ := h.exists_chart
  refine ⟨ψ (EuclideanSpace.single 2 (-1)), (hH₁ _).2 (by simp), fun hp => ?_⟩
  have := (hH₂ _).1 hp
  simp at this
  linarith

/-- Property. Just after a crossing, the lower curve runs on the Heegaard surface: there is a
positive angle smaller than `π` at which the lower curve lies in both handlebodies. -/
theorem IsHeegaardCrossing.exists_pos_angle_mem (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π ∧ a (s * Circle.exp θ) ∈ H₁ ∩ H₂ := by
  obtain ⟨ψ, -, hinj, -, h0a, -, hH₁, hH₂, hx, -⟩ := h.exists_chart
  obtain ⟨θ, hθ, hs, he⟩ := hx 1
  rw [one_mul] at hs
  have hne : θ ≠ 0 := by
    rintro rfl
    rw [Circle.exp_zero, mul_one, ← h0a] at he
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hinj he)
    simp at h1
  refine ⟨θ, lt_of_le_of_ne hs (Ne.symm hne), (abs_lt.1 hθ).2, ?_⟩
  rw [← he]
  exact ⟨(hH₁ _).2 (by simp), (hH₂ _).2 (by simp)⟩

/-- Property (the symmetry between the two handlebodies). Exchanging the two handlebodies and
the two curves does not change the sign of a crossing. -/
theorem isHeegaardCrossing_comm :
    IsHeegaardCrossing o H₁ H₂ a b s t ε ↔ IsHeegaardCrossing o H₂ H₁ b a t s ε :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Property (orientation). Reversing the orientation of the manifold changes the sign of a
crossing. -/
theorem isHeegaardCrossing_neg_orientation_iff :
    IsHeegaardCrossing (-o) H₁ H₂ a b s t (-ε) ↔ IsHeegaardCrossing o H₁ H₂ a b s t ε := by
  constructor
  · intro h
    have h2 := h.neg_orientation
    rwa [Manifold.Orientation.neg_neg, neg_neg] at h2
  · exact fun h => h.neg_orientation

/-- Property (reversing the upper circle). Running the upper curve backwards changes the sign of
a crossing. -/
theorem isHeegaardCrossing_reverse_upper_iff :
    IsHeegaardCrossing o H₁ H₂ a (fun u => b u⁻¹) s t⁻¹ (-ε) ↔
      IsHeegaardCrossing o H₁ H₂ a b s t ε := by
  constructor
  · intro h
    simpa using h.reverse_upper
  · exact fun h => h.reverse_upper

/-- Property (reversing the lower circle). Running the lower curve backwards changes the sign of
a crossing. -/
theorem isHeegaardCrossing_reverse_lower_iff :
    IsHeegaardCrossing o H₁ H₂ (fun u => a u⁻¹) b s⁻¹ t (-ε) ↔
      IsHeegaardCrossing o H₁ H₂ a b s t ε := by
  rw [isHeegaardCrossing_comm, isHeegaardCrossing_reverse_upper_iff, ← isHeegaardCrossing_comm]

/-- Property (reversing both circles). Running both curves backwards does not change the sign of
a crossing. -/
theorem isHeegaardCrossing_reverse_both_iff :
    IsHeegaardCrossing o H₁ H₂ (fun u => a u⁻¹) (fun u => b u⁻¹) s⁻¹ t⁻¹ ε ↔
      IsHeegaardCrossing o H₁ H₂ a b s t ε := by
  have h := isHeegaardCrossing_reverse_upper_iff (o := o) (H₁ := H₁) (H₂ := H₂)
    (a := fun u => a u⁻¹) (b := b) (s := s⁻¹) (t := t) (ε := -ε)
  rw [neg_neg] at h
  rw [h, isHeegaardCrossing_reverse_lower_iff]

end Crossing

section Unique

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
  {H₁ H₂ : Set M} {a b : Circle → M} {s t : Circle}

/-- Property (the sign is well defined). On a manifold modelled on a normed space, a crossing
has one sign only: the sign does not depend on the map which straightens the crossing. -/
theorem isHeegaardCrossing_sign_unique {ε ε' : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε)
    (h' : IsHeegaardCrossing o H₁ H₂ a b s t ε') : ε = ε' :=
  h.sign_eq h'

/-- Non-example. A crossing of sign `1` is not a crossing of sign `-1`. -/
theorem not_isHeegaardCrossing_neg_one_of_one (h : IsHeegaardCrossing o H₁ H₂ a b s t 1) :
    ¬ IsHeegaardCrossing o H₁ H₂ a b s t (-1) := fun h' =>
  absurd (h.sign_eq h') (by decide)

/-- Property (the code is well defined). On a manifold modelled on a normed space, two codes of
the same Heegaard diagram differ only by the names of the crossings: a bijection of the labels
carries the list of every circle of the first code to its list in the second, and every
crossing has the same sign in both. -/
theorem IsHeegaardCode.unique [T2Space M] {g : ℕ} {α β : Fin g → Circle → M} {X Y : Type*}
    {lower upper : Fin g → List X} {ε : X → ℤˣ} {lower' upper' : Fin g → List Y} {ε' : Y → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (h' : IsHeegaardCode o H₁ H₂ α β lower' upper' ε') :
    ∃ e : X ≃ Y, (∀ i, lower' i = (lower i).map e) ∧ (∀ j, upper' j = (upper j).map e) ∧
      ∀ x, ε' (e x) = ε x :=
  h.exists_equiv h'

end Unique

section CliffordCode

/-- Example (the 3-sphere, genus one). The standard Heegaard diagram of genus one of the
3-sphere, with lower circle `u ↦ (u, -1) / √2` and upper circle `u ↦ (-1, u) / √2`, has the code
with one crossing, of sign `1` for the standard orientation of the sphere. -/
theorem isHeegaardCode_clifford {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCode (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => [(0 : Fin 1)]) (fun _ => [(0 : Fin 1)]) (fun _ => 1) :=
  isHeegaardCode_clifford_exp_pi hα hβ

/-- Example (the curves exist). There are circles with the coordinates of the standard diagram
of genus one of the 3-sphere, and they carry the code with one positive crossing. -/
theorem exists_isHeegaardCode_clifford :
    ∃ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) ∧
      (∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) ∧
      IsHeegaardCode (Manifold.sphereOrientation 3)
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        α β (fun _ => [(0 : Fin 1)]) (fun _ => [(0 : Fin 1)]) 1 := by
  obtain ⟨α, β, hα, hβ⟩ := exists_clifford_circles (Circle.exp π) (Circle.exp π)
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := fun i u => by
    rw [hα, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  exact ⟨α, β, hα', hβ', isHeegaardCode_clifford hα' hβ'⟩

/-- Value (reversing the orientation). For the opposite orientation of the 3-sphere the crossing
of the standard diagram of genus one has sign `-1`. -/
theorem isHeegaardCode_clifford_neg
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardCode (-Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => [(0 : Fin 1)]) (fun _ => [(0 : Fin 1)]) (fun _ => -1) :=
  (isHeegaardCode_clifford hα hβ).neg_orientation

/-- Non-example. The two circles of the standard diagram of genus one of the 3-sphere meet, so
the lists without crossings are not a code of this diagram, for any orientation. -/
theorem not_isHeegaardCode_clifford_nil
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (ε : Fin 0 → ℤˣ) :
    ¬ IsHeegaardCode o
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => ([] : List (Fin 0))) (fun _ => ([] : List (Fin 0))) ε := by
  rintro ⟨-, i, j, s, t, -, -, -, hsurj, -, -⟩
  have hα' : ∀ u, (α 0 u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2,
      (Circle.exp π : ℂ).re / √2, (Circle.exp π : ℂ).im / √2] := fun u => by
    rw [hα, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hβ' : ∀ u, (β 0 u : EuclideanSpace ℝ (Fin 4)) = !₂[(Circle.exp π : ℂ).re / √2,
      (Circle.exp π : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun u => by
    rw [hβ, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  obtain ⟨x, -⟩ := hsurj 0 0 (Circle.exp π) (Circle.exp π)
    ((clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π) hα' hβ' _ _).2
      ⟨rfl, rfl⟩)
  exact x.elim0

/-- Example (real projective three-space, two crossings). The antipodal map preserves the Clifford
torus and the two solid tori which it bounds. The images in real projective three-space of the
circles `u ↦ (-i u, 1) / √2` and `u ↦ (1, -i u) / √2` cross at the angles `π / 2` and `3 π / 2` of
both, with sign `1` both times: both circles list the two crossings in the same order. -/
theorem isHeegaardCode_projectiveSpace :
    IsHeegaardCode projectiveOrientation
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordLower 1 (Circle.exp (-(π / 2)) * u)))
      (fun (_ : Fin 1) (u : Circle) =>
        projectiveCover (cliffordUpper 1 (Circle.exp (-(π / 2)) * u)))
      (fun _ => [(0 : Fin 2), 1]) (fun _ => [(0 : Fin 2), 1]) (fun _ => 1) :=
  isHeegaardCode_projectiveCover

/-- Example (the 3-sphere, three crossings of both signs). On the Clifford torus, with angles `θ`
and `φ`, take the lower circle `φ = f θ` and the upper circle `θ = f φ`, both based at the angle
`-π`, where `f` is the profile `HeegaardFloer.fingerAngle`, which exchanges `-1 / 2` and `1 / 2` and
fixes `0`. The lower circle meets the three crossings in the order `0, 1, 2` and the upper circle
in the order `2, 1, 0`; the signs are `1`, `-1`, `1`. -/
theorem isHeegaardCode_three_crossings
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i (s : ℝ), (α i (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (s - π) / √2, Real.sin (s - π) / √2,
        Real.cos (HeegaardFloer.fingerAngle (s - π)) / √2,
        Real.sin (HeegaardFloer.fingerAngle (s - π)) / √2])
    (hβ : ∀ j (s : ℝ), (β j (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (HeegaardFloer.fingerAngle (s - π)) / √2,
        Real.sin (HeegaardFloer.fingerAngle (s - π)) / √2,
        Real.cos (s - π) / √2, Real.sin (s - π) / √2]) :
    IsHeegaardCode (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => [(0 : Fin 3), 1, 2]) (fun _ => [(2 : Fin 3), 1, 0]) ![1, -1, 1] :=
  isHeegaardCode_finger hα hβ

end CliffordCode

section Code

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}

/-- Example (the 3-sphere, genus zero). The diagram without circles on the two hemispheres of
the 3-sphere has the code without crossings, for every orientation of the sphere. -/
theorem isHeegaardCode_hemispheres
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (lower upper : Fin 0 → List (Fin 0)) (ε : Fin 0 → ℤˣ) :
    IsHeegaardCode o
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} α β lower upper ε :=
  (isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 0 1) (by simp)).isHeegaardCode_zero o α β lower upper ε

/-- Property. The curves of a code form a Heegaard diagram, and the manifold is compact. -/
theorem IsHeegaardCode.isHeegaardDiagram_and_compactSpace
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardDiagram g H₁ H₂ α β ∧ CompactSpace M :=
  ⟨h.1, h.compactSpace⟩

/-- Non-example. A code of a diagram of genus zero has no crossings. -/
theorem IsHeegaardCode.isEmpty_labels {α β : Fin 0 → Circle → M} {lower upper : Fin 0 → List X}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) : IsEmpty X :=
  h.isEmpty_of_genus_zero

/-- Property. Every crossing occurs exactly once in the lists of the lower circles and exactly
once in the lists of the upper circles. -/
theorem IsHeegaardCode.count_eq_one [DecidableEq X]
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (x : X) :
    (List.ofFn lower).flatten.count x = 1 ∧ (List.ofFn upper).flatten.count x = 1 :=
  ⟨h.count_lower x, h.count_upper x⟩

/-- Property. No base point of a lower circle lies on an upper circle: the circles are read from
base points that are not crossings. -/
theorem IsHeegaardCode.lower_base_notMem_upper (h : IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (i j : Fin g) : α i 1 ∉ range (β j) := by
  rintro ⟨v, hv⟩
  exact h.lower_base_ne i j v hv.symm

/-- Property (the symmetry between the two handlebodies). Exchanging the handlebodies, the two
families of circles and the two families of lists turns a code into a code with the same
signs. -/
theorem isHeegaardCode_comm :
    IsHeegaardCode o H₁ H₂ α β lower upper ε ↔ IsHeegaardCode o H₂ H₁ β α upper lower ε :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Property (orientation). Reversing the orientation of the manifold changes all the signs of a
code. -/
theorem IsHeegaardCode.neg (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardCode (-o) H₁ H₂ α β lower upper fun x => -ε x :=
  h.neg_orientation

end Code

section Frame

open Filter Module Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M}
  {H₁ H₂ : Set M} {a b : Circle → M} {s t : Circle} {ε : ℤˣ}

/-- Property (the sign of a crossing is that of a frame). Let `a` and `b` cross with sign `ε` at
the point `a s = b t`, and let a path `c` run from this point into the upper handlebody `H₂`. If
the velocities of `a`, `b` and `c`, read in the chart at the point, are a basis `B` of the tangent
space, then `B` is a positive frame of the manifold exactly when `ε = 1`. -/
theorem IsHeegaardCrossing.orientation_frame_eq_iff (h : IsHeegaardCrossing o H₁ H₂ a b s t ε)
    {c : ℝ → M} (hc : ContinuousAt c 0) (hc0 : c 0 = a s) (hc₂ : ∀ᶠ x in 𝓝[>] 0, c x ∈ H₂)
    (hE : 3 = finrank ℝ E) (B : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) (a s)))
    (hBa : HasDerivAt (fun θ : ℝ => chartAt E (a s) (a (s * Circle.exp θ))) (B 0) 0)
    (hBb : HasDerivAt (fun θ : ℝ => chartAt E (a s) (b (t * Circle.exp θ))) (B 1) 0)
    (hBc : HasDerivAt (fun x : ℝ => chartAt E (a s) (c x)) (B 2) 0) :
    (B.reindex (finCongr hE)).orientation = o.toFun (a s) ↔ ε = 1 :=
  Checks.Heegaard.orientation_frame_eq_iff h hc hc0 hc₂ hE B hBa hBb hBc

/-- Property (every crossing of regular curves has such a frame). If `a` and `b` cross at
`a s = b t` with the velocities `u` and `v` there, both not zero, then some path from this point
into the upper handlebody has a velocity which completes `u`, `v` to a basis. -/
theorem IsHeegaardCrossing.exists_frame (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) {u v : E}
    (hu : HasDerivAt (fun θ : ℝ => chartAt E (a s) (a (s * Circle.exp θ))) u 0) (hu0 : u ≠ 0)
    (hv : HasDerivAt (fun θ : ℝ => chartAt E (a s) (b (t * Circle.exp θ))) v 0) (hv0 : v ≠ 0) :
    ∃ (c : ℝ → M) (B : Basis (Fin 3) ℝ E), ContinuousAt c 0 ∧ c 0 = a s ∧
      (∀ᶠ x in 𝓝[>] 0, c x ∈ H₂) ∧ B 0 = u ∧ B 1 = v ∧
      HasDerivAt (fun x : ℝ => chartAt E (a s) (c x)) (B 2) 0 :=
  Checks.Heegaard.exists_frame h hu hu0 hv hv0

/-- Property (crossings are transversal intersections). Two smoothly embedded circles on a Heegaard
surface cross at a common point, with some sign, exactly when their velocities there are linearly
independent. The map `ι` is a complex structure on the Heegaard surface, which makes it a smooth
surface. -/
theorem exists_isHeegaardCrossing_iff_linearIndependent {M S : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {ι : S → M}
    {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
    (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι) {a b : Circle → M}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b) (har : range a ⊆ H₁ ∩ H₂)
    (hbr : range b ⊆ H₁ ∩ H₂) {s t : Circle} (hab : a s = b t) :
    (∃ ε : ℤˣ, IsHeegaardCrossing o H₁ H₂ a b s t ε) ↔
      LinearIndependent ℝ
        ![deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (a s) (a (s * Circle.exp θ))) 0,
          deriv (fun θ => chartAt (EuclideanSpace ℝ (Fin 3)) (a s) (b (t * Circle.exp θ))) 0] :=
  Checks.Heegaard.exists_isHeegaardCrossing_iff h ha hb har hbr hab

end Frame

end Manifold3
