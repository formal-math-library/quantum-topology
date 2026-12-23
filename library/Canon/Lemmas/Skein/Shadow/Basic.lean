/-
Diagrams of framed links in a covering by three-space: shadows, regular cores, standard position.
-/
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.GridBands

/-!
# Shadows of families of bands modulo the lattice `ℤ² × 0`

A framed link of a thickened torus is the image of a family of bands of `ℝ³` modulo the lattice
`ℤ² × 0` (`Skein.IsBandFamilyMod`, `Skein.gridLattice`).  Its *shadow* is its projection to the
plane of the first two coordinates, read modulo `ℤ²`: the diagram of the link on the torus.  This
file fixes the vocabulary in which the diagram is used to reduce a framed link, by the skein
relation, to links without crossings.

## Main definitions

* `Skein.Shadow.shadow`: the projection of `ℝ³` to the plane of the first two coordinates.
* `Skein.Shadow.SameShadow p q`: the points `p`, `q` lie over the same point of the torus.
* `Skein.Shadow.crossingSet γ`: the double points of the shadow of the curves `γ i`.
* `Skein.Shadow.IsRegularCores γ`: the curves project regularly: immersed shadows, transverse
  double points, no triple points, finitely many double points.
* `Skein.Shadow.IsDiagram b`: a family of bands modulo the lattice which is nowhere vertical
  along its cores and whose cores project regularly.
* `Skein.Shadow.skewChart q₀ u v η`: the affine chart `p ↦ q₀ + (p₀ u + p₁ v, η p₂)`.
* `Skein.Shadow.IsStandardAt b q₀ u v η`: in this chart the bands `b` are the standard crossing.
-/

open Set

noncomputable section

namespace Skein

namespace Shadow

/-- The shadow of a point of `ℝ³`: its first two coordinates. -/
def shadow : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- The shadow of a point is the pair of its first two coordinates. -/
@[simp]
theorem shadow_apply (p : EuclideanSpace ℝ (Fin 3)) : shadow p = (p 0, p 1) :=
  rfl

/-- The determinant of two vectors of the plane. -/
def det (a b : ℝ × ℝ) : ℝ :=
  a.1 * b.2 - a.2 * b.1

/-- Two points of `ℝ³` have the same shadow modulo the lattice `ℤ²`: they lie over the same
point of the torus. -/
def SameShadow (p q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∃ a : ℤ, p 0 - q 0 = a) ∧ ∃ b : ℤ, p 1 - q 1 = b

/-- Two points differ by an element of the lattice `ℤ² × 0` exactly when they have the same
shadow modulo `ℤ²` and the same height. -/
theorem sub_mem_gridLattice_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    p - q ∈ gridLattice ↔ SameShadow p q ∧ p 2 = q 2 := by
  rw [mem_gridLattice, SameShadow]
  simp only [PiLp.sub_apply, sub_eq_zero, and_assoc]

/-- The double points of the shadow of the curves `γ i`, read in the fundamental square
`[0, 1)²`: the points of the square over which, modulo `ℤ²`, two points of the curves lie at
different heights. -/
def crossingSet {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ico (0 : ℝ) 1 ∧ x.2 ∈ Ico (0 : ℝ) 1 ∧ ∃ (i j : Fin n) (s s' : ℝ),
    (∃ a : ℤ, γ i s 0 - x.1 = a) ∧ (∃ b : ℤ, γ i s 1 - x.2 = b) ∧
    SameShadow (γ i s) (γ j s') ∧ γ i s 2 ≠ γ j s' 2}

/-- The curves `γ i` of `ℝ³` project regularly to the plane modulo `ℤ²`: their shadows are
immersed, two points at different heights over the same point of the torus have linearly
independent shadow velocities, no three points at three different heights lie over the same
point, and the shadow has finitely many double points. -/
structure IsRegularCores {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The shadows of the curves are immersed. -/
  immersed : ∀ i s, shadow (deriv (γ i) s) ≠ 0
  /-- The double points of the shadow are transverse. -/
  transverse : ∀ i j s s', SameShadow (γ i s) (γ j s') → γ i s 2 ≠ γ j s' 2 →
    det (shadow (deriv (γ i) s)) (shadow (deriv (γ j) s')) ≠ 0
  /-- The shadow has no triple points. -/
  no_triple : ∀ i j k s s' s'', SameShadow (γ i s) (γ j s') → SameShadow (γ i s) (γ k s'') →
    γ i s 2 ≠ γ j s' 2 → γ i s 2 ≠ γ k s'' 2 → γ j s' 2 = γ k s'' 2
  /-- The shadow has finitely many double points. -/
  finite : (crossingSet γ).Finite

/-- A diagram upstairs: a family of bands modulo the lattice `ℤ² × 0` which is nowhere vertical
along its cores (the shadows of the two partial derivatives at the points `(s, 0)` are linearly
independent) and whose cores project regularly. -/
structure IsDiagram {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The maps are a family of bands modulo the lattice. -/
  isBandFamilyMod : IsBandFamilyMod gridLattice b
  /-- The bands are nowhere vertical along their cores. -/
  flat : ∀ i s,
    det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (shadow (fderiv ℝ (b i) (s, 0) (0, 1))) ≠ 0
  /-- The cores project regularly. -/
  regular : IsRegularCores fun i s => b i (s, 0)

/-- The affine chart `p ↦ q₀ + (p₀ u + p₁ v, η p₂)` of `ℝ³`: the first two axes go to the
vectors `u`, `v` of the plane and the third axis is scaled by `η`. -/
def skewChart (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q₀ + !₂[p 0 * u.1 + p 1 * v.1, p 0 * u.2 + p 1 * v.2, η * p 2]

/-- The family of bands `b` is in standard position at a crossing, for the chart
`skewChart q₀ u v η`: the chart is positively oriented and injective modulo the lattice on the
standard ball; the two bands of the standard crossing are lengthwise pieces of bands of `b`
modulo the lattice; in the chart cube the bands are the standard crossing; and the points of
the cores over the shadow of the cube lie in the cube, modulo the lattice. -/
structure IsStandardAt {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (q₀ : EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℝ) (η : ℝ) : Prop where
  /-- The two horizontal axes of the chart form a positive basis of the plane. -/
  det_pos : 0 < det u v
  /-- The vertical scale of the chart is positive. -/
  pos : 0 < η
  /-- The chart is injective modulo the lattice on the standard ball. -/
  injOn : ∀ p ∈ standardBall, ∀ q ∈ standardBall,
    skewChart q₀ u v η p - skewChart q₀ u v η q ∈ gridLattice → p = q
  /-- The upper band of the crossing is a lengthwise piece of a band, modulo the lattice. -/
  cross_over : ∃ (i : Fin n) (t₀ c e : ℝ), c ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
    ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * t, e * s) - skewChart q₀ u v η (overStrip (t, s)) ∈
      gridLattice
  /-- The lower band of the crossing is a lengthwise piece of a band, modulo the lattice. -/
  cross_under : ∃ (i : Fin n) (t₀ c e : ℝ), c ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
    ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * t, e * s) - skewChart q₀ u v η (underStrip (t, s)) ∈
      gridLattice
  /-- In the chart cube the bands are the standard crossing. -/
  inter : saturation gridLattice (bandSet b) ∩ skewChart q₀ u v η '' standardBall =
    skewChart q₀ u v η '' (crossingTangle ∩ standardBall)
  /-- The points of the cores over the shadow of the cube lie in the cube. -/
  column : ∀ i s, (∃ p ∈ standardBall, SameShadow (b i (s, 0)) (skewChart q₀ u v η p)) →
    b i (s, 0) ∈ saturation gridLattice (skewChart q₀ u v η '' standardBall)

end Shadow

end Skein
