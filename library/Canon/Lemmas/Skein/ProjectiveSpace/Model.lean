/-
Real projective three-space as a union of two solid tori and as a line bundle over the
projective plane: the maps of the model.
-/
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Manifold.ModelChangeEuclidean
import Canon.Skein.Algebra
import Canon.Skein.Cable
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Real projective three-space: the model

Real projective three-space is `Manifold3.SphereQuotient Quaternion.signSubgroup`, the quotient
of the unit sphere of `ℝ⁴` by the antipodal map, with the projection
`Manifold3.projectiveCover`.  Write a point of `ℝ⁴` as `(z, w)` with `z = x₀ + i x₁` and
`w = x₂ + i x₃`.  This file contains only definitions: the maps through which the Kauffman
bracket skein module of projective space is computed.

## Main definitions

* `Skein.RP3.Space`: real projective three-space; `Skein.RP3.point v`: the point `[v]`.
* `Skein.RP3.coreA`, `Skein.RP3.coreB`: the circles `w = 0` and `z = 0`;
  `Skein.RP3.solidA`, `Skein.RP3.solidB`: the solid tori `|w| ≤ |z|` and `|z| ≤ |w|` around them.
* `Skein.RP3.torusChart`: the map of the thickened torus onto the complement of the two circles,
  `((l, m), t) ↦ [cos θ · a, sin θ · a / m]` with `a² = l` and `θ = π / 4 + arctan t / 2`.  The
  curve `m = 1` at the level `t` is a longitude of `solidA`, the curve `l = 1` is a meridian of
  it, and `t → -∞` is the core `coreA`.
* `Skein.RP3.coreBand`, `Skein.RP3.coreLink`, `Skein.RP3.coreCable k`: the band
  `(s, u) ↦ [cos (π u / 8) e^{iπs}, sin (π u / 8) e^{iπs}]` around `coreA`, swept out by the
  longitudes, the framed knot it sweeps out, and its parallel cables.
* `Skein.RP3.modelOrientation`: the orientation of projective space used with `torusChart`.
* `Skein.RP3.basePoint`: the point `[0, 0, 0, 1]`; `Skein.RP3.punctured`: its complement;
  `Skein.RP3.Plane`: the projective plane over the half-plane model;
  `Skein.RP3.proj`, `Skein.RP3.sect`: the projection `[x₀, x₁, x₂, x₃] ↦ [x₀, x₁, x₂]` of the
  punctured projective space onto the plane, and its section `[v] ↦ [v, 0]`.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- Real projective three-space: the quotient of the unit sphere of `ℝ⁴` by the antipodal map. -/
abbrev Space : Type := Manifold3.SphereQuotient Quaternion.signSubgroup

/-- The point of the unit sphere on the ray of a vector of `ℝ⁴`; for the zero vector, the first
basis vector. -/
def unitize (v : EuclideanSpace ℝ (Fin 4)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The point `[v]` of projective space on the line of a nonzero vector `v` of `ℝ⁴`. -/
def point (v : EuclideanSpace ℝ (Fin 4)) : Space :=
  Manifold3.projectiveCover (unitize v)

/-- The vector `(cos θ · a, sin θ · b)` of `ℝ⁴ = ℂ²`, for `a`, `b` on the unit circle. -/
def torusVec (θ : ℝ) (a b : Circle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * (a : ℂ).re, Real.cos θ * (a : ℂ).im,
    Real.sin θ * (b : ℂ).re, Real.sin θ * (b : ℂ).im]

/-- The colatitude `π / 4 + arctan t / 2` of the level `t`: an increasing diffeomorphism of the
line onto the interval `(0, π / 2)`. -/
def angle (t : ℝ) : ℝ :=
  Real.pi / 4 + Real.arctan t / 2

/-- A square root on the unit circle: `exp (i arg l / 2)`. -/
def circleSqrt (l : Circle) : Circle :=
  Circle.exp (Complex.arg (l : ℂ) / 2)

/-- The chart of the thickened torus in projective space:
`((l, m), t) ↦ [cos θ · a, sin θ · a / m]` with `a² = l` and `θ = angle t`.  The two square roots
of `l` give antipodal points, so the value does not depend on the choice. -/
def torusChart (x : (Circle × Circle) × ℝ) : Space :=
  point (torusVec (angle x.2) (circleSqrt x.1.1) (circleSqrt x.1.1 / x.1.2))

/-- The circle `w = 0` of projective space. -/
def coreA : Set Space :=
  Manifold3.projectiveCover '' {x | (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
    (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}

/-- The circle `z = 0` of projective space. -/
def coreB : Set Space :=
  Manifold3.projectiveCover '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
    (x : EuclideanSpace ℝ (Fin 4)) 1 = 0}

/-- The solid torus `|w| ≤ |z|` of projective space, around the circle `w = 0`. -/
def solidA : Set Space :=
  Manifold3.projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The solid torus `|z| ≤ |w|` of projective space, around the circle `z = 0`. -/
def solidB : Set Space :=
  Manifold3.projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The band around the circle `w = 0` swept out by the longitudes of the torus chart:
`(s, u) ↦ [cos (π u / 8) e^{iπs}, sin (π u / 8) e^{iπs}]`. -/
def coreBand (p : ℝ × ℝ) : Space :=
  point (torusVec (Real.pi / 8 * p.2) (Circle.exp (Real.pi * p.1)) (Circle.exp (Real.pi * p.1)))

/-- The band around the circle `w = 0`, as a family of one band. -/
def coreBands : Fin 1 → ℝ × ℝ → Space :=
  fun _ => coreBand

/-- The framed knot swept out by the band around the circle `w = 0`. -/
def coreLink : FramedLink (𝓡 3) Space :=
  FramedLink.ofSet (𝓡 3) (bandSet coreBands)

/-- The framed link of `k` parallel copies of the framed knot around the circle `w = 0`. -/
def coreCable (k : ℕ) : FramedLink (𝓡 3) Space :=
  cable (𝓡 3) coreBands fun _ => k

/-- The orientation of projective space for which the torus chart preserves orientation. -/
def modelOrientation : Manifold.Orientation (𝓡 3) Space :=
  Manifold3.projectiveOrientation

/-- The point `[0, 0, 0, 1]` of projective space, a point of the circle `z = 0`. -/
def basePoint : Space :=
  point (EuclideanSpace.single 3 1)

/-- The last coordinate of the unit vector on the ray of a vector with last coordinate `0`. -/
theorem unitize_apply_three {v : EuclideanSpace ℝ (Fin 4)} (hv : v 3 = 0) :
    (unitize v : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  unfold unitize
  split_ifs with h
  · simp
  · simp [hv]

/-- The last basis vector is a unit vector. -/
theorem unitize_single_three :
    (unitize (EuclideanSpace.single 3 1) : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 := by
  have h : (EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h0
    simp at this
  unfold unitize
  rw [dif_neg h]
  simp

/-- A point `[v]` with last coordinate `0` is not the point `[0, 0, 0, 1]`. -/
theorem point_ne_basePoint {v : EuclideanSpace ℝ (Fin 4)} (hv : v 3 = 0) : point v ≠ basePoint := by
  intro h
  have h3 := unitize_apply_three hv
  have h4 : (unitize (EuclideanSpace.single 3 1) : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by
    rw [unitize_single_three]
    simp
  rcases Manifold3.projectiveCover_eq_iff.1 h with h1 | h1
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) h1
    simp only at h2
    linarith
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) h1
    simp only [coe_neg_sphere, PiLp.neg_apply] at h2
    linarith

/-- Projective space without the point `[0, 0, 0, 1]`. -/
def punctured : TopologicalSpace.Opens Space :=
  ⟨{basePoint}ᶜ, isOpen_compl_singleton⟩

/-- The real projective plane, charted over the half-plane. -/
abbrev Plane : Type := Manifold.OverHalfSpace 2 (FinRealProjectiveSpace 2)

/-- The point `[v]` of the projective plane on the line of a nonzero vector `v` of `ℝ³`; for the
zero vector, the point `[1, 0, 0]`. -/
def planePoint (v : EuclideanSpace ℝ (Fin 3)) : Plane :=
  if h : v = 0 then
    Projectivization.mk ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) (by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      simp at this)
  else Projectivization.mk ℝ v h

/-- A unit vector of `ℝ⁴` over a point of projective space. -/
def lift (y : Space) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Function.surjInv Manifold3.projectiveCover_surjective y

/-- The projection `[x₀, x₁, x₂, x₃] ↦ [x₀, x₁, x₂]` of the punctured projective space onto the
projective plane. -/
def proj (y : punctured) : Plane :=
  planePoint !₂[(lift y.1 : EuclideanSpace ℝ (Fin 4)) 0, (lift y.1 : EuclideanSpace ℝ (Fin 4)) 1,
    (lift y.1 : EuclideanSpace ℝ (Fin 4)) 2]

/-- A nonzero vector of `ℝ³` on the line `l`. -/
def planeRep (l : Plane) : EuclideanSpace ℝ (Fin 3) :=
  Projectivization.rep (show Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) from l)

/-- The section `[v] ↦ [v, 0]` of the projection onto the projective plane; its image is the
projective plane `x₃ = 0` of projective space. -/
def sect (l : Plane) : punctured :=
  ⟨point !₂[planeRep l 0, planeRep l 1, planeRep l 2, 0], point_ne_basePoint (by simp)⟩

end Skein.RP3
