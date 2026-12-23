/-
Exact fields on three-space with one zero, which are flat along a ray.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Manifold.Orientation.Euclidean

/-!
# Handles

A handle is an exact field on `ℝ³` with one zero, at the origin. The field is flat near a ray from
the origin, and its length grows from zero to one along this ray. Far from the origin the lines near
the plane `p 2 = 0` run through a flat neck, and then through a region in which the circles about
the axis grow exponentially.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsRayProfile`: the length of the field along the ray.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatRay`: flat coordinates near a ray.
* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap`: coordinates along the field.
* `SeibergWitten.HeegaardPlug.Handle`: handles.
-/

open Complex Filter Manifold Set SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length `k` and the rate `m` of a field along a ray that starts at a zero, at which the length
vanishes to the third order. From the length one on the field is constant. -/
structure IsRayProfile (l : ℝ) (k m : ℝ → ℝ) : Prop where
  contDiff_length : ContDiff ℝ ∞ k
  contDiff_rate : ContDiff ℝ ∞ m
  odd (t : ℝ) : k (-t) = -k t
  eventually_eq : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 (0 : ℝ), k t = c * t ^ 3
  pos (t : ℝ) (ht : 0 < t) : 0 < k t
  eq_of_le (t : ℝ) (ht : l - 1 ≤ t) : k t = 1 ∧ m t = 0
  deriv_mem_Icc (t : ℝ) : deriv k t ∈ Icc 0 (m t / 4)
  rate_eq_one (t : ℝ) (ht : k t < 1) : m t = 1

/-- The unit ball and a tube of length `l` about a ray. -/
def rayDomain (l δ : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} ∪ {p | p.1.re ∈ Ioo 0 l ∧ |p.1.im| < δ ∧ |p.2| < δ}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- In the coordinates `f` on the unit ball and a tube about a ray the metric is flat, up to the
factor `ρ` for lengths, and the field is `σ` times `(k, (m - k') y, -m z)`. -/
structure ExactField.IsFlatRay (F : ExactField o) (σ ρ l δ : ℝ) (k m : ℝ → ℝ)
    (f : ℂ × ℝ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f (rayDomain l δ)
  mfderiv_apply (p : ℂ × ℝ) (hp : p ∈ rayDomain l δ) (v : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v = F.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p)
  field_apply (p : ℂ × ℝ) (hp : p ∈ rayDomain l δ) : F.field (f p) =
    σ • ![k p.1.re, (m p.1.re - deriv k p.1.re) * p.1.im, -(m p.1.re * p.2)]

/-- Near the point `p` the map `n` runs along the field, which has length one there, forwards for
`τ = 1` and backwards for `τ = -1`. The quarter turn about the field takes the direction `1` to `ν`,
and the two-form is the area. -/
structure ExactField.IsLineMap (F : ExactField o) (τ : ℝ) (ν : ℂ) (n : ℂ × ℝ → M) (p : ℂ × ℝ) :
    Prop where
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p
  dotProduct_self : F.field (n p) ⬝ᵥ F.field (n p) = 1
  mfderiv_apply : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((0 : ℂ), (1 : ℝ)) =
    τ • F.vector (F.field (n p)) (n p)
  leftMul_apply :
    let D (v : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) := (0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (v, (0 : ℝ)))
    leftMul F.isFrame F.field (n p) (D 1) = D ν
  extDeriv_apply : extDeriv (𝓡 3) F.form (n p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((1 : ℂ), (0 : ℝ)),
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (Complex.I, (0 : ℝ))] = 1

end

/-- The point with the coordinates `p`. -/
def spacePoint (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.re, p.1.im, p.2]

/-- The point at the distance `R t` from the axis on the line number `z`, if the period is `w`. -/
def neckPoint (w : ℝ) (R : ℝ → ℝ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (R p.2 * exp (2 * π * p.1.re / w * Complex.I), w * p.1.im / (π * R p.2 ^ 2))

/-- A handle: an exact field on `ℝ³` with one zero, at the origin. A function increases along the
field, and along the field of a linear zero. The plane `p 2 = 0` is invariant. The flat neck has the
circumference `w` and the length `d`. -/
structure Handle (w d : ℝ) extends ExactField (Manifold.Orientation.euclidean 3) where
  /-- The length of the tube about the ray. -/
  tubeLength : ℝ
  /-- The width of the tube. -/
  tubeWidth : ℝ
  /-- The radius of a ball outside which the form is that of a linear zero. -/
  core : ℝ
  /-- The length of the field on the ray. -/
  speed : ℝ → ℝ
  /-- The rate at which the lines leave the ray. -/
  rate : ℝ → ℝ
  /-- The distance from the axis along the neck. -/
  radius : ℝ → ℝ
  /-- The factor by which the neck is wider than at its beginning. -/
  stretch : ℝ → ℝ
  one_lt_tubeLength : 1 < tubeLength
  tubeWidth_pos : 0 < tubeWidth
  isRayProfile : IsRayProfile tubeLength speed rate
  isFlatRay : toExactField.IsFlatRay 1 1 tubeLength tubeWidth speed rate spacePoint
  exists_rise : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ h ∧ ∀ p, p ≠ 0 →
    0 < fderiv ℝ h p (toExactField.vector (field p) p) ∧ 0 < fderiv ℝ h p !₂[p 0, p 1, -2 * p 2]
  vector_apply_two (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 = 0) :
    (show EuclideanSpace ℝ (Fin 3) from toExactField.vector (field p) p) 2 = 0
  axis (s : ℝ) (hs : 0 < s) : ∃ c : ℝ, 0 < c ∧
    toExactField.vector (field (spacePoint (s, 0))) (spacePoint (s, 0)) =
      c • EuclideanSpace.single 0 (1 : ℝ)
  eventually_dotProduct_self (s : ℝ) (hs : tubeLength - 1 < s) :
    ∀ᶠ p in 𝓝 (spacePoint (s, 0)), field p ⬝ᵥ field p = 1
  dotProduct_self (p : EuclideanSpace ℝ (Fin 3)) (hp : core ≤ ‖p‖) : field p ⬝ᵥ field p = 1
  form_apply (p : EuclideanSpace ℝ (Fin 3)) (hp : core ≤ ‖p‖) (v : EuclideanSpace ℝ (Fin 3)) :
    form p (fun _ => v) = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2
  contDiff_radius : ContDiff ℝ ∞ radius
  deriv_radius_pos (t : ℝ) : 0 < deriv radius t
  le_radius (t : ℝ) (ht : 0 ≤ t) : core ≤ radius t
  tendsto_radius : Tendsto radius atTop atTop
  contDiff_stretch : ContDiff ℝ ∞ stretch
  stretch_pos (t : ℝ) : 0 < stretch t
  stretch_eq_one (t : ℝ) (ht : t ≤ d) : stretch t = 1
  deriv_stretch (t : ℝ) (ht : d + 1 ≤ t) : deriv stretch t = stretch t
  isLineMap (z : ℂ) (t : ℝ) (ht : 0 < t) (hz : |z.im| ≤ stretch t ^ 2) :
    toExactField.IsLineMap 1 (stretch t ^ 2 * Complex.I) (neckPoint w radius) (z, t)

/-- The only zero of a handle is the origin. -/
theorem Handle.eq_zero {w d : ℝ} (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : H.field p = 0) : p = 0 := by
  obtain ⟨h, -, h1⟩ := H.exists_rise
  by_contra h0
  have h2 := (h1 p h0).1
  have h3 : H.vector (H.field p) p = 0 := by simp [ExactField.vector, hp]
  rw [h3] at h2
  exact h2.ne' (map_zero (fderiv ℝ h p))

end SeibergWitten.HeegaardPlug
