/-
Planar surfaces in the four-ball bounded by parallels of a framed knot.
-/
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Planar surfaces bounded by parallels

The data of a planar surface in `B⁴` which meets the unit sphere transversally in `2r + 1`
parallels of a framed knot, `r + 1` of them running one way and `r` the other: an embedding into
`ℝ⁴` of the two-sphere less that many open discs.

## Main definitions

* `TopologicalFour.PlanarSurface T`: the data, for a tube `T`.
* `TopologicalFour.PlanarSurface.domain`: the sphere less the open discs.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace TopologicalFour

/-- A planar surface in the four-ball bounded by `2r + 1` parallels in the tube `T`, given on the
sphere less the open discs `disc j '' ball 0 1`.  The boundary of the disc `j` goes to the parallel
through `z j` with its parameter, and `r + 1` of the discs preserve the orientation of the
sphere. -/
structure PlanarSurface {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) where
  /-- Half the number of parallels, rounded down. -/
  r : ℕ
  /-- The points of the meridian disc through which the parallels pass. -/
  z : Fin (2 * r + 1) → ℂ
  /-- The parallels are distinct. -/
  z_injective : Injective z
  /-- The parallels lie in the open tube. -/
  norm_z_lt : ∀ j, ‖z j‖ < 1
  /-- The discs removed from the sphere. -/
  disc : Fin (2 * r + 1) → EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- The discs are injective. -/
  disc_injective : ∀ j, Injective (disc j)
  /-- The discs are local diffeomorphisms. -/
  disc_localDiffeo : ∀ j a, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (disc j) a
  /-- The closed discs are disjoint. -/
  disjoint_disc : Pairwise (Disjoint on fun j => disc j '' closedBall 0 1)
  /-- The surface. -/
  toFun : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 4)
  /-- It is a smooth immersion near the sphere less the discs. -/
  eventually_immersion : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (∀ j, p ∉ disc j '' ball 0 1) → ∀ᶠ x in 𝓝 p,
      ContMDiffAt (𝓡 2) (𝓡 4) ∞ toFun x ∧ Injective (mfderiv (𝓡 2) (𝓡 4) toFun x)
  /-- It is injective on the sphere less the discs. -/
  injOn : InjOn toFun {p | ∀ j, p ∉ disc j '' ball 0 1}
  /-- It lies in the ball. -/
  norm_le : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (∀ j, p ∉ disc j '' ball 0 1) → ‖toFun p‖ ≤ 1
  /-- It meets the boundary sphere only in its boundary. -/
  mem_sphere_of_norm_eq : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    (∀ j, p ∉ disc j '' ball 0 1) → ‖toFun p‖ = 1 → ∃ j, p ∈ disc j '' sphere 0 1
  /-- Each circle goes to its parallel, with the parameter of the tube. -/
  toFun_disc : ∀ j (θ : ℝ), toFun (disc j !₂[Real.cos θ, Real.sin θ]) = T 0 (θ, z j)
  /-- It meets the boundary sphere transversally. -/
  inner_neg : ∀ j (a : EuclideanSpace ℝ (Fin 2)), ‖a‖ = 1 →
    ⟪toFun (disc j a), fderiv ℝ (toFun ∘ disc j) a a⟫_ℝ < 0
  /-- The parallels running one way. -/
  positive : Finset (Fin (2 * r + 1))
  /-- There are `r + 1` of them. -/
  card_positive : positive.card = r + 1
  /-- An orientation of the sphere. -/
  orientation : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- The discs of these parallels preserve it. -/
  preserves : ∀ j ∈ positive, (Manifold.Orientation.euclidean 2).Preserves orientation (disc j)
  /-- The other discs reverse it. -/
  reverses : ∀ j ∉ positive, (Manifold.Orientation.euclidean 2).Reverses orientation (disc j)

/-- The sphere less the open discs, which is the surface's source. -/
def PlanarSurface.domain {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (S : PlanarSurface T) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | ∀ j, p ∉ S.disc j '' ball 0 1}

/-- The domain is closed. -/
theorem PlanarSurface.isClosed_domain
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K} (S : PlanarSurface T) : IsClosed S.domain := by
  have h : S.domain = ⋂ j, (S.disc j '' ball 0 1)ᶜ := by ext; simp [domain]
  rw [h]
  refine isClosed_iInter fun j => IsOpen.isClosed_compl ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨Φ, haΦ, hΦ⟩ := S.disc_localDiffeo j a
  refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter isOpen_ball) inter_subset_left).mem_nhds ⟨a, ⟨haΦ, ha⟩, (hΦ haΦ).symm⟩) ?_
  rintro _ ⟨b, ⟨hbΦ, hb⟩, rfl⟩
  exact ⟨b, hb, hΦ hbΦ⟩

end TopologicalFour
