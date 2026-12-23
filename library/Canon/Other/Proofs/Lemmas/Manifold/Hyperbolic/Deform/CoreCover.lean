import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Cochain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Forms

/-!
# Covers of the core region

The translates of finitely many small balls that cover the closed core, small enough that a ball
sees at most one horoball, and equivariant partitions of unity on them.

## Main results

* `Canon.IsCoreCover`
* `Canon.CoreCover.endIndices`
* `Canon.CoreCover.IsPartition`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The points outside every translate of the open horoballs `g i • {h i < height}`. -/
def closedCoreRegion (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (g : ι → SL(2, ℂ))
    (h : ι → ℝ) : Set UpperHalfSpace3 :=
  {p | ∀ (i : ι) (γ : Γ), ((g i)⁻¹ • γ • p).height ≤ h i}

/-- The translates of the balls of radius `r` about the centres `c` cover the closed core, and
two translates of the closed horoballs that come within `4 r` of one another are the same. -/
structure IsCoreCover (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (g : ι → SL(2, ℂ))
    (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) : Prop where
  radius_pos : 0 < r
  exists_mem_ball : ∀ p ∈ closedCoreRegion Γ g h, ∃ x : Γ × V, p ∈ ball (x.1 • c x.2) r
  eq_of_dist_le : ∀ (i j : ι) (γ δ : Γ) (p q : UpperHalfSpace3),
    h i ≤ ((g i)⁻¹ • γ • p).height → h j ≤ ((g j)⁻¹ • δ • q).height → dist p q ≤ 4 * r →
    i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height

namespace CoreCover

/-- The strip of width `r` just below the horoball `i`, where the core meets that end. -/
def endStrip (g : ι → SL(2, ℂ)) (h : ι → ℝ) (r : ℝ) (i : ι) : Set UpperHalfSpace3 :=
  {p | h i * Real.exp (-r) < ((g i)⁻¹ • p).height ∧ ((g i)⁻¹ • p).height < h i}

/-- The indices of the cells that meet the strip below the horoball `i`. -/
def endIndices (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (i : ι) :
    Set (Γ × V) :=
  {x | (cell g h c r x ∩ endStrip g h r i).Nonempty}

open EquivariantForm in
/-- An equivariant family of smooth functions in coordinates, the member of index `x` supported in
the ball of `x`, locally finite on the half-space, with sum one on the closed core. -/
structure IsPartition (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ)
    (χ : Γ × V → Space → ℝ) : Prop where
  contDiff : ∀ x, ContDiff ℝ ∞ (χ x)
  nonneg : ∀ x v, 0 ≤ χ x v
  hasCompactSupport : ∀ x, HasCompactSupport (χ x)
  tsupport_subset : ∀ x, tsupport (χ x) ⊆ toEuclidean '' ball (x.1 • c x.2) r
  translate : ∀ (γ : Γ) (x : Γ × V) (p : UpperHalfSpace3),
    χ (γ * x.1, x.2) (γ • p).toEuclidean = χ x p.toEuclidean
  finite_meeting : ∀ K, IsCompact K → K ⊆ upperHalf →
    {x | (tsupport (χ x) ∩ K).Nonempty}.Finite
  finsum_eq_one : ∀ p ∈ closedCoreRegion Γ g h, ∑ᶠ x, χ x p.toEuclidean = 1

end CoreCover

end Canon

end
