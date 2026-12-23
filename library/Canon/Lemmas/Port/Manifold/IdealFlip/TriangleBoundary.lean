import Canon.Lemmas.Port.Manifold.IdealTriangulation.TriangleSymmetry
import Canon.Lemmas.Port.Topology.Plane.CollarImage
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The standard triangle as a Jordan domain

The standard triangle is carried to `ℂ` by the usual coordinates. Its interior is a Jordan domain,
and a connected part of its boundary away from the corners lies in one open side.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Port

/-- The coordinates of the Euclidean plane as real and imaginary part. -/
def planeToComplex : EuclideanPlane ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The standard triangle in `ℂ`. -/
def complexTriangle : Set ℂ := planeToComplex '' stdTriangle

/-- The interior of the triangle in `ℂ`. -/
def complexTriangleInterior : Set ℂ := planeToComplex '' stdTriangleInterior

/-- The interior of the triangle in `ℂ`. -/
lemma interior_complexTriangle : interior complexTriangle = complexTriangleInterior := by
  rw [complexTriangleInterior, ← interior_stdTriangle]
  exact (planeToComplex.toHomeomorph.image_interior stdTriangle).symm

/-- The open triangle is dense in the closed one. -/
lemma closure_complexTriangleInterior : closure complexTriangleInterior = complexTriangle := by
  have h : closure (interior stdTriangle) = closure stdTriangle :=
    convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
      ⟨(1 / 4 : ℝ) • EuclideanSpace.single 0 1 + (1 / 4 : ℝ) • EuclideanSpace.single 1 1, by
        rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩
  rw [interior_stdTriangle, isCompact_stdTriangle.isClosed.closure_eq] at h
  rw [complexTriangle, ← h]
  exact (planeToComplex.toHomeomorph.image_closure stdTriangleInterior).symm

/-- The interior of the triangle is a Jordan domain. -/
theorem isJordanDomain_complexTriangleInterior : IsJordanDomain complexTriangleInterior := by
  have hconv : Convex ℝ complexTriangle :=
    convex_stdTriangle.linear_image planeToComplex.toLinearEquiv.toLinearMap
  have hne : (interior complexTriangle).Nonempty := by
    rw [interior_complexTriangle]
    exact Nonempty.image _ ⟨(1 / 4 : ℝ) • EuclideanSpace.single 0 1 +
      (1 / 4 : ℝ) • EuclideanSpace.single 1 1, by norm_num [stdTriangleInterior]⟩
  have hcpt : IsCompact complexTriangle :=
    isCompact_stdTriangle.image planeToComplex.continuous
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hconv hne
    ((NormedSpace.isVonNBounded_iff ℝ).2 hcpt.isBounded)
  have hUc : Convex ℝ complexTriangleInterior := interior_complexTriangle ▸ hconv.interior
  refine ⟨interior_complexTriangle ▸ isOpen_interior,
    ⟨interior_complexTriangle ▸ hne, hUc.isPreconnected⟩,
    hcpt.isBounded.subset (interior_complexTriangle ▸ interior_subset),
    fun f hf h0 => hasLogOn_of_convex hUc hf.continuousOn h0,
    fun z => h z, h.continuous.comp continuous_subtype_val,
    h.injective.comp Subtype.val_injective, ?_⟩
  rw [(interior_complexTriangle ▸ isOpen_interior : IsOpen complexTriangleInterior).frontier_eq,
    closure_complexTriangleInterior, ← interior_complexTriangle,
    ← hcpt.isClosed.frontier_eq, ← hfr, frontier_closedBall _ one_ne_zero, range_comp']
  exact congrArg (h '' ·) Subtype.range_coe.symm

/-- A homeomorphism of the plane carries the closed disc onto the triangle. -/
lemma exists_homeomorph_complexTriangle : ∃ H : ℂ ≃ₜ ℂ,
    H '' ball 0 1 = complexTriangleInterior ∧ H '' closedBall 0 1 = complexTriangle ∧
      H '' sphere 0 1 = complexTriangle \ complexTriangleInterior := by
  have hconv : Convex ℝ complexTriangle :=
    convex_stdTriangle.linear_image planeToComplex.toLinearEquiv.toLinearMap
  have hcpt : IsCompact complexTriangle :=
    isCompact_stdTriangle.image planeToComplex.continuous
  obtain ⟨H, hi, hcl, hfr⟩ := exists_homeomorph_image_eq (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_closedBall) hconv
    (by
      rw [interior_complexTriangle]
      exact isJordanDomain_complexTriangleInterior.isConnected.nonempty)
    ((NormedSpace.isVonNBounded_iff ℝ).2 hcpt.isBounded)
  rw [interior_closedBall _ one_ne_zero, interior_complexTriangle] at hi
  rw [isClosed_closedBall.closure_eq, hcpt.isClosed.closure_eq] at hcl
  rw [frontier_closedBall _ one_ne_zero, hcpt.isClosed.frontier_eq, interior_complexTriangle] at hfr
  exact ⟨H, hi, hcl, hfr⟩

/-- A boundary point of the triangle that is no corner is on an open side. -/
lemma exists_mem_stdTriangleSide {z : EuclideanPlane} (hz : z ∈ stdTriangle \ stdTriangleInterior)
    (hv : ∀ j, z ≠ stdTriangleVertex j) : ∃ j, z ∈ stdTriangleSide j := by
  rcases mem_stdTriangle_cases hz.1 with h | h | ⟨j, h⟩
  exacts [absurd h hz.2, h, absurd h (hv j)]

/-- An open side is on the boundary. -/
lemma stdTriangleSide_subset_boundary (j : Fin 3) :
    stdTriangleSide j ⊆ stdTriangle \ stdTriangleInterior := fun z hz => by
  refine ⟨stdTriangleSide_subset j hz, fun ⟨i₀, i₁, i₂⟩ => ?_⟩
  rcases stdTriangleSide_coord hz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h.1, h.2.2]

/-- A corner is on the boundary. -/
lemma stdTriangleVertex_mem_boundary (j : Fin 3) :
    stdTriangleVertex j ∈ stdTriangle \ stdTriangleInterior :=
  ⟨stdTriangleVertex_mem j, fun h => by
    fin_cases j <;> simp [stdTriangleVertex, stdTriangleInterior] at h⟩

end Port
