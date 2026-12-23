import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry
import Canon.Other.Proofs.Lemmas.Topology.Plane.CollarImage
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

namespace Canon

/-- The coordinates of the Euclidean plane as real and imaginary part. -/
def planeToComplex : EuclideanPlane ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The coordinates in terms of real and imaginary part. -/
lemma planeToComplex_apply (z : EuclideanPlane) :
    planeToComplex z = z 0 + z 1 * Complex.I := by
  rw [planeToComplex, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← Complex.orthonormalBasisOneI.sum_repr_symm, Fin.sum_univ_two]
  simp

/-- The area of two vectors in coordinates. -/
lemma planeWedge_planeToComplex (v w : EuclideanPlane) :
    planeWedge (planeToComplex v) (planeToComplex w) = v 0 * w 1 - w 0 * v 1 := by
  simp [planeWedge, planeToComplex_apply, Complex.mul_im]
  ring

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

/-- The boundary of the open triangle in `ℂ`. -/
lemma frontier_complexTriangleInterior :
    frontier complexTriangleInterior = planeToComplex '' (stdTriangle \ stdTriangleInterior) := by
  rw [isJordanDomain_complexTriangleInterior.isOpen.frontier_eq, closure_complexTriangleInterior,
    complexTriangle, complexTriangleInterior, image_sdiff planeToComplex.injective]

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

/-- A connected set in the two open sides other than the `k`-th with the corner `k + 1` in its
closure lies in the side `k + 1`. -/
lemma subset_side_succ {k : Fin 3} {C : Set EuclideanPlane} (hC : IsPreconnected C)
    (hsub : C ⊆ stdTriangleSide (k + 1) ∪ stdTriangleSide (k + 2))
    (hcl : stdTriangleVertex (k + 1) ∈ closure C) : C ⊆ stdTriangleSide (k + 1) := by
  set g : EuclideanPlane → ℝ := fun z => stdTriangleCoord (k + 1) z - stdTriangleCoord k z
  have hg : Continuous g :=
    (continuous_stdTriangleCoord _).sub (continuous_stdTriangleCoord _)
  have hne : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 + 1 = k ∧ k ≠ k + 1 + 1 :=
    (show ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 + 1 = k ∧ k ≠ k + 1 + 1 by
      decide) k
  have hpos : ∀ z ∈ stdTriangleSide (k + 1), 0 < g z := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := (sidePath_image (k + 1)).symm.subset hz
    simp only [g, stdTriangleCoord_sidePath, if_neg (Ne.symm hne.1), if_neg hne.2.2.2.2, if_true]
    linarith [hs.2]
  have hneg : ∀ z ∈ stdTriangleSide (k + 2), g z < 0 := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := (sidePath_image (k + 2)).symm.subset hz
    simp only [g, stdTriangleCoord_sidePath, if_neg hne.2.2.1, if_neg (Ne.symm hne.2.1),
      hne.2.2.2.1, if_neg hne.1, if_true]
    linarith [hs.1]
  intro z hz
  refine (hsub hz).resolve_right fun hz' => ?_
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hcl {w | 0 < g w} (isOpen_lt continuous_const hg)
    (by
      show 0 < g (stdTriangleVertex (k + 1))
      rw [show stdTriangleVertex (k + 1) = sidePath (k + 1) 0 by simp [sidePath]]
      simp only [g, stdTriangleCoord_sidePath, if_neg (Ne.symm hne.1), if_neg hne.2.2.2.2, if_true]
      norm_num)
  obtain ⟨w, hw, hw0⟩ := hC.intermediate_value hz hyC hg.continuousOn
    ⟨(hneg z hz').le, le_of_lt hy⟩
  rcases hsub hw with h | h
  · exact (hpos w h).ne' hw0
  · exact (hneg w h).ne hw0

/-- A connected set in the two open sides other than the `k`-th with the corner `k` in its closure
lies in the side `k + 2`. -/
lemma subset_side_pred {k : Fin 3} {C : Set EuclideanPlane} (hC : IsPreconnected C)
    (hsub : C ⊆ stdTriangleSide (k + 1) ∪ stdTriangleSide (k + 2))
    (hcl : stdTriangleVertex k ∈ closure C) : C ⊆ stdTriangleSide (k + 2) := by
  set g : EuclideanPlane → ℝ := fun z => stdTriangleCoord k z - stdTriangleCoord (k + 1) z
  have hg : Continuous g :=
    (continuous_stdTriangleCoord _).sub (continuous_stdTriangleCoord _)
  have hne : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 + 1 = k ∧ k ≠ k + 1 + 1 :=
    (show ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 + 1 = k ∧ k ≠ k + 1 + 1 by
      decide) k
  have hneg : ∀ z ∈ stdTriangleSide (k + 1), g z < 0 := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := (sidePath_image (k + 1)).symm.subset hz
    simp only [g, stdTriangleCoord_sidePath, if_neg (Ne.symm hne.1), if_neg hne.2.2.2.2, if_true]
    linarith [hs.2]
  have hpos : ∀ z ∈ stdTriangleSide (k + 2), 0 < g z := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := (sidePath_image (k + 2)).symm.subset hz
    simp only [g, stdTriangleCoord_sidePath, if_neg hne.2.2.1, if_neg (Ne.symm hne.2.1),
      hne.2.2.2.1, if_neg hne.1, if_true]
    linarith [hs.1]
  intro z hz
  refine (hsub hz).resolve_left fun hz' => ?_
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hcl {w | 0 < g w} (isOpen_lt continuous_const hg)
    (by
      show 0 < g (stdTriangleVertex k)
      rw [show stdTriangleVertex k = sidePath k 0 by simp [sidePath]]
      simp only [g, stdTriangleCoord_sidePath, if_neg hne.1, if_true]
      norm_num)
  obtain ⟨w, hw, hw0⟩ := hC.intermediate_value hz hyC hg.continuousOn
    ⟨(hneg z hz').le, le_of_lt hy⟩
  rcases hsub hw with h | h
  · exact (hneg w h).ne hw0
  · exact (hpos w h).ne' hw0

end Canon
