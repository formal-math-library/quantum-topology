/-
The faces of a smooth ideal triangulation in the coordinates adapted to their sides.
-/
import Canon.Lemmas.Surface.Cut.Ungluing
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The faces of a smooth ideal triangulation in adapted coordinates

A smooth ideal triangulation (`Surface.IdealTriangulation.IsSmooth`) is given face by face in the
affine parametrisation `Surface.planeToTriangle` of the triangle.  Around a side `k` of a face
the coordinates adapted to that side (`Surface.sideCoord k`: the height above the side, then the
position along it) are more convenient: the side is the line of height zero and the face lies
above it.  This file restates the smoothness of a face in these coordinates.

## Main definitions

* `Surface.sideDomain k`: the adapted coordinates of the points of the ideal triangle.
* `Surface.sideToPlane k`: the change from the coordinates adapted to the side `k` to the
  coordinates of `Surface.planeToTriangle`.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.contMDiffOn_sideFace`: a face of a smooth ideal
  triangulation, read in adapted coordinates, is smooth up to the sides.
* `Surface.IdealTriangulation.IsSmooth.bijective_mfderivWithin_sideFace`: its differential is
  bijective at every point, side points included.
* `Surface.IdealTriangulation.IsSmooth.isLocalDiffeomorphAt_sideFace`: at the coordinates of an
  interior point of the triangle it is a local diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Surface

/-- The coordinates adapted to the side `k` of the points of the ideal triangle. -/
def sideDomain (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sidePoint k ⁻¹' idealTriangle

/-- The change of coordinates from the coordinates adapted to the side `k` to the coordinates of
the affine parametrisation `Surface.planeToTriangle`. -/
def sideToPlane (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sidePoint k v 1, sidePoint k v 2]

/-- The barycentric coordinates of the point with given adapted coordinates add up to one. -/
theorem sidePoint_sum (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sidePoint k v 0 + sidePoint k v 1 + sidePoint k v 2 = 1 := by
  fin_cases k <;> simp [sidePoint] <;> ring

/-- The affine parametrisation at the changed coordinates is the point with the given adapted
coordinates. -/
theorem planeToTriangle_sideToPlane (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (sideToPlane k v) = sidePoint k v := by
  have hs := sidePoint_sum k v
  funext i
  fin_cases i
  · change 1 - sideToPlane k v 0 - sideToPlane k v 1 = sidePoint k v 0
    simp only [sideToPlane, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · change sideToPlane k v 0 = sidePoint k v 1
    simp [sideToPlane]
  · change sideToPlane k v 1 = sidePoint k v 2
    simp [sideToPlane]

/-- The adapted coordinates of the point given by the changed coordinates are the given ones. -/
theorem sideCoord_planeToTriangle_sideToPlane (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    sideCoord k (planeToTriangle (sideToPlane k v)) = v := by
  rw [planeToTriangle_sideToPlane, sideCoord_sidePoint]

/-- The change of coordinates `Surface.sideToPlane` is smooth. -/
theorem contDiff_sideToPlane (k : Fin 3) : ContDiff ℝ ∞ (sideToPlane k) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => sidePoint k v j := by
    intro j
    unfold sidePoint
    split_ifs <;> fun_prop
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [sideToPlane] using h 1
  · simpa [sideToPlane] using h 2

/-- A point of `Surface.edgeRegion` of non-negative height is the system of adapted coordinates
of a point of the ideal triangle. -/
theorem mem_sideDomain_of_mem_edgeRegion (k : Fin 3) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ edgeRegion) (h0 : 0 ≤ v 0) : v ∈ sideDomain k :=
  (sidePoint_mem_idealTriangle hv h0 k).1

/-- The height of a system of adapted coordinates of a point of the ideal triangle is
non-negative. -/
theorem nonneg_of_mem_sideDomain {k : Fin 3} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ sideDomain k) : 0 ≤ v 0 := by
  have h := idealTriangle_nonneg hv (k + 2)
  rwa [sidePoint_add_two] at h

/-- Near a point of `Surface.edgeRegion`, the adapted coordinates of the points of the ideal
triangle are the points of non-negative height. -/
theorem sideDomain_eventuallyEq (k : Fin 3) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ edgeRegion) :
    sideDomain k =ᶠ[𝓝 v] {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0} := by
  filter_upwards [isOpen_edgeRegion.mem_nhds hv] with w hw
  exact propext ⟨fun h => nonneg_of_mem_sideDomain h,
    fun h => mem_sideDomain_of_mem_edgeRegion k hw h⟩

namespace IdealTriangulation

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation I S}

/-- A face of a smooth ideal triangulation, read in the coordinates adapted to one of its sides,
is smooth on the coordinates of the ideal triangle, sides included. -/
theorem IsSmooth.contMDiffOn_sideFace (h : lam.IsSmooth I o) (f : F) (k : Fin 3) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (lam.sideFace f k) (sideDomain k) := by
  obtain ⟨hdim, hf⟩ := h
  obtain ⟨g, hg, hsm, -⟩ := hf f
  have hmaps : ∀ v ∈ sideDomain k, sideToPlane k v ∈ planeToTriangle ⁻¹' idealTriangle := by
    intro v hv
    change planeToTriangle (sideToPlane k v) ∈ idealTriangle
    rw [planeToTriangle_sideToPlane]
    exact hv
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (g ∘ sideToPlane k)
      (sideDomain k) :=
    hsm.comp (contDiff_sideToPlane k).contMDiff.contMDiffOn hmaps
  refine h1.congr fun v hv => ?_
  rw [Function.comp_apply, hg (sideToPlane k v) (hmaps v hv), lam.sideFace_of_mem f k hv]
  congr 1
  exact Subtype.ext (planeToTriangle_sideToPlane k v).symm

/-- The differential of a face of a smooth ideal triangulation, read in the coordinates adapted
to one of its sides, is bijective at the coordinates of every point of the ideal triangle, side
points included. -/
theorem IsSmooth.bijective_mfderivWithin_sideFace (h : lam.IsSmooth I o) (f : F) (k : Fin 3)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain k) :
    Function.Bijective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (lam.sideFace f k)
      (sideDomain k) v) := by
  have hsf := h.contMDiffOn_sideFace f k
  obtain ⟨hdim, hf⟩ := h
  obtain ⟨g, hg, hsm, hb⟩ := hf f
  have hfin : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  set P : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle with hP
  set p : EuclideanSpace ℝ (Fin 2) := sideToPlane k v with hp_def
  have hp : p ∈ P := by
    change planeToTriangle (sideToPlane k v) ∈ idealTriangle
    rw [planeToTriangle_sideToPlane]
    exact hv
  obtain ⟨b, hb1, -⟩ := hb p hp
  set A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => sideCoord k (planeToTriangle q) with hA_def
  have hAp : A p = v := sideCoord_planeToTriangle_sideToPlane k v
  have hAmaps : P ⊆ A ⁻¹' sideDomain k := by
    intro q hq
    change sidePoint k (sideCoord k (planeToTriangle q)) ∈ idealTriangle
    rw [sidePoint_sideCoord k (idealTriangle_sum hq k)]
    exact hq
  have hgA : ∀ q ∈ P, g q = (lam.sideFace f k ∘ A) q := by
    intro q hq
    rw [Function.comp_apply, hg q hq, lam.sideFace_of_mem f k (hAmaps hq)]
    congr 1
    exact Subtype.ext (sidePoint_sideCoord k (idealTriangle_sum hq k)).symm
  have hAsm : ContDiff ℝ ∞ A := (isPosAffine_sideCoord_planeToTriangle' k).contDiff ∞
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g P p =
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (lam.sideFace f k) (sideDomain k)
        (A p)).comp (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) A P p) := by
    rw [mfderivWithin_congr hgA (hgA p hp)]
    exact mfderivWithin_comp p
      ((hsf (A p) (hAmaps hp)).mdifferentiableWithinAt (by simp))
      (hAsm.contMDiff.mdifferentiableWithinAt (by simp)) hAmaps
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I
    (lam.sideFace f k) (sideDomain k) v
  let b' : Basis (Fin 2) ℝ E' := b
  have hrange : ∀ i, b' i ∈ LinearMap.range (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E') := by
    intro i
    refine ⟨mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) A P p
      (EuclideanSpace.single i (1 : ℝ)), ?_⟩
    change _ = b i
    rw [hb1 i, hchain, hAp]
    rfl
  have htop : LinearMap.range (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E') = ⊤ := by
    rw [eq_top_iff, ← b'.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hrange i
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.1 htop
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ E' := by
    rw [finrank_euclideanSpace_fin, hdim]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
    (f := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E'))).2 hsurj, hsurj⟩

/-- At the coordinates of an interior point of the ideal triangle, a face of a smooth ideal
triangulation, read in the coordinates adapted to one of its sides, is a local diffeomorphism. -/
theorem IsSmooth.isLocalDiffeomorphAt_sideFace (h : lam.IsSmooth I o) (f : F) (k : Fin 3)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ∀ i, 0 < sidePoint k v i) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ (lam.sideFace f k) v := by
  have hfin : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by rw [h.1]; norm_num)
  have hcomp : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint k w i} := by
    have e : {w : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint k w i} =
        ⋂ i : Fin 3, {w | 0 < sidePoint k w i} := by
      ext w
      simp
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp (continuous_sidePoint k))
  have hsub : {w : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < sidePoint k w i} ⊆ sideDomain k := by
    intro w hw
    have hs := sidePoint_sum k w
    refine ⟨⟨fun i => (hw i).le, by rw [Fin.sum_univ_three]; exact hs⟩, fun i hi => ?_⟩
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    fin_cases i
    · change sidePoint k w 0 = 1 at hi
      linarith
    · change sidePoint k w 1 = 1 at hi
      linarith
    · change sidePoint k w 2 = 1 at hi
      linarith
  have hnhds : ∀ w, (∀ i, 0 < sidePoint k w i) → sideDomain k ∈ 𝓝 w := fun w hw =>
    Filter.mem_of_superset (hopen.mem_nhds hw) hsub
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hopen.mem_nhds hv] with w hw
    exact (h.contMDiffOn_sideFace f k w (hsub hw)).contMDiffAt (hnhds w hw)
  · rw [← mfderivWithin_of_mem_nhds (hnhds v hv)]
    exact h.bijective_mfderivWithin_sideFace f k (hsub hv)

end IdealTriangulation

end Surface
