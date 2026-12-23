/-
The homeomorphism of a smooth ideal triangulation off the interior edges.
-/
import Canon.Lemmas.Surface.Cut.SideFace
import Canon.Lemmas.Surface.IdealRealization.Orientation
import Canon.Lemmas.Surface.TriangleDiffeomorph

/-!
# The homeomorphism of a smooth ideal triangulation off the interior edges

An ideal triangulation `lam` of a surface `S` comes with a homeomorphism from the glued space of
its triangles onto `S`.  The glued space has a smooth structure of its own, in which the
triangles are glued affinely.  When `lam` is smooth, the homeomorphism is smooth with bijective
differential at the points which do not lie on an edge with two sides (there the two faces of
`S` need not fit as they do in the glued space), and it preserves the orientations at those
points.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.contMDiffAt_toHomeomorph`,
  `Surface.IdealTriangulation.IsSmooth.bijective_mfderiv_toHomeomorph`: smoothness and
  bijectivity of the differential off the edges with two sides.
* `Surface.IdealTriangulation.IsSmooth.preservesAt_of_faceMap`: a map which matches a face of a
  smooth ideal triangulation with a face of another one preserves the orientations at the points
  of that face where it is differentiable.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Surface

namespace IdealTriangulation

open IdealRealization

section Faces

variable {F₁ E₁ F₂ E₂ : Type*}
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ V₁ H₁}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ V₂ H₂}
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H₂ S₂] [IsManifold I₂ ∞ S₂]
  {o₁ : Manifold.Orientation I₁ S₁} {o₂ : Manifold.Orientation I₂ S₂}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}

/-- A map which carries a face of a smooth ideal triangulation to a face of another smooth ideal
triangulation, point by point in barycentric coordinates, preserves the orientations at every
point of that face where it is differentiable. -/
theorem IsSmooth.preservesAt_of_faceMap (h₁ : T₁.IsSmooth I₁ o₁) (h₂ : T₂.IsSmooth I₂ o₂)
    (f₁ : F₁) (f₂ : F₂) {c : S₁ → S₂}
    (hc : ∀ x : idealTriangle, c (T₁.faceMap f₁ x) = T₂.faceMap f₂ x) (x : idealTriangle)
    (hd : MDifferentiableAt I₁ I₂ c (T₁.faceMap f₁ x)) :
    o₁.PreservesAt o₂ c (T₁.faceMap f₁ x) := by
  obtain ⟨hrank₁, hfaces₁⟩ := h₁
  obtain ⟨hrank₂, hfaces₂⟩ := h₂
  obtain ⟨g₁, hg₁, hg₁s, hg₁b⟩ := hfaces₁ f₁
  obtain ⟨g₂, hg₂, -, hg₂b⟩ := hfaces₂ f₂
  set p := triangleToPlane (x : Fin 3 → ℝ) with hpdef
  have hp : planeToTriangle p ∈ idealTriangle := by
    rw [hpdef, planeToTriangle_triangleToPlane x.2]
    exact x.2
  have hg₁p : g₁ p = T₁.faceMap f₁ x := by
    rw [hg₁ p hp]
    congr 1
    exact Subtype.ext (planeToTriangle_triangleToPlane x.2)
  have hcg : ∀ q ∈ planeToTriangle ⁻¹' idealTriangle, (c ∘ g₁) q = g₂ q := fun q hq => by
    change c (g₁ q) = g₂ q
    rw [hg₁ q hq, hc, hg₂ q hq]
  obtain ⟨b₁, hb₁, hb₁o⟩ := hg₁b p hp
  obtain ⟨b₂, hb₂, hb₂o⟩ := hg₂b p hp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (planeToTriangle ⁻¹' idealTriangle)
      p := (uniqueDiffOn_planeTriangle p hp).uniqueMDiffWithinAt
  have hd' : MDifferentiableAt I₁ I₂ c (g₁ p) := by
    rw [hg₁p]
    exact hd
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I₁ I₂ c (g₁ p)).comp (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₁ g₁
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p hd' ((hg₁s p hp).mdifferentiableWithinAt (by simp)) hu
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ (c ∘ g₁)
      (planeToTriangle ⁻¹' idealTriangle) p =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ g₂
          (planeToTriangle ⁻¹' idealTriangle) p :=
    mfderivWithin_congr hcg (hcg p hp)
  have hdb : ∀ i, (mfderiv I₁ I₂ c (g₁ p) (b₁ i) : V₂) = b₂ i := fun i => by
    rw [hb₁ i, hb₂ i, ← hcongr, hchain]
    rfl
  have key : o₁.PreservesAt o₂ c (g₁ p) :=
    preservesAt_of_mfderiv_basis (hcg p hp) hrank₁ hrank₂ b₁ b₂ hb₁o hb₂o hdb
  rwa [hg₁p] at key

end Faces

variable {S : Type*} [TopologicalSpace S] {F E : Type*}
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}

/-- A face of a smooth ideal triangulation, read in adapted coordinates, is smooth within the
half-plane at the coordinates of a point of the triangle near which the coordinates of the
triangle fill the half-plane. -/
theorem IsSmooth.contMDiffWithinAt_sideFace_range (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (k : Fin 3) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain k)
    (hev : sideDomain k =ᶠ[𝓝 v] range (𝓡∂ 2)) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (lam.sideFace f k)
      (range (𝓡∂ 2)) v := by
  rw [← contMDiffWithinAt_congr_set hev]
  exact h.contMDiffOn_sideFace f k v hv

/-- The differential within the half-plane of a face of a smooth ideal triangulation, read in
adapted coordinates, is bijective at the coordinates of a point of the triangle near which the
coordinates of the triangle fill the half-plane. -/
theorem IsSmooth.bijective_mfderivWithin_sideFace_range (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (k : Fin 3) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ sideDomain k)
    (hev : sideDomain k =ᶠ[𝓝 v] range (𝓡∂ 2)) :
    Bijective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (lam.sideFace f k)
      (range (𝓡∂ 2)) v) := by
  rw [← mfderivWithin_congr_set hev]
  exact h.bijective_mfderivWithin_sideFace f k hv

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- At a point of the glued space of triangles which is near no side glued to another side, the
homeomorphism of the triangulation, read in the preferred chart of the glued space at that
point, is a face read in adapted coordinates, and the coordinates of the triangle fill the
half-plane near the image of the point. -/
theorem exists_toHomeomorph_extChartAt_symm_eq (lam : IdealTriangulation S F E)
    [hs : Fact (SideLeTwo lam.side)] {z : IdealRealization lam.side}
    (hz : ∀ f k, z ∈ edgeNhd lam.side (lam.side f k) → IsBoundarySide lam.side f k) :
    ∃ (g : F) (j : Fin 3), extChartAt (𝓡∂ 2) z z ∈ sideDomain j ∧
      sideDomain j =ᶠ[𝓝 (extChartAt (𝓡∂ 2) z z)] range (𝓡∂ 2) ∧
      ∀ v ∈ range (𝓡∂ 2),
        lam.toHomeomorph ((extChartAt (𝓡∂ 2) z).symm v) = lam.sideFace g j v := by
  have hsrc := mem_chart_source (EuclideanHalfSpace 2) z
  have htgt := mem_chart_target (EuclideanHalfSpace 2) z
  have hval : extChartAt (𝓡∂ 2) z z = (chartAt (EuclideanHalfSpace 2) z z).1 := rfl
  have hsymm : ∀ v, (extChartAt (𝓡∂ 2) z).symm v =
      (chartAt (EuclideanHalfSpace 2) z).symm ((𝓡∂ 2).symm v) := fun v => rfl
  rw [range_modelWithCornersEuclideanHalfSpace]
  rcases chartAt_mem_atlasSet z with ⟨f, hc⟩ | ⟨f, k, hc⟩
  · rw [hc] at hsrc htgt
    have hreg : extChartAt (𝓡∂ 2) z z ∈ faceRegion := by
      rw [hval, hc]
      exact htgt
    refine ⟨f, 0, (sidePoint_mem_of_faceRegion hreg).1, ?_, fun v hv => ?_⟩
    · filter_upwards [isOpen_faceRegion.mem_nhds hreg] with w hw
      exact propext ⟨fun _ => hw.1.le, fun _ => (sidePoint_mem_of_faceRegion hw).1⟩
    · rw [hsymm, hc]
      change lam.toHomeomorph (mkOfPlane lam.side f (sidePoint 0 ((𝓡∂ 2).symm v).1)) = _
      rw [coe_modelSymm hv]
      rfl
  · rw [hc] at hsrc htgt
    have hbd : IsBoundarySide lam.side f k := hz f k hsrc
    have hreg : extChartAt (𝓡∂ 2) z z ∈ edgeRegion := by
      have h1 : (edgeChart hs.out f k z).1 - edgeShift lam.side f k ∈ edgeRegion := htgt
      rw [edgeShift_of_boundary hbd, sub_zero] at h1
      rw [hval, hc]
      exact h1
    have hnn : 0 ≤ (extChartAt (𝓡∂ 2) z z) 0 := by
      rw [hval]
      exact (chartAt (EuclideanHalfSpace 2) z z).2
    refine ⟨f, k, mem_sideDomain_of_mem_edgeRegion k hreg hnn, sideDomain_eventuallyEq k hreg,
      fun v hv => ?_⟩
    rw [hsymm, hc]
    change lam.toHomeomorph (edgeChartInv lam.side f k ((𝓡∂ 2).symm v).1) = _
    rw [coe_modelSymm hv, edgeChartInv_of_boundary hbd, edgeShift_of_boundary hbd, sub_zero]
    rfl

variable [hs : Fact (SideLeTwo lam.side)]

/-- The homeomorphism of a smooth ideal triangulation is smooth, for the smooth structure of the
glued space of triangles, at the points which are near no side glued to another side. -/
theorem IsSmooth.contMDiffAt_toHomeomorph (h : lam.IsSmooth (𝓡∂ 2) o)
    {z : IdealRealization lam.side}
    (hz : ∀ f k, z ∈ edgeNhd lam.side (lam.side f k) → IsBoundarySide lam.side f k) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ lam.toHomeomorph z := by
  obtain ⟨g, j, hmem, hev, hform⟩ := lam.exists_toHomeomorph_extChartAt_symm_eq hz
  rw [contMDiffAt_iff_source]
  exact (h.contMDiffWithinAt_sideFace_range g j hmem hev).congr (fun v hv => hform v hv)
    (hform _ (extChartAt_target_subset_range z (mem_extChartAt_target z)))

/-- The differential of the homeomorphism of a smooth ideal triangulation, for the smooth
structure of the glued space of triangles, is bijective at the points which are near no side
glued to another side. -/
theorem IsSmooth.bijective_mfderiv_toHomeomorph (h : lam.IsSmooth (𝓡∂ 2) o)
    {z : IdealRealization lam.side}
    (hz : ∀ f k, z ∈ edgeNhd lam.side (lam.side f k) → IsBoundarySide lam.side f k) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) lam.toHomeomorph z) := by
  obtain ⟨g, j, hmem, hev, hform⟩ := lam.exists_toHomeomorph_extChartAt_symm_eq hz
  have hΓ := h.contMDiffWithinAt_sideFace_range g j hmem hev
  have heq : ⇑lam.toHomeomorph =ᶠ[𝓝 z] lam.sideFace g j ∘ extChartAt (𝓡∂ 2) z := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) z] with x hx
    rw [Function.comp_apply, ← hform _ (extChartAt_target_subset_range z
      ((extChartAt (𝓡∂ 2) z).map_source hx)), (extChartAt (𝓡∂ 2) z).left_inv hx]
  have hchain : mfderiv (𝓡∂ 2) (𝓡∂ 2) (lam.sideFace g j ∘ extChartAt (𝓡∂ 2) z) z =
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (lam.sideFace g j) (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) z z)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) z) z) := by
    rw [← mfderivWithin_univ, ← mfderivWithin_univ]
    exact mfderivWithin_comp z (hΓ.mdifferentiableWithinAt (by simp))
      ((mdifferentiableAt_extChartAt (mem_chart_source (EuclideanHalfSpace 2) z)
        ).mdifferentiableWithinAt)
      (fun x _ => mem_range_self _) (uniqueMDiffWithinAt_univ _)
  rw [heq.mfderiv_eq, hchain]
  exact (h.bijective_mfderivWithin_sideFace_range g j hmem hev).comp
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source z)).bijective

end IdealTriangulation

end Surface
