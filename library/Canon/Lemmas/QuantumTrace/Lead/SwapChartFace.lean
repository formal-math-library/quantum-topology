/-
A half-disc chart of a smooth triangle from a map of the plane.
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapSquare
import Canon.Lemmas.QuantumTrace.SideChart
import Canon.Lemmas.Skein.Cut.Shrink

/-!
# A half-disc chart of a smooth triangle from a planar map

Let a smooth ideal triangulation of an oriented surface have one face, whose three sides are
three different edges, so that the surface is a triangle.  A map `Ψ` of the plane which is
controlled on the half-square `[0, 4] × [-4, 4]` only (`Skein.swapSquare`), where it is smooth
and injective, has a derivative of positive determinant, takes its values in the plane triangle,
sends the side `x 0 = 0` of the half-square into the side `p 1 = 0` of the plane triangle and
the rest of the half-square into the open triangle, gives an orientation-preserving half-disc
chart of the surface: compose the parametrisation of the face with `Ψ` and with the compression
of the closed half-plane into the half-square (`Skein.squareCompress 1`), which is the identity
on the standard half-disc.

## Main statements

* `Skein.exists_isOrientedHalfDisc_of_planeMap_of_isBoundaryEdge`: the half-disc chart of a planar
  map at a boundary side of any smooth triangulation.
* `Skein.exists_isOrientedHalfDisc_of_planeMap`: the half-disc chart of a planar map, for a
  triangle.
-/

open scoped Manifold ContDiff Topology
open Set Surface Module

noncomputable section

namespace Skein

/-! ### The compression of the closed half-plane into the half-square -/

/-- The compression of the plane into the open square of half-side `4` sends the closed
half-plane into the half-square `[0, 4] × [-4, 4]`. -/
theorem squareCompress_one_mem_swapSquare {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    squareCompress 1 z ∈ swapSquare := by
  have h0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by norm_num)
  have hm := (strictMono_compressLine one_pos).monotone hz
  rw [h0] at hm
  have h1 := abs_compressLine_lt one_pos (z 0)
  have h2 := abs_compressLine_lt one_pos (z 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [squareCompress_apply]
    exact hm
  · rw [squareCompress_apply]
    have := (abs_lt.1 h1).2
    linarith
  · rw [squareCompress_apply]
    linarith

/-- The compression of the plane into the open square of half-side `4` is the identity on the
square of half-side `3`. -/
theorem squareCompress_one_of_abs_le {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ k, |z k| ≤ 3) :
    squareCompress 1 z = z := by
  ext k
  rw [squareCompress_apply]
  exact compressLine_of_abs_le one_pos (hz k)

/-- The compression of the plane keeps the first coordinate positive. -/
theorem squareCompress_one_apply_zero_pos {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 < z 0) :
    0 < squareCompress 1 z 0 := by
  have h0 : compressLine 1 0 = 0 := compressLine_of_abs_le one_pos (by norm_num)
  have hm := strictMono_compressLine one_pos hz
  rw [h0] at hm
  rw [squareCompress_apply]
  exact hm

/-- The compression of the plane keeps the line `z 0 = 0`. -/
theorem squareCompress_one_apply_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 = 0) :
    squareCompress 1 z 0 = 0 := by
  rw [squareCompress_apply, hz]
  exact compressLine_of_abs_le one_pos (by norm_num)

/-- A vector of the plane in terms of the standard basis. -/
theorem euclidean_two_eq_smul_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- A continuous linear map from the plane in terms of its values on the standard basis. -/
theorem map_euclidean_two {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V) (v : EuclideanSpace ℝ (Fin 2)) :
    L v = v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1) := by
  conv_lhs => rw [euclidean_two_eq_smul_single v]
  rw [map_add, map_smul, map_smul]

/-- The composite of two endomorphisms of the plane of positive determinant has a positive
determinant, in terms of its values on the standard basis. -/
theorem det_comp_pos_of_pos {D C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : 0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hC : 0 < LinearMap.det (C : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) :
    0 < (D.comp C) (EuclideanSpace.single 0 1) 0 * (D.comp C) (EuclideanSpace.single 1 1) 1 -
      (D.comp C) (EuclideanSpace.single 1 1) 0 * (D.comp C) (EuclideanSpace.single 0 1) 1 := by
  rw [← HalfPlaneBoundary.det_eq]
  have e : ((D.comp C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (C : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
  rw [e, LinearMap.det_comp]
  exact mul_pos hD hC

/-! ### The chart -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **A half-disc chart at a boundary side of a smooth triangulation, from a planar map.**  Let
the side `k` of the face `f` of a smooth ideal triangulation lie on a boundary edge, and let `Ψ`
be a map of the plane which on the half-square `[0, 4] × [-4, 4]` is smooth and injective, has a
derivative with positive determinant at every point, has its values in the plane triangle
without its vertices, sends the side `x 0 = 0` into the side `k` of the plane triangle and the
points with `x 0 > 0` into the open triangle.  Then there is an orientation-preserving half-disc
chart of the surface which on the standard half-disc is `Ψ` followed by the parametrisation of
the face. -/
theorem exists_isOrientedHalfDisc_of_planeMap_of_isBoundaryEdge
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (k : Fin 3) (hb : lam.IsBoundaryEdge (lam.side f k))
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΨ : ContDiffOn ℝ ∞ Ψ swapSquare)
    (hdet : ∀ x ∈ swapSquare, ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt Ψ D swapSquare x ∧
        0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : InjOn Ψ swapSquare)
    (hmem : ∀ x ∈ swapSquare, planeToTriangle (Ψ x) ∈ idealTriangle)
    (hzero : ∀ x ∈ swapSquare, x 0 = 0 → planeToTriangle (Ψ x) (k + 2) = 0)
    (hpos : ∀ x ∈ swapSquare, 0 < x 0 → ∀ i, 0 < planeToTriangle (Ψ x) i) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x ∈ standardHalfDisc, ∃ hx : planeToTriangle (Ψ x.1) ∈ idealTriangle,
        ψ x = lam.faceMap f ⟨planeToTriangle (Ψ x.1), hx⟩ := by
  obtain ⟨hfin, hg⟩ := h
  obtain ⟨g, hgf, hgsm, hgb⟩ := hg f
  have hcm : ∀ x : EuclideanHalfSpace 2, squareCompress 1 x.1 ∈ swapSquare :=
    fun x => squareCompress_one_mem_swapSquare x.2
  have hcr : MapsTo (squareCompress 1) (range (𝓡∂ 2)) swapSquare := by
    rintro _ ⟨x, rfl⟩
    exact hcm x
  have hmemT : ∀ x : EuclideanHalfSpace 2,
      Ψ (squareCompress 1 x.1) ∈ planeToTriangle ⁻¹' idealTriangle :=
    fun x => hmem _ (hcm x)
  have hstd : ∀ x ∈ standardHalfDisc, squareCompress 1 x.1 = x.1 :=
    fun x hx => squareCompress_one_of_abs_le hx
  set ψ : EuclideanHalfSpace 2 → S := fun x => g (Ψ (squareCompress 1 x.1)) with hψ
  have hψf : ∀ x, ψ x =
      lam.faceMap f ⟨planeToTriangle (Ψ (squareCompress 1 x.1)), hmemT x⟩ :=
    fun x => hgf _ (hmemT x)
  -- smoothness
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := by
    have h1 : ContMDiff (𝓡∂ 2) (𝓡 2) ∞
        (fun x : EuclideanHalfSpace 2 => Ψ (squareCompress 1 x.1)) := by
      rw [← contMDiffOn_univ]
      refine Manifold.contMDiffOn_of_model_eq (Φ := Ψ ∘ squareCompress 1) (U := range (𝓡∂ 2))
        ?_ (hΨ.comp (contDiff_squareCompress 1).contDiffOn hcr) (image_subset_range _ _)
        fun x _ => rfl
      exact (hΨ.continuousOn.comp_continuous
        ((contDiff_squareCompress 1).continuous.comp continuous_subtype_val) hcm).continuousOn
    exact hgsm.comp_contMDiff h1 hmemT
  -- injectivity on the standard half-disc
  have hinjψ : InjOn ψ standardHalfDisc := by
    intro x hx y hy hxy
    rw [hψf, hψf] at hxy
    have hside : ∀ (z : EuclideanHalfSpace 2) (l : Fin 3),
        planeToTriangle (Ψ (squareCompress 1 z.1)) (l + 2) = 0 → l = k := by
      intro z l hl
      have hz0 : z.1 0 = 0 := by
        by_contra hz
        exact (hpos _ (hcm z) (squareCompress_one_apply_zero_pos
          (lt_of_le_of_ne z.2 (Ne.symm hz))) (l + 2)).ne' hl
      exact side_unique (hmemT z) hl (hzero _ (hcm z) (squareCompress_one_apply_zero hz0))
    have h1 : planeToTriangle (Ψ (squareCompress 1 x.1)) =
        planeToTriangle (Ψ (squareCompress 1 y.1)) := by
      rcases lam.faceMap_eq_faceMap_iff.1 hxy with ⟨-, h⟩ | ⟨l, l', hne, -, hl, hl', -, -⟩
      · exact congrArg Subtype.val h
      · exact absurd (by rw [hside x l hl, hside y l' hl']) hne
    have h2 : Ψ (squareCompress 1 x.1) = Ψ (squareCompress 1 y.1) := by
      rw [← Surface.triangleToPlane_planeToTriangle (Ψ (squareCompress 1 x.1)), h1,
        Surface.triangleToPlane_planeToTriangle]
    have h3 := hinj (hcm x) (hcm y) h2
    rw [hstd x hx, hstd y hy] at h3
    exact Subtype.ext h3
  -- the boundary
  have hbd : ∀ x, ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0 := by
    intro x
    rw [Surface.IdealTriangulation.mem_boundary_iff (T := lam), hψf]
    constructor
    · rintro ⟨e, -, he⟩
      by_contra hx
      have hx0 : 0 < x.1 0 := lt_of_le_of_ne x.2 (Ne.symm hx)
      exact lam.faceMap_notMem_edgeSet_of_pos
        (hpos _ (hcm x) (squareCompress_one_apply_zero_pos hx0)) e he
    · intro hx
      exact ⟨lam.side f k, hb,
        lam.faceMap_mem_edgeSet (hzero _ (hcm x) (squareCompress_one_apply_zero hx))⟩
  -- the orientation
  have hpres : halfPlaneOrientation.Preserves o ψ := by
    intro x
    obtain ⟨D, hD, hDpos⟩ := hdet _ (hcm x)
    obtain ⟨b', hb', hbo⟩ := hgb _ (hmemT x)
    have hgd := ((hgsm _ (hmemT x)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hcd : HasFDerivAt (squareCompress 1) (fderiv ℝ (squareCompress 1) x.1) x.1 :=
      ((contDiff_squareCompress 1).differentiable (by simp) x.1).hasFDerivAt
    set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      D.comp (fderiv ℝ (squareCompress 1) x.1) with hA
    have h0 : HasFDerivWithinAt (Ψ ∘ squareCompress 1) A (range (𝓡∂ 2)) x.1 :=
      hD.comp x.1 hcd.hasFDerivWithinAt hcr
    have hq : HasMFDerivAt (𝓡∂ 2) (𝓡 2) ((Ψ ∘ squareCompress 1) ∘ Surface.HalfPlanes.incl 2) x
        (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp x h0.hasMFDerivWithinAt
        (Surface.HalfPlanes.hasMFDerivAt_incl 2 x).hasMFDerivWithinAt fun y _ => ⟨y, rfl⟩)
    have hψd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) ψ x
        ((mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle)
          (Ψ (squareCompress 1 x.1))).comp
            (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) := by
      rw [← hasMFDerivWithinAt_univ]
      exact HasMFDerivWithinAt.comp x hgd hq.hasMFDerivWithinAt (fun y _ => hmemT y)
    have hAdet : 0 < A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
        A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 :=
      det_comp_pos_of_pos hDpos (det_fderiv_squareCompress_pos one_pos x.1)
    have hbas : ∀ i, (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i =
        EuclideanSpace.single i (1 : ℝ) := fun i => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hfin
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b' ?_ hbo.symm ?_
    · exact (Basis.orientation_reindex _ _).symm
    · rw [hψd.mfderiv]
      have hG : ∀ v : EuclideanSpace ℝ (Fin 2),
          mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle)
            (Ψ (squareCompress 1 x.1)) v = v 0 • b' 0 + v 1 • b' 1 := by
        intro v
        rw [hb' 0, hb' 1]
        exact map_euclidean_two _ v
      have hfun : (fun i => ((mfderivWithin (𝓡 2) (𝓡∂ 2) g
          (planeToTriangle ⁻¹' idealTriangle) (Ψ (squareCompress 1 x.1))).comp
            (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))))
              ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
          ![A (EuclideanSpace.single 0 1) 0 • b' 0 + A (EuclideanSpace.single 0 1) 1 • b' 1,
            A (EuclideanSpace.single 1 1) 0 • b' 0 + A (EuclideanSpace.single 1 1) 1 • b' 1] := by
        funext i
        fin_cases i
        · change mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle)
            (Ψ (squareCompress 1 x.1)) (A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0)) = _
          rw [hbas, hG]
          rfl
        · change mfderivWithin (𝓡 2) (𝓡∂ 2) g (planeToTriangle ⁻¹' idealTriangle)
            (Ψ (squareCompress 1 x.1)) (A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1)) = _
          rw [hbas, hG]
          rfl
      refine lt_of_lt_of_eq hAdet (Eq.trans ?_ (congrArg b'.det hfun).symm)
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply]
  refine ⟨ψ, ⟨hsm, hpres, hinjψ, hbd⟩, fun x hx => ?_⟩
  have hx' : planeToTriangle (Ψ x.1) ∈ idealTriangle := by
    have := hmemT x
    rwa [hstd x hx] at this
  refine ⟨hx', (hψf x).trans (congrArg (lam.faceMap f) (Subtype.ext ?_))⟩
  change planeToTriangle (Ψ (squareCompress 1 x.1)) = planeToTriangle (Ψ x.1)
  rw [hstd x hx]

/-- **A half-disc chart of a smooth triangle from a planar map.**  Let `Ψ` be a map of the plane
which on the half-square `[0, 4] × [-4, 4]` is smooth and injective, has a derivative with
positive determinant at every point, has its values in the plane triangle without its vertices,
sends the side `x 0 = 0` into the side `p 1 = 0` of the plane triangle and the points with
`x 0 > 0` into the open triangle.  Then there is an orientation-preserving half-disc chart of
the surface which on the standard half-disc is `Ψ` followed by the parametrisation of the
face. -/
theorem exists_isOrientedHalfDisc_of_planeMap [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΨ : ContDiffOn ℝ ∞ Ψ swapSquare)
    (hdet : ∀ x ∈ swapSquare, ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt Ψ D swapSquare x ∧
        0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : InjOn Ψ swapSquare)
    (hmem : ∀ x ∈ swapSquare, planeToTriangle (Ψ x) ∈ idealTriangle)
    (hzero : ∀ x ∈ swapSquare, x 0 = 0 → Ψ x 1 = 0)
    (hpos : ∀ x ∈ swapSquare, 0 < x 0 → ∀ i, 0 < planeToTriangle (Ψ x) i) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x ∈ standardHalfDisc, ∃ hx : planeToTriangle (Ψ x.1) ∈ idealTriangle,
        ψ x = lam.faceMap f ⟨planeToTriangle (Ψ x.1), hx⟩ := by
  refine exists_isOrientedHalfDisc_of_planeMap_of_isBoundaryEdge h f 0
    ⟨(f, 0), rfl, fun p hp => ?_⟩ hΨ hdet hinj hmem (fun x hx hx0 => ?_) hpos
  · obtain ⟨f', k⟩ := p
    obtain rfl := Subsingleton.elim f f'
    exact Prod.ext rfl (hf hp)
  · simp [Surface.planeToTriangle, hzero x hx hx0]

end Skein
