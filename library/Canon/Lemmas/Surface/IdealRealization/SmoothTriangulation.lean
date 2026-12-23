/-
The glued space of ideal triangles is smoothly triangulated by its own triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Orientation
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The tautological triangulation of a glued space is smooth

For a labelling `side : F → Fin 3 → E` in which no edge is a side three times, the glued space
`Surface.IdealRealization side` is a smooth oriented surface with boundary, and its own triangles
form an ideal triangulation `Surface.IdealTriangulation.ofSide`.  Read in the charts, every face
map is affine with linear part of positive determinant, so the faces are smooth, immersed and
positively oriented.  These are the facts from which the tautological triangulation is seen to be
smooth in the sense of `Surface.IdealTriangulation.IsSmooth`, for every such labelling: the
triangle, the square, the once-punctured torus, and so on.

## Main results

* `Surface.convex_idealTriangle`, `Surface.uniqueDiffOn_planeTriangle`: the ideal triangle is
  convex, and the plane triangle minus its vertices has unique derivatives.
* `Surface.IdealRealization.exists_isPosAffine_planeFace`: a face map read in the plane and in
  the preferred chart at a point is, near that point, affine with linear part of positive
  determinant.
* `Surface.IdealRealization.contMDiffOn_planeFace`,
  `Surface.IdealRealization.exists_basis_mfderivWithin_planeFace`: a face map read in the plane is
  smooth up to the sides, and its differential sends the standard basis of the plane to a
  positively oriented basis.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The ideal triangle is convex. -/
theorem convex_idealTriangle : Convex ℝ idealTriangle := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 3) hx.1 hy.1 ha hb hab, fun i h => ?_⟩
  have hxi := idealTriangle_lt_one hx i
  have hyi := idealTriangle_lt_one hy i
  have h' : a * x i + b * y i = 1 := by simpa using h
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1] at h'
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]

/-- The first barycentric coordinate of the affine parametrisation. -/
theorem planeToTriangle_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle p 0 = 1 - p 0 - p 1 := rfl

/-- The second barycentric coordinate of the affine parametrisation. -/
theorem planeToTriangle_apply_one (p : EuclideanSpace ℝ (Fin 2)) : planeToTriangle p 1 = p 0 :=
  rfl

/-- The third barycentric coordinate of the affine parametrisation. -/
theorem planeToTriangle_apply_two (p : EuclideanSpace ℝ (Fin 2)) : planeToTriangle p 2 = p 1 :=
  rfl

/-- The affine parametrisation of the plane of barycentric coordinates is continuous. -/
theorem continuous_planeToTriangle : Continuous planeToTriangle := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1
    fun_prop
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0
    fun_prop
  · change Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1
    fun_prop

/-- The coordinates of a point of the image of `Surface.planeToTriangle` add up to one. -/
theorem planeToTriangle_sum (p : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle p 0 + planeToTriangle p 1 + planeToTriangle p 2 = 1 := by
  rw [planeToTriangle_apply_zero, planeToTriangle_apply_one, planeToTriangle_apply_two]
  ring

/-- The plane triangle minus its vertices is convex. -/
theorem convex_planeTriangle : Convex ℝ (planeToTriangle ⁻¹' idealTriangle) := by
  intro p hp q hq a b ha hb hab
  have key : planeToTriangle (a • p + b • q) = a • planeToTriangle p + b • planeToTriangle q := by
    funext i
    fin_cases i
    · change 1 - (a • p + b • q) 0 - (a • p + b • q) 1
        = a * (1 - p 0 - p 1) + b * (1 - q 0 - q 1)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-1 : ℝ) * hab
    · change (a • p + b • q) 0 = a * p 0 + b * q 0
      simp
    · change (a • p + b • q) 1 = a * p 1 + b * q 1
      simp
  change planeToTriangle (a • p + b • q) ∈ idealTriangle
  rw [key]
  exact convex_idealTriangle hp hq ha hb hab

/-- The open plane triangle lies in the plane triangle minus its vertices. -/
theorem planeToTriangle_mem_of_pos {p : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, 0 < planeToTriangle p i) : planeToTriangle p ∈ idealTriangle := by
  have hs := planeToTriangle_sum p
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine ⟨⟨fun i => (h i).le, by rw [Fin.sum_univ_three]; exact hs⟩, fun i hi => ?_⟩
  fin_cases i
  · change planeToTriangle p 0 = 1 at hi
    linarith
  · change planeToTriangle p 1 = 1 at hi
    linarith
  · change planeToTriangle p 2 = 1 at hi
    linarith

/-- The set of points of the plane sent to interior points of the triangle is open. -/
theorem isOpen_planeToTriangle_pos :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < planeToTriangle p i} := by
  have : {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < planeToTriangle p i}
      = ⋂ i : Fin 3, {p | 0 < planeToTriangle p i} := by
    ext p
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_planeToTriangle)

/-- The plane triangle minus its vertices has unique derivatives. -/
theorem uniqueDiffOn_planeTriangle : UniqueDiffOn ℝ (planeToTriangle ⁻¹' idealTriangle) := by
  refine uniqueDiffOn_convex convex_planeTriangle ?_
  refine ⟨!₂[1 / 3, 1 / 3], ?_⟩
  refine interior_maximal (fun p hp => planeToTriangle_mem_of_pos hp)
    isOpen_planeToTriangle_pos ?_
  intro i
  fin_cases i
  · change (0 : ℝ) < 1 - (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 0
      - (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 1
    norm_num
  · change (0 : ℝ) < (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 0
    norm_num
  · change (0 : ℝ) < (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) 1
    norm_num

/-- The coordinates adapted to the side `0`, read through the affine parametrisation of the
plane, form an affine map with linear part of positive determinant: a quarter-turn. -/
theorem isPosAffine_sideCoord_planeToTriangle :
    IsPosAffine fun p => sideCoord 0 (planeToTriangle p) := by
  refine ⟨!![0, 1; -1, 0], 0, by simp [Matrix.det_fin_two_of], fun p => ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, planeToTriangle]
  · simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, planeToTriangle]

/-- The coordinates adapted to any side, read through the affine parametrisation of the plane,
form an affine map with linear part of positive determinant. -/
theorem isPosAffine_sideCoord_planeToTriangle' (k : Fin 3) :
    IsPosAffine fun p => sideCoord k (planeToTriangle p) := by
  have h := (isPosAffine_sideCoord_sidePoint k 0).comp isPosAffine_sideCoord_planeToTriangle
  have e : (fun p => sideCoord k (sidePoint 0 (sideCoord 0 (planeToTriangle p))))
      = fun p => sideCoord k (planeToTriangle p) := by
    funext p
    rw [sidePoint_sideCoord 0 (by simpa using planeToTriangle_sum p)]
  rw [← e]
  exact h

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The face `f` of the glued space, read in the plane through `Surface.planeToTriangle`. -/
def planeFace (side : F → Fin 3 → E) (f : F) (p : EuclideanSpace ℝ (Fin 2)) :
    IdealRealization side :=
  mkOfPlane side f (planeToTriangle p)

/-- The face map read in the plane, at a point of the plane triangle minus its vertices. -/
theorem planeFace_of_mem (f : F) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    planeFace side f p = mk side f ⟨planeToTriangle p, hp⟩ :=
  mkOfPlane_of_mem f hp

/-- The face map read in the plane is continuous on the plane triangle minus its vertices. -/
theorem continuousOn_planeFace (side : F → Fin 3 → E) (f : F) :
    ContinuousOn (planeFace side f) (planeToTriangle ⁻¹' idealTriangle) :=
  (continuousOn_mkOfPlane side f).comp continuous_planeToTriangle.continuousOn fun _ hp => hp

/-- The set of points of the plane sent near the side `k` of the triangle is open. -/
theorem isOpen_nearSide_planeToTriangle (k : Fin 3) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | NearSide (planeToTriangle p) k} := by
  have h : ∀ l : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p l :=
    fun l => (continuous_apply l).comp continuous_planeToTriangle
  exact (isOpen_lt (h _) (h _)).inter (isOpen_lt (h _) (h _))

/-- Near every point of the plane triangle, a face map read in a suitable chart of the atlas is
an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_planeFace_aux (hs : SideLeTwo side) (f : F)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ c ∈ atlasSet hs, planeFace side f p₀ ∈ c.source ∧ ∃ Φ, IsPosAffine Φ ∧
      ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle] p₀, (c (planeFace side f p)).1 = Φ p := by
  by_cases h : ∀ i, 0 < planeToTriangle p₀ i
  · refine ⟨faceChart hs f, Or.inl ⟨f, rfl⟩, ?_, _, isPosAffine_sideCoord_planeToTriangle, ?_⟩
    · rw [planeFace_of_mem f hp₀]
      exact ⟨_, rfl, h⟩
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [isOpen_planeToTriangle_pos.mem_nhds h] with p hp
      rw [planeFace_of_mem f (planeToTriangle_mem_of_pos hp)]
      exact faceChart_coe hs f (x := ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩) hp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi0 : planeToTriangle p₀ i = 0 := le_antisymm hi (idealTriangle_nonneg hp₀ i)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi0
    have hnear : NearSide (planeToTriangle p₀) k := nearSide_of_side hp₀ hk
    refine ⟨edgeChart hs f k, Or.inr ⟨f, k, rfl⟩, ?_, _,
      (isPosAffine_sideCoord_planeToTriangle' k).add_const (edgeShift side f k), ?_⟩
    · rw [planeFace_of_mem f hp₀]
      exact ⟨f, _, k, rfl, hnear, rfl⟩
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_nearSide_planeToTriangle k).mem_nhds hnear), self_mem_nhdsWithin] with p hp hpD
      rw [planeFace_of_mem f hpD, edgeChart_coe hs f k ⟨f, _, k, rfl, hp, rfl⟩, edgeChartMap_mk,
        edgeChartFun_self (x := ⟨planeToTriangle p, hpD⟩) hp]

/-- Near every point of the plane triangle, a face map read in the preferred chart at the image
point is an affine map with linear part of positive determinant. -/
theorem exists_isPosAffine_planeFace [hs : Fact (SideLeTwo side)] (f : F)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ Φ, IsPosAffine Φ ∧ ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle] p₀,
      (chartAt (EuclideanHalfSpace 2) (planeFace side f p₀) (planeFace side f p)).1 = Φ p := by
  obtain ⟨c, hc, hz, Φ, hΦ, hev⟩ := exists_isPosAffine_planeFace_aux hs.out f hp₀
  obtain ⟨φ, hφ, hev'⟩ := exists_isPosAffine_chart hs.out hc (chartAt_mem_atlasSet _) hz
    (mem_chart_source _ _)
  refine ⟨fun p => φ (Φ p), hφ.comp hΦ, ?_⟩
  have hcont : Filter.Tendsto (planeFace side f) (𝓝[planeToTriangle ⁻¹' idealTriangle] p₀)
      (𝓝 (planeFace side f p₀)) := continuousOn_planeFace side f p₀ hp₀
  filter_upwards [hcont.eventually hev', hev] with p h1 h2
  rw [h1, h2]

/-- A face map of the glued space, read in the plane, is smooth on the plane triangle minus its
vertices, sides included. -/
theorem contMDiffOn_planeFace [Fact (SideLeTwo side)] (f : F) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (planeFace side f)
      (planeToTriangle ⁻¹' idealTriangle) := by
  intro p₀ hp₀
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_planeFace (side := side) f hp₀
  rw [contMDiffWithinAt_iff_target]
  refine ⟨continuousOn_planeFace side f p₀ hp₀, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  exact (hΦ.contDiff ∞).contDiffWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)

/-- At every point of the plane triangle minus its vertices, the differential of a face map of
the glued space, read in the plane, sends the standard basis of the plane to a basis of the
tangent space which defines the standard orientation of the plane: the face is immersed and
positively oriented. -/
theorem exists_basis_mfderivWithin_planeFace [Fact (SideLeTwo side)] (f : F)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : planeToTriangle p₀ ∈ idealTriangle) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (planeFace side f p₀)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (planeFace side f)
        (planeToTriangle ⁻¹' idealTriangle) p₀ (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
        = planeOrientation := by
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_planeFace (side := side) f hp₀
  obtain ⟨L, hL, hd⟩ := hΦ.hasFDerivAt
  have hmf : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (planeFace side f)
      (planeToTriangle ⁻¹' idealTriangle) p₀ L := by
    refine ⟨continuousOn_planeFace side f p₀ hp₀, ?_⟩
    simp only [writtenInExtChartAt, mfld_simps]
    exact (hd p₀).hasFDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)
  have hmd := hmf.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p₀ hp₀))
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map A
  have h1 : ∀ i, b i = L (EuclideanSpace.single i 1) := by
    intro i
    rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hb : b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).map A := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
  have h2 : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
      = planeOrientation := by
    rw [hb, Module.Basis.orientation_map]
    exact (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  exact ⟨b, fun i => (h1 i).trans (DFunLike.congr_fun hmd.symm _), h2⟩

end IdealRealization

end Surface
