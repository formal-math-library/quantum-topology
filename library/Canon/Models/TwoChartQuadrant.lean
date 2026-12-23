import Canon.Models.QuadrantScaling
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The two-chart quadrant

The quadrant `ℝ²_{≥0}` with an atlas of two global charts, the identity and the exchange of the
two coordinates, and with a preferred chart that changes across the line where the first
coordinate is `1`. The two charts overlap everywhere and induce opposite orientations. The
identity map from the quadrant is a diffeomorphism onto it, and the orientation that it carries
over from the quadrant is recorded against the preferred charts by a sign that takes both
values. Oriented surfaces with corners are tested on it.
-/

open CategoryTheory Topology Set
open scoped ContDiff Manifold

noncomputable section

/-- The points of the two-chart quadrant: those of the quadrant `ℝ²_{≥0}`. -/
def TwoChartQuadrant : Type := EuclideanQuadrant 2

namespace TwoChartQuadrant

open QuadrantScaling

/-- The plane `ℝ²`, the model vector space of the quadrant. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The model with corners of the quadrant. -/
abbrev model : ModelWithCorners ℝ Plane (EuclideanQuadrant 2) :=
  modelWithCornersEuclideanQuadrant 2

instance : TopologicalSpace TwoChartQuadrant :=
  inferInstanceAs (TopologicalSpace (EuclideanQuadrant 2))

instance : T2Space TwoChartQuadrant := inferInstanceAs (T2Space (EuclideanQuadrant 2))

instance : ParacompactSpace TwoChartQuadrant :=
  inferInstanceAs (ParacompactSpace (EuclideanQuadrant 2))

/-- The exchange of the two coordinates of the plane. -/
def swapLin : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem swapLin_apply_zero (v : Plane) : swapLin v 0 = v 1 := by
  simp [swapLin]

theorem swapLin_apply_one (v : Plane) : swapLin v 1 = v 0 := by
  simp [swapLin]

theorem swapLin_swapLin (v : Plane) : swapLin (swapLin v) = v := by
  ext i
  fin_cases i
  · exact (swapLin_apply_zero _).trans (swapLin_apply_one v)
  · exact (swapLin_apply_one _).trans (swapLin_apply_zero v)

/-- The exchange of the coordinates reverses the orientation of the plane. -/
theorem det_swapLin : (swapLin : Plane →L[ℝ] Plane).det = -1 := by
  change LinearMap.det (swapLin : Plane →ₗ[ℝ] Plane) = -1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, swapLin]

/-- The exchange of the two coordinates, a homeomorphism of the quadrant. -/
def swap : EuclideanQuadrant 2 ≃ₜ EuclideanQuadrant 2 where
  toFun x := ⟨swapLin x.1, fun i => by
    fin_cases i
    · exact (swapLin_apply_zero x.1).symm ▸ x.2 1
    · exact (swapLin_apply_one x.1).symm ▸ x.2 0⟩
  invFun x := ⟨swapLin x.1, fun i => by
    fin_cases i
    · exact (swapLin_apply_zero x.1).symm ▸ x.2 1
    · exact (swapLin_apply_one x.1).symm ▸ x.2 0⟩
  left_inv x := Subtype.ext (swapLin_swapLin x.1)
  right_inv x := Subtype.ext (swapLin_swapLin x.1)
  continuous_toFun := Continuous.subtype_mk (swapLin.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (swapLin.continuous.comp continuous_subtype_val) _

/-- The identity chart of the two-chart quadrant. -/
def idChart : OpenPartialHomeomorph TwoChartQuadrant (EuclideanQuadrant 2) :=
  OpenPartialHomeomorph.refl (EuclideanQuadrant 2)

/-- The chart of the two-chart quadrant that exchanges the two coordinates. -/
def swapChart : OpenPartialHomeomorph TwoChartQuadrant (EuclideanQuadrant 2) :=
  swap.toOpenPartialHomeomorph

/-- The first coordinate of a point of the two-chart quadrant. -/
def coord (x : TwoChartQuadrant) : ℝ := (show EuclideanQuadrant 2 from x).1 0

/-- The two charts; the preferred chart is the identity at the points whose first coordinate is
less than `1` and the exchange of the coordinates elsewhere. -/
instance chartedSpace : ChartedSpace (EuclideanQuadrant 2) TwoChartQuadrant where
  atlas := {idChart, swapChart}
  chartAt x := if coord x < 1 then idChart else swapChart
  mem_chart_source x := by split_ifs <;> exact mem_univ _
  chart_mem_atlas x := by split_ifs <;> simp

theorem idChart_mem_atlas : idChart ∈ atlas (EuclideanQuadrant 2) TwoChartQuadrant :=
  mem_insert _ _

theorem swapChart_mem_atlas : swapChart ∈ atlas (EuclideanQuadrant 2) TwoChartQuadrant :=
  mem_insert_of_mem _ rfl

theorem chartAt_of_lt {x : TwoChartQuadrant} (hx : coord x < 1) :
    chartAt (EuclideanQuadrant 2) x = idChart :=
  if_pos hx

theorem chartAt_of_le {x : TwoChartQuadrant} (hx : 1 ≤ coord x) :
    chartAt (EuclideanQuadrant 2) x = swapChart :=
  if_neg (not_lt.2 hx)

/-- On the quadrant, seen in the plane, a chart of the atlas and its inverse are linear. -/
theorem exists_linear_of_mem_atlas
    {c : OpenPartialHomeomorph TwoChartQuadrant (EuclideanQuadrant 2)}
    (hc : c ∈ atlas (EuclideanQuadrant 2) TwoChartQuadrant) :
    ∃ L : Plane →L[ℝ] Plane,
      (∀ x : TwoChartQuadrant, model (c x) = L (model (show EuclideanQuadrant 2 from x))) ∧
        ∀ x : EuclideanQuadrant 2,
          model (show EuclideanQuadrant 2 from c.symm x) = L (model x) := by
  rcases hc with rfl | rfl
  · exact ⟨ContinuousLinearMap.id ℝ Plane, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨swapLin, fun _ => rfl, fun _ => rfl⟩

instance : IsManifold model ∞ TwoChartQuadrant :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨L, -, hL⟩ := exists_linear_of_mem_atlas he
    obtain ⟨L', hL', -⟩ := exists_linear_of_mem_atlas he'
    refine ((L'.comp L).contDiff).contDiffOn.congr fun z hz => ?_
    have hz' : model (model.symm z) = z := model.right_inv hz.2
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans, ContinuousLinearMap.comp_apply]
    rw [hL', hL, hz']

/-- The derivative of a chart of the atlas, read in the preferred chart `e` at a point: the
composite of the linear maps that the chart and the inverse of `e` are on the quadrant. -/
theorem hasMFDerivAt_chart {c e : OpenPartialHomeomorph TwoChartQuadrant (EuclideanQuadrant 2)}
    (x : TwoChartQuadrant) (hx : chartAt (EuclideanQuadrant 2) x = e) (hc : ContinuousAt c x)
    {L L' : Plane →L[ℝ] Plane}
    (hL : ∀ y : TwoChartQuadrant, model (c y) = L (model (show EuclideanQuadrant 2 from y)))
    (hL' : ∀ y : EuclideanQuadrant 2,
      model (show EuclideanQuadrant 2 from e.symm y) = L' (model y)) :
    HasMFDerivAt model model c x (L.comp L') := by
  refine ⟨hc, ?_⟩
  have h : HasFDerivWithinAt (fun p : Plane => L (L' p)) (L.comp L') (range model)
      (extChartAt model x x) := (L.comp L').hasFDerivAt.hasFDerivWithinAt
  have key : ∀ p ∈ range model, writtenInExtChartAt model model x c p = L (L' p) := by
    intro p hp
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, hx, mfld_simps]
    rw [hL, hL', model.right_inv hp]
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp using key p hp
  · exact key _ (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- The Jacobian sign of the identity chart, read in the preferred charts: `1` where the first
coordinate is less than `1` and `-1` elsewhere. -/
theorem cornerJacobianSign_idChart (x : TwoChartQuadrant) :
    cornerJacobianSign idChart x = if coord x < 1 then 1 else -1 := by
  unfold cornerJacobianSign
  split_ifs with hx
  · rw [(hasMFDerivAt_chart (c := idChart) (L := ContinuousLinearMap.id ℝ Plane)
      (L' := ContinuousLinearMap.id ℝ Plane) x (chartAt_of_lt hx)
      (continuous_id.continuousAt) (fun _ => rfl) (fun _ => rfl)).mfderiv]
    exact (congrArg _ LinearMap.det_id).trans sign_one
  · rw [(hasMFDerivAt_chart (c := idChart) (L := ContinuousLinearMap.id ℝ Plane)
      (L' := swapLin) x (chartAt_of_le (not_lt.1 hx))
      (continuous_id.continuousAt) (fun _ => rfl) (fun _ => rfl)).mfderiv]
    exact (congrArg _ det_swapLin).trans (by simp)

/-- The Jacobian sign of the chart that exchanges the coordinates, read in the preferred charts:
`-1` where the first coordinate is less than `1` and `1` elsewhere. -/
theorem cornerJacobianSign_swapChart (x : TwoChartQuadrant) :
    cornerJacobianSign swapChart x = if coord x < 1 then -1 else 1 := by
  unfold cornerJacobianSign
  split_ifs with hx
  · rw [(hasMFDerivAt_chart (c := swapChart) (L := swapLin)
      (L' := ContinuousLinearMap.id ℝ Plane) x (chartAt_of_lt hx)
      (swap.continuous.continuousAt) (fun _ => rfl) (fun _ => rfl)).mfderiv]
    exact (congrArg _ det_swapLin).trans (by simp)
  · rw [(hasMFDerivAt_chart (c := swapChart) (L := swapLin)
      (L' := swapLin) x (chartAt_of_le (not_lt.1 hx))
      (swap.continuous.continuousAt) (fun _ => rfl) (fun _ => rfl)).mfderiv]
    have h : swapLin.comp swapLin = ContinuousLinearMap.id ℝ Plane :=
      ContinuousLinearMap.ext swapLin_swapLin
    exact (congrArg (fun A : Plane →L[ℝ] Plane => SignType.sign A.det) h).trans
      ((congrArg _ LinearMap.det_id).trans sign_one)

/-- The two charts induce opposite orientations at every point. -/
theorem cornerJacobianSign_swapChart_eq_neg (x : TwoChartQuadrant) :
    cornerJacobianSign swapChart x = -cornerJacobianSign idChart x := by
  rw [cornerJacobianSign_swapChart, cornerJacobianSign_idChart]
  split_ifs <;> rfl

theorem idChart_mem_maximalAtlas : idChart ∈ IsManifold.maximalAtlas model ∞ TwoChartQuadrant :=
  IsManifold.subset_maximalAtlas idChart_mem_atlas

/-- The identity map from the quadrant to the two-chart quadrant is a diffeomorphism. -/
def ofQuadrant : EuclideanQuadrant 2 ≃ₘ^∞⟮model, model⟯ TwoChartQuadrant where
  toEquiv := Equiv.refl (EuclideanQuadrant 2)
  contMDiff_toFun :=
    contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas idChart_mem_maximalAtlas)
  contMDiff_invFun := contMDiffOn_univ.1 (contMDiffOn_of_mem_maximalAtlas idChart_mem_maximalAtlas)

/-- The Jacobian sign of the identity map from the quadrant to the two-chart quadrant, read in
the preferred charts: `1` where the first coordinate is less than `1` and `-1` elsewhere. -/
theorem cornerJacobianSign_ofQuadrant (x : EuclideanQuadrant 2) :
    cornerJacobianSign ofQuadrant x = if coord (ofQuadrant x) < 1 then 1 else -1 := by
  have key : ∀ {e : OpenPartialHomeomorph TwoChartQuadrant (EuclideanQuadrant 2)}
      {L : Plane →L[ℝ] Plane}, chartAt (EuclideanQuadrant 2) (ofQuadrant x) = e →
      (∀ y : TwoChartQuadrant, model (e y) = L (model (show EuclideanQuadrant 2 from y))) →
      HasMFDerivAt model model ofQuadrant x L := by
    intro e L hx hL
    refine ⟨ofQuadrant.continuous.continuousAt, ?_⟩
    have h : HasFDerivWithinAt (fun p : Plane => L p) L (range model) (extChartAt model x x) :=
      L.hasFDerivAt.hasFDerivWithinAt
    have hw : ∀ p ∈ range model, writtenInExtChartAt model model x ofQuadrant p = L p := by
      intro p hp
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, hx, mfld_simps]
      rw [hL]
      exact congrArg L (model.right_inv hp)
    refine h.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp using hw p hp
    · exact hw _ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  unfold cornerJacobianSign
  split_ifs with hx
  · rw [(key (L := ContinuousLinearMap.id ℝ Plane) (chartAt_of_lt hx) fun _ => rfl).mfderiv]
    exact (congrArg _ LinearMap.det_id).trans sign_one
  · rw [(key (L := swapLin) (chartAt_of_le (not_lt.1 hx)) fun _ => rfl).mfderiv]
    exact (congrArg _ det_swapLin).trans (by simp)

/-- The point `(1, 0)` of the two-chart quadrant, on the line where the preferred chart
changes. -/
def edgePoint : TwoChartQuadrant := ofQuadrant pt

/-- The corner `(0, 0)` of the two-chart quadrant. -/
def corner : TwoChartQuadrant := ofQuadrant ⟨0, fun _ => le_rfl⟩

theorem coord_edgePoint : coord edgePoint = 1 := by
  show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) 0 = 1
  simp

theorem coord_corner : coord corner = 0 :=
  rfl

/-- The Jacobian sign of the identity chart is not locally constant at the point `(1, 0)`: it
is `-1` there and `1` at the points `(1 - t, 0)`, `0 < t < 1`. -/
theorem not_eventually_cornerJacobianSign_idChart :
    ¬ ∀ᶠ y in 𝓝 edgePoint,
      cornerJacobianSign idChart y = cornerJacobianSign idChart edgePoint := by
  intro h
  have h1 : ∀ᶠ y in 𝓝 edgePoint, 1 ≤ coord y := by
    filter_upwards [h] with y hy
    have he : ¬ coord edgePoint < 1 := by
      rw [coord_edgePoint]
      exact lt_irrefl 1
    rw [cornerJacobianSign_idChart, cornerJacobianSign_idChart, if_neg he] at hy
    by_contra hlt
    rw [if_pos (not_le.1 hlt)] at hy
    exact absurd hy (by decide)
  let γ : ℝ → TwoChartQuadrant := fun t =>
    ofQuadrant (scale (max (1 - t) 0) (le_max_right _ _) pt)
  have hγ : Continuous γ := by
    refine ofQuadrant.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub continuous_id).max continuous_const).smul continuous_const
  have hγ0 : γ 0 = edgePoint := by
    show ofQuadrant (scale (max (1 - 0) 0) (le_max_right _ _) pt) = ofQuadrant pt
    congr 1
    exact Subtype.ext (by
      show (max (1 - 0 : ℝ) 0) • pt.1 = pt.1
      simp)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 ≤ coord (γ t) :=
    ((hγ.tendsto 0).eventually (hγ0 ▸ h1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hc : coord (γ t) = max (1 - t) 0 := by
    show ((max (1 - t) 0) • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)) 0 =
      max (1 - t) 0
    simp
  rw [hc] at ht
  have ht0' : (0 : ℝ) < t := ht0
  rcases le_max_iff.1 ht with h | h <;> linarith

end TwoChartQuadrant

open TwoChartQuadrant QuadrantScaling in
/-- The quadrant with its two charts as an oriented surface with corners, with the orientation
of the quadrant. The sign is recorded against the preferred charts: it is `1` where the preferred
chart is the identity and `-1` where the preferred chart exchanges the coordinates. -/
def twoChartQuadrant : OrientedMfldCorners where
  carrier := TwoChartQuadrant
  sign x := if coord x < 1 then 1 else -1
  sign_ne_zero x := by split_ifs <;> decide
  eventually_eq e he x _ := .of_forall fun y => by
    rcases he with rfl | rfl
    · rw [cornerJacobianSign_idChart, cornerJacobianSign_idChart]
      split_ifs <;> rfl
    · rw [cornerJacobianSign_swapChart, cornerJacobianSign_swapChart]
      split_ifs <;> rfl

namespace TwoChartQuadrant

open QuadrantScaling

/-- The identity map is an isomorphism of oriented surfaces from the quadrant to the two-chart
quadrant. -/
def ofQuadrantIso : quadrant ≅ twoChartQuadrant where
  hom := ⟨ofQuadrant, ofQuadrant.toHomeomorph.isOpenEmbedding, ofQuadrant.isLocalDiffeomorph,
    fun x => ((congrArg (fun s : SignType => 1 * s) (cornerJacobianSign_ofQuadrant x)).trans
      (one_mul _)).symm⟩
  inv := ⟨ofQuadrant.symm, ofQuadrant.symm.toHomeomorph.isOpenEmbedding,
    ofQuadrant.symm.isLocalDiffeomorph, fun x => by
      have h : cornerJacobianSign ofQuadrant.symm x = if coord x < 1 then 1 else -1 :=
        cornerJacobianSign_idChart x
      have h' : (if coord x < 1 then (1 : SignType) else -1) *
          (if coord x < 1 then (1 : SignType) else -1) = 1 := by
        split_ifs <;> rfl
      exact ((congrArg (fun s : SignType => (if coord x < 1 then (1 : SignType) else -1) * s)
        h).trans h').symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end TwoChartQuadrant
