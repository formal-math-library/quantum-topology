import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Mathlib.Topology.EMetricSpace.Paracompact

open CategoryTheory Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace QuadrantScaling

/-- The quadrant is Hausdorff. -/
instance t2Space : T2Space (EuclideanQuadrant 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})

/-- The quadrant is paracompact: it is closed in `ℝ²`. -/
instance paracompactSpace : ParacompactSpace (EuclideanQuadrant 2) :=
  (IsClosedEmbedding.subtypeVal (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).paracompactSpace

/-- The Jacobian sign of the identity chart of the quadrant is `+1`. -/
theorem cornerJacobianSign_refl (z : EuclideanQuadrant 2) :
    cornerJacobianSign (OpenPartialHomeomorph.refl (EuclideanQuadrant 2)) z = 1 := by
  unfold cornerJacobianSign
  erw [mfderiv_id]; exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The quadrant `ℝ²_{≥0}` with the constant orientation sign `+1`. -/
def quadrant : OrientedMfldCorners where
  carrier := EuclideanQuadrant 2
  sign _ := 1
  sign_ne_zero _ := one_ne_zero
  eventually_eq e he x _ := .of_forall fun y => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    rw [cornerJacobianSign_refl, cornerJacobianSign_refl]

/-- The top open subset of the quadrant is diffeomorphic to the quadrant. -/
def topQuadrantDiffeo :
    (⊤ : TopologicalSpace.Opens (EuclideanQuadrant 2)) ≃ₘ^∞⟮modelWithCornersEuclideanQuadrant 2,
      modelWithCornersEuclideanQuadrant 2⟯ EuclideanQuadrant 2 where
  toEquiv := (Homeomorph.Set.univ _).toEquiv
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff
    (⊤ : TopologicalSpace.Opens (EuclideanQuadrant 2)) (Homeomorph.Set.univ _).symm).1
      contMDiff_id

/-- The quadrant is a disk of `Disk_{2,∂}`: one piece, diffeomorphic to the corner model. -/
theorem isDiskUnion_quadrant : OrientedMfldCorners.IsDiskUnion true quadrant :=
  ⟨1, fun _ => ⊤, fun i j h => (h (Subsingleton.elim i j)).elim, iSup_const,
    fun _ => Or.inr ⟨rfl, Or.inr ⟨by exact topQuadrantDiffeo⟩⟩⟩

/-- The quadrant as an object of `Disk_{2,∂}^{or}`. -/
def quadrantDisc : CornerDisc true := ⟨quadrant, isDiskUnion_quadrant⟩

/-- The scaling `x ↦ r • x` of the quadrant, `r ≥ 0`. -/
def scale (r : ℝ) (hr : 0 ≤ r) (x : EuclideanQuadrant 2) : EuclideanQuadrant 2 :=
  ⟨r • x.1, fun i => by rw [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg hr (x.2 i)⟩

/-- The scaling is continuous. -/
theorem continuous_scale (r : ℝ) (hr : 0 ≤ r) : Continuous (scale r hr) :=
  Continuous.subtype_mk (continuous_subtype_val.const_smul r) _

/-- On the quadrant, seen in the plane, the scaling is `y ↦ r • y`. -/
theorem model_scale_symm (r : ℝ) (hr : 0 ≤ r) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Set.range (modelWithCornersEuclideanQuadrant 2)) :
    modelWithCornersEuclideanQuadrant 2
      (scale r hr ((modelWithCornersEuclideanQuadrant 2).symm y)) = r • y := by
  change r • ((modelWithCornersEuclideanQuadrant 2) ((modelWithCornersEuclideanQuadrant 2).symm y))
    = r • y
  rw [(modelWithCornersEuclideanQuadrant 2).right_inv hy]

/-- The scaling is smooth. -/
theorem contMDiff_scale (r : ℝ) (hr : 0 ≤ r) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2) ∞
      (scale r hr) := by
  rw [contMDiff_iff]
  refine ⟨continuous_scale r hr, fun x y => ?_⟩
  simp only [chartAt_self_eq, mfld_simps]
  refine (contDiff_const_smul r).contDiffOn.congr fun z hz => ?_
  exact model_scale_symm r hr hz

/-- The scaling by `r > 0` as a diffeomorphism of the quadrant (inverse: scaling by `r⁻¹`). -/
def scaleDiffeo (r : ℝ) (hr : 0 < r) :
    Diffeomorph (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
      (EuclideanQuadrant 2) (EuclideanQuadrant 2) ∞ where
  toFun := scale r hr.le
  invFun := scale r⁻¹ (inv_nonneg.2 hr.le)
  left_inv x := Subtype.ext (by
    change r⁻¹ • r • x.1 = x.1
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  right_inv x := Subtype.ext (by
    change r • r⁻¹ • x.1 = x.1
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul])
  contMDiff_toFun := contMDiff_scale r hr.le
  contMDiff_invFun := contMDiff_scale r⁻¹ (inv_nonneg.2 hr.le)

/-- The derivative of the scaling by `r` is `r • id`. -/
theorem hasMFDerivAt_scale (r : ℝ) (hr : 0 ≤ r) (x : EuclideanQuadrant 2) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 2) (modelWithCornersEuclideanQuadrant 2)
      (scale r hr) x (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨(continuous_scale r hr).continuousAt, ?_⟩
  have h : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => r • y)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (Set.range (modelWithCornersEuclideanQuadrant 2))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) :=
    ((hasFDerivAt_id _).const_smul r).hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact model_scale_symm r hr hp
  · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl

/-- The scaling by `r > 0` preserves the orientation: its Jacobian sign is `+1` everywhere. -/
theorem cornerJacobianSign_scale (r : ℝ) (hr : 0 < r) (x : EuclideanQuadrant 2) :
    cornerJacobianSign (scale r hr.le) x = 1 := by
  have hdet : (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = r ^ 2 := by
    change LinearMap.det ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = r ^ 2
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  unfold cornerJacobianSign
  rw [(hasMFDerivAt_scale r hr.le x).mfderiv]
  erw [hdet]
  exact sign_pos (by positivity)

/-- The scaling by `r > 0` as an endomorphism of the quadrant in `Mfld_2^{or}`. -/
def scaleHom (r : ℝ) (hr : 0 < r) : quadrant ⟶ quadrant :=
  ⟨scale r hr.le, (scaleDiffeo r hr).toHomeomorph.isOpenEmbedding,
    (scaleDiffeo r hr).isLocalDiffeomorph, fun x =>
      ((congrArg (1 * ·) (cornerJacobianSign_scale r hr x)).trans (mul_one 1)).symm⟩

/-- The isotopy `t ↦ (1 + t) • ·` from the identity of the quadrant to the scaling by `2`, a path
in the embedding space. -/
def scalePath : Path (𝟙 quadrant) (scaleHom 2 two_pos) where
  toFun t := scaleHom (1 + t) (add_pos_of_pos_of_nonneg one_pos t.2.1)
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact Continuous.subtype_mk ((continuous_const.add (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)) _
  source' := Subtype.ext (funext fun x => Subtype.ext (by
    change (1 + ((0 : I) : ℝ)) • x.1 = x.1
    rw [Set.Icc.coe_zero, add_zero, one_smul]))
  target' := Subtype.ext (funext fun x => Subtype.ext (by
    change (1 + ((1 : I) : ℝ)) • x.1 = (2 : ℝ) • x.1
    norm_num))

/-- The point `(1, 0)` of the quadrant. -/
def pt : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single 0 1, fun i => by fin_cases i <;> simp⟩

/-- Composing the scalings by `2` and by `3` gives the scaling by `6`. -/
theorem scaleHom_comp : scaleHom 2 two_pos ≫ scaleHom 3 three_pos = scaleHom 6 (by norm_num) :=
  Subtype.ext (funext fun x => Subtype.ext (by
    change (3 : ℝ) • (2 : ℝ) • x.1 = (6 : ℝ) • x.1
    rw [smul_smul]
    norm_num))

/-- Scaling by `3`, then by `2`, is scaling by `2 · 3`. -/
theorem scaleHom_comp_three_two :
    scaleHom 3 three_pos ≫ scaleHom 2 two_pos = scaleHom (2 * 3) (by norm_num) :=
  Subtype.ext (funext fun x => Subtype.ext (by
    change (2 : ℝ) • (3 : ℝ) • x.1 = (2 * 3 : ℝ) • x.1
    rw [smul_smul]))

/-- Scaling by `2`, then by `3`, is scaling by `2 · 3`. -/
theorem scaleHom_comp_two_three :
    scaleHom 2 two_pos ≫ scaleHom 3 three_pos = scaleHom (2 * 3) (by norm_num) :=
  Subtype.ext (funext fun x => Subtype.ext (by
    change (3 : ℝ) • (2 : ℝ) • x.1 = (2 * 3 : ℝ) • x.1
    rw [smul_smul, mul_comm]))

/-- The isotopy `t ↦ (a (1 + t)) • ·` from the scaling by `a > 0` to the scaling by `2a`. -/
def scaleLine (a : ℝ) (ha : 0 < a) : Path (scaleHom a ha) (scaleHom (2 * a) (by positivity)) where
  toFun t := scaleHom (a * (1 + t)) (mul_pos ha (add_pos_of_pos_of_nonneg one_pos t.2.1))
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact Continuous.subtype_mk ((continuous_const.mul (continuous_const.add
      (continuous_subtype_val.comp continuous_fst))).smul
        (continuous_subtype_val.comp continuous_snd)) _
  source' := Subtype.ext (funext fun x => Subtype.ext (by
    change (a * (1 + ((0 : I) : ℝ))) • x.1 = a • x.1
    rw [Set.Icc.coe_zero, add_zero, mul_one]))
  target' := Subtype.ext (funext fun x => Subtype.ext (by
    change (a * (1 + ((1 : I) : ℝ))) • x.1 = (2 * a) • x.1
    rw [Set.Icc.coe_one]
    ring_nf))

end QuadrantScaling
