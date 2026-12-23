import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The interval as a cobordism of the positive point

Write `pointPlus` for the point with positive sign. We build `productInterval`, a cobordism from
`pointPlus` to `pointPlus` whose underlying manifold is the unit interval. Its incoming end is `0`,
its outgoing end is `1`, and the orientation is the one given by the unit velocity field.

At each `t` the velocity is the tangent vector called `1`, that is, the derivative of the projection
`ℝ → [0, 1]` applied to `1`. The chart at `0` reads it as `1`, while the chart at `1` reverses the
direction and reads it as `-1`. Hence an outward vector is a negative multiple of the velocity at
`0` and a positive multiple at `1`, which is what the boundary convention of a cobordism asks for.
-/

open Set Module
open Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace ProductIntervalModel

/-- Euclidean space of dimension `0`, which has just one point. -/
private abbrev Pt : Type :=
  EuclideanSpace ℝ (Fin 0)

/-- Euclidean space of dimension `1`, on which the interval is modelled. -/
private abbrev Line : Type :=
  EuclideanSpace ℝ (Fin 1)

/-- The closed interval from `0` to `1`. -/
private abbrev Seg : Set ℝ :=
  Icc 0 1

local instance : Fact ((0 : ℝ) < 1) where
  out := zero_lt_one

local instance : Subsingleton Pt :=
  finrank_zero_iff.1 finrank_euclideanSpace_fin

/-- The positively oriented point. -/
def pointPlus :
    ClosedOrientedManifold.{0} 0 where
  carrier := Pt
  orientation :=
    { toFun _ := positiveOrientation
      exists_frame := fun _ => by
        refine ⟨univ, Filter.univ_mem, Fin.elim0, (Fin.elim0 ·), true, fun q _ => ?_⟩
        have : Subsingleton (TangentSpace (𝓡 0) q) := inferInstanceAs (Subsingleton Pt)
        refine ⟨Basis.empty _, (Fin.elim0 ·), ?_⟩
        exact iff_of_true (Basis.orientation_isEmpty _) rfl }

/-- The unit velocity is nonzero at every time. -/
private theorem one_tangent_ne_zero (t : Seg) : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := by
  intro hzero
  have himage := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Seg → ℝ) t) hzero
  rw [mfderiv_subtypeVal_Icc_one, map_zero] at himage
  exact (one_ne_zero : (1 : ℝ) ≠ 0) himage

/-- Suppose that the chart at `τ` turns the projection onto the interval into the affine map
`u ↦ start + rate * u`. Then `rate` is the coordinate of the unit velocity at `τ`. -/
private theorem coord_one_tangent (τ : Seg) (start rate : ℝ)
    (haff : ∀ u ∈ Seg,
      extChartAt (𝓡∂ 1) τ (projIcc 0 1 zero_le_one u) 0 = start + rate * u) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) τ) 0 = rate := by
  let path : ℝ → Line := fun u =>
    extChartAt (𝓡∂ 1) τ (projIcc 0 1 zero_le_one u)
  -- The derivative of the affine expression.
  have hpath : HasFDerivWithinAt path
      ((rate • ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) Seg τ := by
    refine ((((hasFDerivAt_id (τ : ℝ)).const_smul rate).const_add
      start).smul_const _).hasFDerivWithinAt.congr' (fun u hu => PiLp.ext fun i => ?_) τ.2
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine (haff u hu).trans ?_
    simp
  -- The velocity is the derivative of the projection, computed in the chart.
  have hsmooth : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1 (projIcc (0 : ℝ) 1 zero_le_one) Seg :=
    contMDiffOn_projIcc
  have hdiff := (hsmooth τ τ.2).mdifferentiableWithinAt one_ne_zero
  calc
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) τ) 0 =
        WithLp.ofLp (fderivWithin ℝ path Seg τ 1) 0 := by
      change WithLp.ofLp (oneTangentSpaceIcc τ) 0 = _
      rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
      simp [path, writtenInExtChartAt]
      rfl
    _ = rate := by
      rw [hpath.fderivWithin (uniqueDiffOn_Icc zero_lt_one _ τ.2)]
      simp

private theorem coord_one_bot :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) (⊥ : Seg)) 0 = 1 := by
  apply coord_one_tangent ⊥ 0 1
  intro s hs
  rw [extChartAt,
    Icc_chartedSpaceChartAt_of_le_top (z := (⊥ : Seg)) zero_lt_one]
  simp [modelWithCornersEuclideanHalfSpace, IccLeftChart_apply, projIcc_of_mem _ hs]

private theorem coord_one_top :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) (⊤ : Seg)) 0 = -1 := by
  apply coord_one_tangent ⊤ 1 (-1)
  intro s hs
  rw [extChartAt,
    Icc_chartedSpaceChartAt_of_top_le (z := (⊤ : Seg)) le_rfl]
  simp [modelWithCornersEuclideanHalfSpace, IccRightChart_apply, projIcc_of_mem _ hs,
    sub_eq_add_neg]

/-- The unit velocity of the segment, as a map into its tangent bundle. -/
private def timeField (τ : Seg) :
    TangentBundle (𝓡∂ 1) Seg :=
  tangentMapWithin 𝓘(ℝ) (𝓡∂ 1)
    (projIcc 0 1 zero_le_one) Seg ⟨τ, (1 : ℝ)⟩

private theorem continuous_timeField : Continuous timeField := by
  have hproj : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) 1 (projIcc (0 : ℝ) 1 zero_le_one) Seg :=
    contMDiffOn_projIcc
  have htangent := hproj.continuousOn_tangentMapWithin le_rfl
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  exact htangent.comp_continuous
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp <|
      continuous_subtype_val.prodMk continuous_const) fun τ => τ.2

private theorem timeField_eq (τ : Seg) :
    timeField τ = ⟨τ, (1 : TangentSpace (𝓡∂ 1) τ)⟩ := by
  have hfix : projIcc (0 : ℝ) 1 zero_le_one (τ : ℝ) = τ := projIcc_val zero_le_one τ
  refine Bundle.TotalSpace.ext hfix (heq_of_eq ?_)
  exact (mfderivWithin_projIcc_one τ.2).trans <|
    congrArg (fun u : Seg => (1 : TangentSpace (𝓡∂ 1) u)) hfix

/-- The unit velocity field on the product of the point with the segment. -/
private def velocity (z : Pt × Seg) :
    TangentBundle ((𝓡 0).prod (𝓡∂ 1)) (Pt × Seg) :=
  (equivTangentBundleProd (𝓡 0) Pt (𝓡∂ 1) Seg).symm
    (⟨z.1, (0 : Pt)⟩, timeField z.2)

private theorem continuous_velocity :
    Continuous velocity :=
  (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp <|
    ((tangentBundleModelSpaceHomeomorph (𝓡 0)).symm.continuous.comp <|
      continuous_fst.prodMk continuous_const).prodMk (continuous_timeField.comp continuous_snd)

private theorem velocity_eq (z : Pt × Seg) :
    velocity z =
      ⟨z, ((0 : Pt), (1 : TangentSpace (𝓡∂ 1) z.2))⟩ := by
  unfold velocity
  rw [timeField_eq]
  rfl

/-- The unit velocity, taken as a one-element basis of the tangent space. -/
private def velocityBasis (z : Pt × Seg) :
    Basis (Fin 1) ℝ (Pt × Line) :=
  FiniteDimensional.basisSingleton (Fin 1)
    (by simp) (((0 : Pt), (1 : TangentSpace (𝓡∂ 1) z.2)) : Pt × Line)
    fun hzero => one_tangent_ne_zero z.2 (congrArg Prod.snd hzero)

/-- A basis has the orientation of the velocity exactly when its vector is a positive multiple of
the velocity, which can be tested on the signs of the two coordinates. -/
private theorem orientation_eq_iff (z : Pt × Seg) (b : Basis (Fin 1) ℝ (Pt × Line))
    {κ : ℝ} (hκ : WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) z.2) 0 = κ) :
    b.orientation = (velocityBasis z).orientation ↔
      0 < κ * WithLp.ofLp (b 0).2 0 := by
  have hvel : velocityBasis z 0 = ((0 : Pt), (1 : TangentSpace (𝓡∂ 1) z.2)) :=
    FiniteDimensional.basisSingleton_apply (Fin 1) _ _ _ 0
  have hne : κ ≠ 0 := by
    intro hzero
    refine one_tangent_ne_zero z.2 (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact hκ.trans hzero
  set m := (velocityBasis z).repr (b 0) 0
  have hm : WithLp.ofLp (b 0).2 0 = m * κ := by
    have hsum := (velocityBasis z).sum_repr (b 0)
    rw [Fin.sum_univ_one, hvel] at hsum
    rw [← hsum]
    change m * WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) z.2) 0 = m * κ
    rw [hκ]
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique, hm,
    mul_left_comm, mul_pos_iff_of_pos_right (mul_self_pos.2 hne)]
  rfl

/-- Placing the point at a time whose chart coordinate is `0` gives a smooth embedding. -/
private theorem isSmoothEmbedding_at (τ : Seg)
    (hτ : extChartAt (𝓡∂ 1) τ τ = 0) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞ (fun q : Pt => (q, τ)) := by
  refine ⟨?_, isEmbedding_prodMkLeft τ⟩
  refine IsImmersionOfComplement.isImmersion (F := Line) fun p => ?_
  exact IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) (.refl ℝ _) (chartAt _ p)
    (chartAt _ (p, τ)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) hτ

/-- The cobordism from the positive point to itself given by the interval, with time increasing. -/
def productInterval :
    Cobordism pointPlus pointPlus where
  W := Pt × Seg
  orientation :=
    { toFun z := (velocityBasis z).orientation
      exists_frame _ := by
        refine ⟨univ, Filter.univ_mem, fun _ => velocity,
          fun _ => continuous_velocity.continuousOn, true,
          fun p _ => ⟨velocityBasis p, fun j => ?_, iff_of_true rfl rfl⟩⟩
        change (velocity p).proj = p ∧ velocityBasis p j = (velocity p).2
        rw [velocity_eq p]
        exact ⟨rfl, FiniteDimensional.basisSingleton_apply (Fin 1) _ _ _ j⟩ }
  inclIn p := (p, ⊥)
  inclOut p := (p, ⊤)
  isSmoothEmbedding_inclIn :=
    isSmoothEmbedding_at ⊥ <| by
      rw [extChartAt,
        Icc_chartedSpaceChartAt_of_le_top (z := (⊥ : Seg)) zero_lt_one]
      exact IccLeftChart_extend_bot
  isSmoothEmbedding_inclOut :=
    isSmoothEmbedding_at ⊤ <| by
      rw [extChartAt,
        Icc_chartedSpaceChartAt_of_top_le (z := (⊤ : Seg)) le_rfl]
      exact IccRightChart_extend_top
  disjoint_range := disjoint_range_iff.2 fun _ _ heq =>
    (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg (fun q : Pt × Seg => (q.2 : ℝ)) heq)
  range_union := by
    rw [boundary_product]
    ext ⟨p, t⟩
    change _ ↔ p ∈ univ ∧ (t = ⊥ ∨ t = ⊤)
    constructor
    · rintro (⟨_, e⟩ | ⟨_, e⟩)
      · exact ⟨mem_univ p, Or.inl (congrArg Prod.snd e).symm⟩
      · exact ⟨mem_univ p, Or.inr (congrArg Prod.snd e).symm⟩
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, rfl⟩
  isBoundaryOrientation_in p c e _ hout := by
    refine iff_of_false (fun hor => hout.not_gt ?_) ?_
    · have hpos := (orientation_eq_iff _ c coord_one_bot).1 hor
      rw [one_mul] at hpos
      exact hpos
    · rw [Basis.orientation_isEmpty]
      exact Module.Ray.ne_neg_self _
  isBoundaryOrientation_out p c e _ hout := by
    refine iff_of_true ((orientation_eq_iff _ c coord_one_top).2 ?_)
      (Basis.orientation_isEmpty _)
    rw [neg_one_mul]
    exact neg_pos.2 hout

end ProductIntervalModel
