/-
The interval `[0, 1]` over a point as a manifold with boundary: its ends, its tangent frame and its
orientation.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Orientation

/-!
# The unit interval over a point

Take the product of the one-point manifold `EuclideanSpace ℝ (Fin 0)` and the unit interval
`Icc 0 1`. Among compact manifolds with boundary whose model is a Euclidean space times a half
line, none is simpler. Here we gather the facts used to orient this product and to relate the
tangent vectors at one end to those at the other. Nothing below depends on a notion defined
elsewhere in this library.

* `IntervalOverPoint.chartSign` records how the preferred chart at a point treats the direction in
  which the parameter grows: the value is `1` away from the end `1`, and `-1` at that end.
* `IntervalOverPoint.frame` is the unit vector field pointing towards larger parameters. It is a
  continuous section of the tangent bundle, by `IntervalOverPoint.continuous_frame`.
* `IntervalOverPoint.stdOrientation` orients each tangent space so that this field is positive.
  `IntervalOverPoint.orientation_eq_stdOrientation_iff` is the criterion for an orientation to be
  this one, and `IntervalOverPoint.exists_frame_stdOrientation` supplies local frames.
* Both end inclusions are smooth embeddings, and together their images are the boundary: see
  `IntervalOverPoint.isSmoothEmbedding_prodMk_bot`,
  `IntervalOverPoint.isSmoothEmbedding_prodMk_top` and `IntervalOverPoint.boundary_eq`.
* `IntervalOverPoint.exists_frame_of_dim_zero`: in dimension `0`, any choice of orientations
  admits local frames.
* `IntervalOverPoint.height` is the parameter, viewed as a smooth function. Its rate of change
  along a tangent vector is `IntervalOverPoint.heightDeriv`, and the sign of that number tells
  whether the vector is positive for the standard orientation
  (`IntervalOverPoint.orientation_eq_stdOrientation_iff_height`).
* `IntervalOverPoint.affineMap` is the family of self-maps `t ↦ a + c * t` of the interval. When
  `c ≠ 0` they are smooth closed embeddings with injective derivative; the standard orientation is
  preserved if `0 < c` and reversed if `c < 0`. Special cases are
  `IntervalOverPoint.reflection`, which is `t ↦ 1 - t`, and the maps
  `IntervalOverPoint.lowerHalf`, `t ↦ t / 2`, and `IntervalOverPoint.upperHalf`,
  `t ↦ (1 + t) / 2`, which cover the two halves of the interval.
-/

open Set Module
open Manifold Fact.Manifold
open scoped Manifold
open scoped ContDiff Topology

noncomputable section

namespace IntervalOverPoint

/-- Euclidean space of dimension zero has only one point. -/
theorem subsingleton_euclidean_zero :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  ⟨fun _ _ => PiLp.ext fun k => Fin.elim0 k⟩

/-- How the preferred chart at `s` treats the direction of growing parameter. For `s < 1` the
chart is `s ↦ s`, giving the sign `1`; at the end `1` it is `s ↦ 1 - s`, giving the sign `-1`. -/
def chartSign (s : Icc (0 : ℝ) 1) : ℝ :=
  if (s : ℝ) < 1 then 1 else -1

/-- The preferred chart at the end `0` preserves the direction of growing parameter. -/
theorem chartSign_bot : chartSign ⊥ = 1 := by
  have hlt : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 := zero_lt_one
  exact if_pos hlt

/-- The preferred chart at the end `1` flips the direction of growing parameter. -/
theorem chartSign_top : chartSign ⊤ = -1 := by
  have hnlt : ¬((⊤ : Icc (0 : ℝ) 1) : ℝ) < 1 := lt_irrefl 1
  exact if_neg hnlt

/-- The chart sign squares to `1`, so it is one of `1` and `-1`. -/
theorem chartSign_mul_self (s : Icc (0 : ℝ) 1) :
    chartSign s * chartSign s = 1 := by
  unfold chartSign
  split_ifs <;> norm_num

/-- The chart sign is never zero. -/
theorem chartSign_ne_zero (s : Icc (0 : ℝ) 1) : chartSign s ≠ 0 := by
  intro hzero
  have hsq := chartSign_mul_self s
  rw [hzero, mul_zero] at hsq
  exact one_ne_zero hsq.symm

/-- If a map into the line agrees on the interval with the affine map `u ↦ (b + m * u) • e₀`, then
its derivative along the interval at `s` has coordinate `m`. -/
theorem fderivWithin_affine_single (s : Icc (0 : ℝ) 1) (b m : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 1))
    (hg : EqOn g (fun u => (b + m * u) • EuclideanSpace.single 0 1)
      (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) s 1) 0 = m := by
  have hunique : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) (s : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one) (s : ℝ) s.2
  have hderiv : HasFDerivWithinAt
      (fun u : ℝ => (b + m * u) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (ContinuousLinearMap.smulRight (m • (1 : ℝ →L[ℝ] ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) s :=
    ((((hasFDerivAt_id (s : ℝ)).const_smul m).const_add b).smul_const _).hasFDerivWithinAt
  rw [fderivWithin_congr hg (hg s.2), hderiv.fderivWithin hunique]
  simp only [Fin.isValue, ContinuousLinearMap.smulRight_apply,
    smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    PiLp.smul_apply, PiLp.single_eq_same]

/-- Read in the preferred chart at `s`, the unit tangent vector pointing towards larger parameters
has the chart sign as its coordinate. -/
theorem one_tangent_coord (s : Icc (0 : ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0 = chartSign s := by
  change WithLp.ofLp (oneTangentSpaceIcc s) 0 = chartSign s
  rw [oneTangentSpaceIcc_def]
  have hdiff :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) s.1 s.2).mdifferentiableWithinAt
      one_ne_zero
  rw [hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  unfold chartSign
  split_ifs with hlt
  · -- below the end `1` the chart is the parameter itself
    rw [Icc_chartedSpaceChartAt_of_le_top hlt]
    refine fderivWithin_affine_single s 0 1 _ fun r hr => ?_
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccLeftChart_apply,
      sub_zero, one_mul, zero_add, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr]
  · -- at the end `1` the chart is the distance to that end
    rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hlt)]
    refine fderivWithin_affine_single s 1 (-1) _ fun r hr => ?_
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [modelWithCornersEuclideanHalfSpace, Fin.isValue,
      ModelWithCorners.mk_coe, Function.comp_apply, IccRightChart_apply,
      neg_mul, one_mul, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, projIcc_of_mem _ hr, sub_eq_add_neg]

/-- In the preferred chart at `s`, the unit tangent vector pointing towards larger parameters is
the chart sign times the unit vector of the line. -/
theorem one_tangent_eq (s : Icc (0 : ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) s) =
      chartSign s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  refine PiLp.ext fun k => ?_
  rw [Subsingleton.elim k 0]
  refine (one_tangent_coord s).trans ?_
  change chartSign s =
    chartSign s * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  rw [PiLp.single_eq_same, mul_one]

/-- The vector field of unit length on the interval over a point that points towards larger
parameters. -/
def frame (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    TangentBundle ((𝓡 0).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :=
  ⟨z, ((0 : EuclideanSpace ℝ (Fin 0)),
    chartSign z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟩

/-- The unit vector field of the line over a point, restricted to the interval, is continuous: the
bundle is trivial and the section is constant. -/
theorem continuous_lineField :
    Continuous fun z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 =>
      (⟨(z.1, (z.2 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩ :
        TangentBundle ((𝓡 0).prod 𝓘(ℝ, ℝ))
          (EuclideanSpace ℝ (Fin 0) × ℝ)) := by
  have hbase : Continuous fun z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 =>
      (z.1, (z.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun w => ?_
  -- in the trivialization at `w` the section does not vary
  have hconst (y : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
      (trivializationAt (EuclideanSpace ℝ (Fin 0) × ℝ)
        (TangentSpace ((𝓡 0).prod 𝓘(ℝ, ℝ))) (w.1, (w.2 : ℝ))
        (⟨(y.1, (y.2 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩ :
          TangentBundle ((𝓡 0).prod 𝓘(ℝ, ℝ))
            (EuclideanSpace ℝ (Fin 0) × ℝ))).2 = ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) := by
    rewrite [TangentBundle.trivializationAt_apply]
    simp only [OpenPartialHomeomorph.extend, prodChartedSpace_chartAt,
      chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
      OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl,
      PartialEquiv.refl_trans, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      CompTriple.comp_eq, modelWithCorners_prod_coe, modelWithCornersSelf_coe,
      Prod.map_id, range_id, id, fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
  rewrite [FiberBundle.continuousAt_totalSpace]
  refine ⟨hbase.continuousAt, ?_⟩
  simp only [hconst]
  exact continuousAt_const

/-- Retracting the line onto the interval carries the unit vector field of the line over a point to
the unit vector field of the interval over a point. -/
theorem frame_eq_tangentMapWithin (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    frame z =
      tangentMapWithin ((𝓡 0).prod 𝓘(ℝ, ℝ)) ((𝓡 0).prod (𝓡∂ 1))
        (Prod.map id (projIcc (0 : ℝ) 1 zero_le_one))
        (univ ×ˢ Icc 0 1)
        ⟨(z.1, (z.2 : ℝ)), ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))⟩ := by
  have hpoint := subsingleton_euclidean_zero
  have hdiff :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) _ z.2.2).mdifferentiableWithinAt
      one_ne_zero
  -- the base points agree
  have hbase : Prod.map id (projIcc (0 : ℝ) 1 zero_le_one) (z.1, (z.2 : ℝ)) = z :=
    Prod.ext rfl (projIcc_val zero_le_one z.2)
  -- the vector parts agree
  have hvec : mfderivWithin ((𝓡 0).prod 𝓘(ℝ, ℝ)) ((𝓡 0).prod (𝓡∂ 1))
      (Prod.map id (projIcc (0 : ℝ) 1 zero_le_one))
      (univ ×ˢ Icc 0 1) (z.1, (z.2 : ℝ))
      ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) =
      ((0 : EuclideanSpace ℝ (Fin 0)),
        chartSign z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    rw [mfderivWithin_prodMap mdifferentiableWithinAt_id hdiff
      (uniqueMDiffWithinAt_univ _)
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ z.2.2)]
    refine Prod.ext (hpoint.allEq _ _) ?_
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one)
      (Icc 0 1) z.2.val 1 = _
    erw [mfderivWithin_projIcc_one z.2.2, one_tangent_eq,
      projIcc_val]
  unfold frame tangentMapWithin
  exact (Bundle.TotalSpace.ext_iff).2 ⟨hbase.symm, by rw [hvec]; exact HEq.rfl⟩

/-- The unit vector field of the interval over a point depends continuously on the point. -/
theorem continuous_frame :
    Continuous frame := by
  have hretr :=
    (contMDiffOn_id : ContMDiffOn (𝓡 0) (𝓡 0) ∞ (id : EuclideanSpace ℝ (Fin 0) → _) univ).prodMap
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1))
  have hunique :=
    (uniqueMDiffOn_univ (M := EuclideanSpace ℝ (Fin 0)) (I := 𝓡 0)).prod
      (uniqueDiffOn_Icc (zero_lt_one (α := ℝ))).uniqueMDiffOn
  have hcont := (ContMDiffOn.continuousOn_tangentMapWithin hretr (by norm_num)
    hunique).comp_continuous continuous_lineField fun w => ⟨mem_univ _, w.2.2⟩
  exact hcont.congr fun w => (frame_eq_tangentMapWithin w).symm

/-- The linear equivalence that reads off the line coordinate of a vector in the model tangent
space `ℝ⁰ × ℝ¹`. -/
def coordEquiv :
    (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] (Fin 1 → ℝ) where
  toFun w := fun _ => WithLp.ofLp w.2 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun h := ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (h 0))
  left_inv w := by
    have hpoint := subsingleton_euclidean_zero
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact PiLp.single_eq_same _ _ _
  right_inv h := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact PiLp.single_eq_same _ _ _

/-- The one-element basis of the model tangent space `ℝ⁰ × ℝ¹` given by the unit vector of the
line. -/
def basis : Basis (Fin 1) ℝ
    (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) :=
  Basis.ofEquivFun coordEquiv

/-- The only member of `basis` is the unit vector of the line. -/
theorem basis_zero : basis 0 =
    ((0 : EuclideanSpace ℝ (Fin 0)), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  rw [basis, Basis.coe_ofEquivFun]
  rfl

/-- Measured against the unit vector of the line, a basis of `ℝ⁰ × ℝ¹` has as determinant the line
coordinate of its only member. -/
theorem det_basis
    (e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))) :
    basis.det e = WithLp.ofLp (e 0).2 0 := by
  rw [Basis.det_apply]
  exact (Matrix.det_unique (basis.toMatrix e)).trans rfl

/-- The line coordinate of the member of a basis of `ℝ⁰ × ℝ¹` is not zero. -/
theorem coord_ne_zero
    (e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))) :
    WithLp.ofLp (e 0).2 0 ≠ 0 := by
  have hunit := (basis.isUnit_det e).ne_zero
  rwa [det_basis] at hunit

/-- Any nonzero real number occurs as the line coordinate of the member of some basis of
`ℝ⁰ × ℝ¹`. -/
theorem exists_basis_coord {r : ℝ} (ha : r ≠ 0) :
    ∃ e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)),
      WithLp.ofLp (e 0).2 0 = r := by
  -- scale the unit vector of the line by the factor `r`
  refine ⟨basis.unitsSMul fun _ => Units.mk0 r ha, ?_⟩
  rw [Basis.unitsSMul_apply, Units.smul_def, basis_zero,
    Units.val_mk0, Prod.smul_mk]
  change r * WithLp.ofLp
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = r
  rw [PiLp.single_eq_same, mul_one]

/-- The one-element basis of the tangent space over `s` given by the unit vector that points
towards larger parameters. -/
def frameBasis (s : Icc (0 : ℝ) 1) : Basis (Fin 1) ℝ
    (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) :=
  basis.unitsSMul fun _ =>
    Units.mk0 (chartSign s) (chartSign_ne_zero s)

/-- The only member of `frameBasis` is the vector that the unit vector field takes there. -/
theorem frameBasis_zero (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    frameBasis z.2 0 = (frame z).2 := by
  rw [frameBasis, Basis.unitsSMul_apply, Units.smul_def, basis_zero,
    Units.val_mk0, Prod.smul_mk, smul_zero]
  rfl

/-- The bases of `ℝ⁰ × ℝ¹` with the orientation of `frameBasis s` are those whose vector has a
coordinate of the same sign as the preferred chart at `s`. -/
theorem orientation_eq_frameBasis_iff
    (s : Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))) :
    e.orientation = (frameBasis s).orientation ↔
      0 < chartSign s * WithLp.ofLp (e 0).2 0 := by
  have hdet : (frameBasis s).det e = (chartSign s)⁻¹ * WithLp.ofLp (e 0).2 0 := by
    have key := congrArg (fun g => g e) (Basis.det_unitsSMul basis
      (fun _ : Fin 1 => Units.mk0 (chartSign s) (chartSign_ne_zero s)))
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val, pow_one,
      Finset.card_singleton, Finset.prod_const, Finset.univ_unique] at key
    rw [← det_basis e]
    exact key
  have hinv : (chartSign s)⁻¹ = chartSign s :=
    inv_eq_of_mul_eq_one_right (by rw [chartSign_mul_self])
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, hdet, hinv]

/-- The standard orientation of the interval over a point. It orients every tangent space so that
the unit vector pointing towards larger parameters is positive. -/
def stdOrientation (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    Orientation ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) p) (Fin 1) :=
  (frameBasis p.2).orientation

/-- Positivity of a tangent vector at `z` for the standard orientation, read in the preferred
chart: the coordinate of the vector and the chart sign agree in sign. -/
theorem orientation_eq_stdOrientation_iff
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z)) :
    e.orientation = stdOrientation z ↔
      0 < chartSign z.2 * WithLp.ofLp (e 0).2 0 :=
  orientation_eq_frameBasis_iff z.2 e

/-- Over the end `0` the positive vectors are those with positive coordinate in the preferred
chart, that is, the ones pointing into the interval. -/
theorem orientation_eq_stdOrientation_bot_iff
    (q : EuclideanSpace ℝ (Fin 0))
    (e : Basis (Fin 1) ℝ
      (TangentSpace ((𝓡 0).prod (𝓡∂ 1))
        ((q, ⊥) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1))) :
    e.orientation = stdOrientation (q, ⊥) ↔
      0 < WithLp.ofLp (e 0).2 0 := by
  have hsign := orientation_eq_stdOrientation_iff (q, ⊥) e
  rwa [chartSign_bot, one_mul] at hsign

/-- Over the end `1` the positive vectors are those with negative coordinate in the preferred
chart, that is, the ones pointing out of the interval. -/
theorem orientation_eq_stdOrientation_top_iff
    (q : EuclideanSpace ℝ (Fin 0))
    (e : Basis (Fin 1) ℝ
      (TangentSpace ((𝓡 0).prod (𝓡∂ 1))
        ((q, ⊤) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1))) :
    e.orientation = stdOrientation (q, ⊤) ↔
      WithLp.ofLp (e 0).2 0 < 0 := by
  have hsign := orientation_eq_stdOrientation_iff (q, ⊤) e
  rwa [chartSign_top, neg_one_mul, neg_pos] at hsign

/-- Around each point the standard orientation admits a continuous positive frame; the unit vector
field serves for all points at once. -/
theorem exists_frame_stdOrientation
    (w : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    ∃ V ∈ 𝓝 w, ∃ X : Fin 1 → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 →
        TangentBundle ((𝓡 0).prod (𝓡∂ 1))
          (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1),
      (∀ j, ContinuousOn (X j) V) ∧
        ∃ pos : Bool, ∀ z ∈ V,
          ∃ e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z),
            (∀ j, (X j z).proj = z ∧ e j = (X j z).2) ∧
              (e.orientation = stdOrientation z ↔ pos) := by
  refine ⟨univ, Filter.univ_mem, fun _ => frame, fun _ => continuous_frame.continuousOn, true,
    fun p _ => ⟨frameBasis p.2, fun i => ⟨rfl, ?_⟩, iff_of_true rfl rfl⟩⟩
  rw [Subsingleton.elim i 0]
  exact frameBasis_zero p

/-- If the preferred chart at `s` takes `s` to the origin, then including the point as the slice
over `s` is a smooth embedding. -/
theorem isSmoothEmbedding_prodMk
    (s : Icc (0 : ℝ) 1)
    (hs : (chartAt (EuclideanHalfSpace 1) s).extend (𝓡∂ 1) s = 0) :
    IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞ fun q : EuclideanSpace ℝ (Fin 0) =>
      ((q, s) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) := by
  have hpoint := subsingleton_euclidean_zero
  have hcont : Continuous fun q : EuclideanSpace ℝ (Fin 0) => (q, s) :=
    continuous_id.prodMk continuous_const
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun q => ?_,
    isEmbedding_prodMkLeft s⟩
  exact IsImmersionAtOfComplement.mk_of_continuousAt
    hcont.continuousAt (ContinuousLinearEquiv.refl ℝ
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
    (chartAt _ q) (chartAt _ (q, s))
    (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    fun _ _ => Prod.ext (Subsingleton.elim _ _) hs

/-- Including the point as the end `0` is a smooth embedding. -/
theorem isSmoothEmbedding_prodMk_bot : IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞
    fun q : EuclideanSpace ℝ (Fin 0) =>
      ((q, ⊥) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) := by
  have hlt : ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 := zero_lt_one
  refine isSmoothEmbedding_prodMk ⊥ ?_
  rw [Icc_chartedSpaceChartAt_of_le_top hlt]
  exact IccLeftChart_extend_bot

/-- Including the point as the end `1` is a smooth embedding. -/
theorem isSmoothEmbedding_prodMk_top : IsSmoothEmbedding (𝓡 0) ((𝓡 0).prod (𝓡∂ 1)) ∞
    fun q : EuclideanSpace ℝ (Fin 0) =>
      ((q, ⊤) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) := by
  have hle : (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) := le_refl (1 : ℝ)
  refine isSmoothEmbedding_prodMk ⊤ ?_
  rw [Icc_chartedSpaceChartAt_of_top_le hle]
  exact IccRightChart_extend_top

/-- The boundary points of the interval over a point are exactly those over the ends `0` and
`1`. -/
theorem boundary_eq :
    ((𝓡 0).prod (𝓡∂ 1)).boundary
        (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) =
      {z | z.2 = ⊥ ∨ z.2 = ⊤} := by
  rw [boundary_product]
  ext p
  constructor
  · intro hp
    exact hp.2
  · intro hp
    exact ⟨mem_univ _, hp⟩

/-- Any map whose source is an empty manifold is a smooth embedding. -/
theorem isSmoothEmbedding_of_isEmpty {d : ℕ} {X : Type*} {Y : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [TopologicalSpace Y]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d))
      (EuclideanHalfSpace 1)) Y]
    [IsEmpty X] (g : X → Y) :
    IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ g := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
    fun p => isEmptyElim p, ⟨⟨?_⟩, fun p => isEmptyElim p⟩⟩
  exact Subsingleton.elim _ _

/-- In dimension `0`, orientations of the tangent spaces may be chosen at will: near each point
there is still a continuous frame of constant sign, namely the empty frame over that single
point. -/
theorem exists_frame_of_dim_zero {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    [IsManifold (𝓡 0) 1 X]
    (o : ∀ p : X, Orientation ℝ (TangentSpace (𝓡 0) p) (Fin 0))
    (q : X) :
    ∃ V ∈ 𝓝 q, ∃ f : Fin 0 → X → TangentBundle (𝓡 0) X,
      (∀ j, ContinuousOn (f j) V) ∧
        ∃ pos : Bool, ∀ p ∈ V,
          ∃ e : Basis (Fin 0) ℝ (TangentSpace (𝓡 0) p),
            (∀ j, (f j p).proj = p ∧ e j = (f j p).2) ∧
              (e.orientation = o p ↔ pos) := by
  classical
  have hpoint := subsingleton_euclidean_zero
  have hdisc : DiscreteTopology X :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) X
  have htan : ∀ p : X, Subsingleton (TangentSpace (𝓡 0) p) := fun _ =>
    subsingleton_euclidean_zero
  refine ⟨{q}, by simp, fun j => j.elim0, fun j => j.elim0,
    decide ((Basis.empty (TangentSpace (𝓡 0) q) :
      Basis (Fin 0) ℝ _).orientation = o q), ?_⟩
  rintro p rfl
  exact ⟨Basis.empty _, fun j => j.elim0, by simp⟩

/-- In the preferred chart, the inclusion of the interval into the line has derivative
"multiply the coordinate by the chart sign". -/
theorem mfderiv_subtypeVal
    (s : Icc (0 : ℝ) 1) (v : TangentSpace (𝓡∂ 1) s) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s v =
      chartSign s * WithLp.ofLp v 0 := by
  -- write `v` as a multiple of the unit vector, whose image is known
  have hunit : v = (chartSign s * WithLp.ofLp v 0) • (1 : TangentSpace (𝓡∂ 1) s) := by
    refine PiLp.ext fun j => ?_
    rw [Subsingleton.elim j 0]
    change WithLp.ofLp v 0 =
      chartSign s * WithLp.ofLp v 0 *
        WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0
    rw [one_tangent_coord, mul_right_comm]
    rw [chartSign_mul_self, one_mul]
  have himage := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s) hunit
  refine himage.trans ?_
  refine ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s).map_smul _ _).trans ?_
  rw [mfderiv_subtypeVal_Icc_one]
  exact mul_one (chartSign s * WithLp.ofLp v 0)

/-- The parameter of a point of the interval over a point, as a real number: its height. -/
def height (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) : ℝ := p.2

/-- The height is a smooth function. -/
theorem contMDiff_height :
    ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ height := by
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  exact hval.comp contMDiff_snd

/-- The derivative of the height in the direction of a tangent vector. -/
def heightDeriv (p : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (w : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) p) : ℝ :=
  mfderiv ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height p w

/-- The derivative of the height is the coordinate in the preferred chart times the chart sign. -/
theorem heightDeriv_eq
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (w : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z) :
    heightDeriv z w =
      chartSign z.2 * WithLp.ofLp w.2 0 := by
  have hsmooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.2 :=
    hsmooth.mdifferentiableAt one_ne_zero
  have hsnd : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd :
        EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) z :=
    mdifferentiableAt_snd
  have hchain := mfderiv_comp z hval hsnd
  rw [heightDeriv, show height = Subtype.val ∘ Prod.snd from rfl, hchain, mfderiv_snd]
  exact mfderiv_subtypeVal z.2 w.2

/-- The standard orientation calls a tangent vector positive exactly when the height grows in its
direction. -/
theorem orientation_eq_stdOrientation_iff_height
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z)) :
    e.orientation = stdOrientation z ↔
      0 < heightDeriv z (e 0) := by
  rw [heightDeriv_eq]
  exact orientation_eq_stdOrientation_iff z e

/-- Only the zero tangent vector leaves the height unchanged to first order. -/
theorem heightDeriv_eq_zero_iff
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (w : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z) :
    heightDeriv z w = 0 ↔ w = 0 := by
  rw [heightDeriv_eq]
  refine ⟨fun hzero => ?_, ?_⟩
  · have hpoint := subsingleton_euclidean_zero
    have hcoord : WithLp.ofLp w.2 0 = 0 :=
      (mul_eq_zero.1 hzero).resolve_left (chartSign_ne_zero z.2)
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun j => ?_)
    rw [Subsingleton.elim j 0]
    exact hcoord
  · rintro rfl
    exact mul_zero (chartSign z.2)

/-- The self-map of the interval over a point given on parameters by `t ↦ a + c * t`, followed by
the retraction of the line onto the interval. -/
def affineMap (a c : ℝ)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  (z.1, projIcc 0 1 zero_le_one (a + c * z.2))

variable {a c : ℝ}

/-- When `t ↦ a + c * t` maps the interval into itself, it describes the effect of the affine map
on heights. -/
theorem height_affineMap
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    height (affineMap a c z) = a + c * height z := by
  have hmem := hmaps z.2 z.2.2
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)

/-- When `t ↦ a + c * t` maps the interval into itself, the affine map is smooth. -/
theorem contMDiff_affineMap
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1) :
    ContMDiff ((𝓡 0).prod (𝓡∂ 1))
      ((𝓡 0).prod (𝓡∂ 1)) ∞ (affineMap a c) := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (a + c * (z.2 : ℝ)) := by
    have haffine : Continuous fun z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 =>
        a + c * height z :=
      continuous_const.add (continuous_const.mul contMDiff_height.continuous)
    exact continuous_projIcc.comp haffine
  have hline : ContDiff ℝ ∞ fun r : ℝ => a + c * r := by fun_prop
  have hsmooth : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p => a + c * height p :=
    hline.comp_contMDiff contMDiff_height
  refine contMDiff_fst.prodMk ?_
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hcont, ?_⟩
  exact hsmooth.congr fun p => height_affineMap hmaps p

/-- The derivative of an affine map of the interval scales the derivative of the height by the
slope `c`. -/
theorem heightDeriv_affineMap
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (w : TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z) :
    heightDeriv (affineMap a c z)
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
          (affineMap a c) z w) =
      c * heightDeriv z w := by
  have hne : ∞ ≠ 0 := by simp
  have hheight : ∀ p, MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) height p := fun p =>
    contMDiff_height.mdifferentiableAt hne
  have haff : MDifferentiableAt ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) (affineMap a c) z :=
    (contMDiff_affineMap hmaps).mdifferentiableAt hne
  have hline : HasFDerivAt (fun r : ℝ => a + c * r) (c • ContinuousLinearMap.id ℝ ℝ)
      (height z) :=
    (hasFDerivAt_id (height z)).const_smul c |>.const_add a
  have hline' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + c * r) (height z) :=
    hline.differentiableAt.mdifferentiableAt
  -- differentiate both sides of `height ∘ affineMap a c = (a + c * ·) ∘ height`
  have hcomm : height ∘ affineMap a c = (fun r : ℝ => a + c * r) ∘ height :=
    funext (height_affineMap hmaps)
  have hleft := mfderiv_comp z (hheight (affineMap a c z)) haff
  have hright := mfderiv_comp z hline' (hheight z)
  rw [hcomm, hright, mfderiv_eq_fderiv, hline.fderiv] at hleft
  exact (congrArg (fun T => T w) hleft).symm

/-- Affine maps of the interval into itself are injective as soon as the slope is not zero. -/
theorem injective_affineMap (hslope : c ≠ 0)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1) :
    (affineMap a c).Injective := by
  intro p q hpq
  have hfst : (affineMap a c p).1 = (affineMap a c q).1 := congrArg Prod.fst hpq
  have hsnd : a + c * height p = a + c * height q := by
    rw [← height_affineMap hmaps p, ← height_affineMap hmaps q, hpq]
  exact Prod.ext hfst (Subtype.ext (mul_left_cancel₀ hslope (add_left_cancel hsnd)))

/-- For nonzero slope, an affine map of the interval over a point is a closed embedding. -/
theorem isClosedEmbedding_affineMap
    (hslope : c ≠ 0)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1) :
    Topology.IsClosedEmbedding (affineMap a c) := by
  have hpoint := subsingleton_euclidean_zero
  have hcompact : CompactSpace (EuclideanSpace ℝ (Fin 0)) :=
    Finite.compactSpace
  exact (contMDiff_affineMap hmaps).continuous.isClosedEmbedding
    (injective_affineMap hslope hmaps)

/-- For nonzero slope, the derivative of an affine map has trivial kernel at each point. -/
theorem injective_mfderiv_affineMap
    (hslope : c ≠ 0)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1))
      ((𝓡 0).prod (𝓡∂ 1)) (affineMap a c) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hscaled : c * heightDeriv z v = 0 := by
    rw [← heightDeriv_affineMap hmaps z v]
    exact (heightDeriv_eq_zero_iff _ _).2 hv
  have hflat := (mul_eq_zero.1 hscaled).resolve_left hslope
  exact (heightDeriv_eq_zero_iff z v).1 hflat

/-- Affine maps of positive slope respect the standard orientation. -/
theorem orientation_affineMap_iff_of_pos
    (hpos : 0 < c)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z))
    (e' : Basis (Fin 1) ℝ
      (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (affineMap a c z)))
    (he : ∀ j, e' j =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
        (affineMap a c) z (e j)) :
    e.orientation = stdOrientation z ↔
      e'.orientation = stdOrientation (affineMap a c z) := by
  have hscale : heightDeriv (affineMap a c z) (e' 0) = c * heightDeriv z (e 0) := by
    rw [he 0]
    exact heightDeriv_affineMap hmaps z (e 0)
  refine (orientation_eq_stdOrientation_iff_height z e).trans
    (Iff.trans ?_ (orientation_eq_stdOrientation_iff_height (affineMap a c z) e').symm)
  rw [hscale]
  exact (mul_pos_iff_of_pos_left hpos).symm

/-- Affine maps of negative slope turn the standard orientation around. -/
theorem orientation_affineMap_iff_of_neg
    (hneg : c < 0)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z))
    (e' : Basis (Fin 1) ℝ
      (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (affineMap a c z)))
    (he : ∀ j, e' j =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
        (affineMap a c) z (e j)) :
    e.orientation = stdOrientation z ↔
      e'.orientation ≠ stdOrientation (affineMap a c z) := by
  have hscale : heightDeriv (affineMap a c z) (e' 0) = c * heightDeriv z (e 0) := by
    rw [he 0]
    exact heightDeriv_affineMap hmaps z (e 0)
  have hne : heightDeriv z (e 0) ≠ 0 := fun hzero =>
    e.ne_zero 0 ((heightDeriv_eq_zero_iff z _).1 hzero)
  have himage := not_congr (orientation_eq_stdOrientation_iff_height (affineMap a c z) e')
  refine (orientation_eq_stdOrientation_iff_height z e).trans (Iff.trans ?_ himage.symm)
  rw [hscale, not_lt]
  refine ⟨fun hup => (mul_neg_of_neg_of_pos hneg hup).le, fun hle => ?_⟩
  have hnonneg : 0 ≤ heightDeriv z (e 0) :=
    not_lt.1 fun hdown => not_lt.2 hle (mul_pos_of_neg_of_neg hneg hdown)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- An affine map of positive slope has as its image the segment of the interval bounded by the
images of the two ends. -/
theorem range_affineMap (hpos : 0 < c)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, a + c * r ∈ Icc (0 : ℝ) 1) :
    range (affineMap a c) =
      {p | a ≤ height p ∧ height p ≤ a + c} := by
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    have hbelow : 0 ≤ c * height q := mul_nonneg hpos.le q.2.2.1
    have habove : c * height q ≤ c := mul_le_of_le_one_right hpos.le q.2.2.2
    have hboth : a ≤ height (affineMap a c q) ∧ height (affineMap a c q) ≤ a + c := by
      rw [height_affineMap hmaps q]
      exact ⟨by linarith, by linarith⟩
    exact hboth
  · rintro ⟨hge, hle⟩
    have hmem : (height p - a) / c ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hge) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hback : height (affineMap a c (p.1, ⟨(height p - a) / c, hmem⟩)) = height p := by
      rw [height_affineMap hmaps]
      change a + c * ((height p - a) / c) = height p
      rw [mul_div_cancel₀ _ hpos.ne']
      ring
    exact ⟨(p.1, ⟨(height p - a) / c, hmem⟩), Prod.ext rfl (Subtype.ext hback)⟩

/-- The unit interval is stable under `t ↦ 1 - t`. -/
theorem one_sub_mem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    1 + -1 * r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hnonneg, hle⟩ := hr
  exact ⟨by linarith, by linarith⟩

/-- Reflecting the interval over a point twice gives back the identity. -/
theorem affineMap_reflection_involutive :
    (affineMap 1 (-1)).Involutive := by
  intro z
  have htwice : height (affineMap 1 (-1) (affineMap 1 (-1) z)) = height z :=
    calc height (affineMap 1 (-1) (affineMap 1 (-1) z))
        = 1 + -1 * height (affineMap 1 (-1) z) := height_affineMap one_sub_mem _
      _ = 1 + -1 * (1 + -1 * height z) := by rw [height_affineMap one_sub_mem]
      _ = height z := by ring
  exact Prod.ext rfl (Subtype.ext htwice)

/-- The diffeomorphism `t ↦ 1 - t` of the interval over a point; it swaps the two ends. -/
def reflection :
    Diffeomorph ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
      (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) ∞ :=
  { toFun := affineMap 1 (-1), invFun := affineMap 1 (-1),
    left_inv := affineMap_reflection_involutive, right_inv := affineMap_reflection_involutive,
    contMDiff_toFun :=
      contMDiff_affineMap one_sub_mem,
    contMDiff_invFun :=
      contMDiff_affineMap one_sub_mem }

/-- There are only two orientations: a basis induces `-o` if and only if it does not induce
`o`. -/
theorem orientation_eq_neg_iff
    {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (e : Basis (Fin n) ℝ W)
    (o : Orientation ℝ W (Fin n)) :
    e.orientation = -o ↔ e.orientation ≠ o := by
  have hfin := Module.Finite.of_basis e
  refine ⟨fun hopp hsame => Module.Ray.ne_neg_self o (hsame.symm.trans hopp), fun hne => ?_⟩
  have hcases := Orientation.eq_or_eq_neg e.orientation o (Module.finrank_eq_card_basis e).symm
  exact hcases.resolve_left hne

/-- The negative tangent vectors for the standard orientation are those along which the height
goes down. -/
theorem orientation_eq_neg_stdOrientation_iff_height
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z)) :
    e.orientation = -stdOrientation z ↔
      heightDeriv z (e 0) < 0 := by
  have hnot := not_congr (orientation_eq_stdOrientation_iff_height z e)
  rw [orientation_eq_neg_iff]
  refine hnot.trans ?_
  rw [not_lt]
  refine ⟨fun hle => lt_of_le_of_ne hle fun hzero => ?_, le_of_lt⟩
  exact e.ne_zero 0 ((heightDeriv_eq_zero_iff z _).1 hzero)

/-- Connectedness of the interval over a point. -/
theorem preconnectedSpace :
    PreconnectedSpace (EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) := by
  have hinterval : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  infer_instance

/-- The end `0` is sent to the end `1` by the reflection. -/
theorem reflection_bot (p : EuclideanSpace ℝ (Fin 0)) :
    reflection ((p, ⊥) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) =
      (p, ⊤) := by
  have hvalue : height (affineMap 1 (-1) (p, ⊥)) = 1 :=
    calc height (affineMap 1 (-1) (p, ⊥))
        = 1 + -1 * (0 : ℝ) := height_affineMap one_sub_mem (p, ⊥)
      _ = 1 := by norm_num
  exact Prod.ext rfl (Subtype.ext hvalue)

/-- The end `1` is sent to the end `0` by the reflection. -/
theorem reflection_top (p : EuclideanSpace ℝ (Fin 0)) :
    reflection ((p, ⊤) : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1) =
      (p, ⊥) := by
  have hvalue : height (affineMap 1 (-1) (p, ⊤)) = 0 :=
    calc height (affineMap 1 (-1) (p, ⊤))
        = 1 + -1 * (1 : ℝ) := height_affineMap one_sub_mem (p, ⊤)
      _ = 0 := by norm_num
  exact Prod.ext rfl (Subtype.ext hvalue)

/-- Under the reflection, the opposite of the standard orientation becomes the standard one. -/
theorem orientation_reflection_iff
    (z : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1)
    (e : Basis (Fin 1) ℝ (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) z))
    (e' : Basis (Fin 1) ℝ
      (TangentSpace ((𝓡 0).prod (𝓡∂ 1)) (reflection z)))
    (he : ∀ j, e' j =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
        reflection z (e j)) :
    e.orientation = -stdOrientation z ↔
      e'.orientation = stdOrientation (reflection z) := by
  have hturn := orientation_affineMap_iff_of_neg (by norm_num) one_sub_mem z e e' he
  rw [orientation_eq_neg_iff]
  exact (not_congr hturn).trans not_not

/-- The map `t ↦ t / 2`, which squeezes the interval onto its first half. -/
def lowerHalf :
    EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 →
      EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  affineMap 0 (1 / 2)

/-- The map `t ↦ (1 + t) / 2`, which squeezes the interval onto its second half. -/
def upperHalf :
    EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 →
      EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  affineMap (1 / 2) (1 / 2)

/-- The unit interval is stable under `t ↦ t / 2`. -/
theorem lowerHalf_mem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 + 1 / 2 * r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hnonneg, hle⟩ := hr
  exact ⟨by linarith, by linarith⟩

/-- The unit interval is stable under `t ↦ (1 + t) / 2`. -/
theorem upperHalf_mem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    1 / 2 + 1 / 2 * r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hnonneg, hle⟩ := hr
  exact ⟨by linarith, by linarith⟩

/-- The image of `lowerHalf` is the set of points whose height does not exceed `1 / 2`. -/
theorem range_lowerHalf :
    range lowerHalf = {p | height p ≤ 1 / 2} := by
  have himage := range_affineMap (by norm_num) lowerHalf_mem
  refine himage.trans (Set.ext fun p => ?_)
  have hnonneg : 0 ≤ height p := p.2.2.1
  change (0 ≤ height p ∧ height p ≤ 0 + 1 / 2) ↔ height p ≤ 1 / 2
  rw [zero_add]
  exact and_iff_right hnonneg

/-- The image of `upperHalf` is the set of points whose height is no less than `1 / 2`. -/
theorem range_upperHalf :
    range upperHalf = {p | 1 / 2 ≤ height p} := by
  have himage := range_affineMap (by norm_num) upperHalf_mem
  refine himage.trans (Set.ext fun p => ?_)
  have hle : height p ≤ 1 / 2 + 1 / 2 :=
    calc height p ≤ 1 := p.2.2.2
      _ = 1 / 2 + 1 / 2 := by norm_num
  change (1 / 2 ≤ height p ∧ height p ≤ 1 / 2 + 1 / 2) ↔ 1 / 2 ≤ height p
  exact and_iff_left hle

/-- The end `0` is fixed by `lowerHalf`. -/
theorem lowerHalf_bot (p : EuclideanSpace ℝ (Fin 0)) :
    lowerHalf (p, ⊥) = (p, ⊥) := by
  have hvalue : height (lowerHalf (p, ⊥)) = 0 :=
    calc height (lowerHalf (p, ⊥))
        = 0 + 1 / 2 * (0 : ℝ) := height_affineMap lowerHalf_mem (p, ⊥)
      _ = 0 := by norm_num
  exact Prod.ext rfl (Subtype.ext hvalue)

/-- The end `1` is fixed by `upperHalf`. -/
theorem upperHalf_top (p : EuclideanSpace ℝ (Fin 0)) :
    upperHalf (p, ⊤) = (p, ⊤) := by
  have hvalue : height (upperHalf (p, ⊤)) = 1 :=
    calc height (upperHalf (p, ⊤))
        = 1 / 2 + 1 / 2 * (1 : ℝ) := height_affineMap upperHalf_mem (p, ⊤)
      _ = 1 := by norm_num
  exact Prod.ext rfl (Subtype.ext hvalue)

/-- The final point of the first half is the initial point of the second half. -/
theorem lowerHalf_top (p : EuclideanSpace ℝ (Fin 0)) :
    lowerHalf (p, ⊤) = upperHalf (p, ⊥) := by
  have hvalue : height (lowerHalf (p, ⊤)) = height (upperHalf (p, ⊥)) :=
    calc height (lowerHalf (p, ⊤))
        = 0 + 1 / 2 * (1 : ℝ) := height_affineMap lowerHalf_mem (p, ⊤)
      _ = 1 / 2 + 1 / 2 * (0 : ℝ) := by norm_num
      _ = height (upperHalf (p, ⊥)) := (height_affineMap upperHalf_mem (p, ⊥)).symm
  exact Prod.ext rfl (Subtype.ext hvalue)

/-- The common point of the two halves lies at height `1 / 2`. -/
theorem height_lowerHalf_top (p : EuclideanSpace ℝ (Fin 0)) :
    height (lowerHalf (p, ⊤)) = 1 / 2 :=
  calc height (lowerHalf (p, ⊤))
      = 0 + 1 / 2 * (1 : ℝ) := height_affineMap lowerHalf_mem (p, ⊤)
    _ = 1 / 2 := by norm_num

/-- Every point of the interval lies in one of the two halves. -/
theorem range_lowerHalf_union_range_upperHalf :
    range lowerHalf ∪ range upperHalf = univ := by
  rw [range_upperHalf, range_lowerHalf]
  exact eq_univ_of_forall fun p =>
    (le_total (height p) (1 / 2)).elim (fun hp => Or.inl hp) fun hp => Or.inr hp

/-- The halves have nothing in common except the final point of the first one. -/
theorem range_lowerHalf_inter_range_upperHalf :
    range lowerHalf ∩ range upperHalf = range fun p : EuclideanSpace ℝ (Fin 0) =>
      lowerHalf (p, ⊤) := by
  rw [range_upperHalf, range_lowerHalf]
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨hbelow, habove⟩
    have hmid : height q = 1 / 2 := le_antisymm hbelow habove
    have hsame := (height_lowerHalf_top q.1).trans hmid.symm
    exact ⟨q.1, Prod.ext rfl (Subtype.ext hsame)⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(height_lowerHalf_top p).le, (height_lowerHalf_top p).ge⟩

end IntervalOverPoint
