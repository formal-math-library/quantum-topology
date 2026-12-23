/-
The constant unit vector field on the closed unit segment.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The unit field of the segment

We view `[0, 1]` as a manifold with boundary and study the vector `1` in each of its tangent
spaces: we compute its coordinate in the preferred chart at every point, and show that the
resulting vector field is continuous.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Models.Interval

lemma fderivWithin_affine (s : Icc (0 : ℝ) 1) (a c : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 1))
    (hf : EqOn f (fun x ↦ (a + c * x) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ f (Icc 0 1) s 1) 0 = c := by
  -- The derivative of an affine path in an arbitrary direction `e`.
  have haff (e : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivWithinAt (fun t : ℝ ↦ (a + c * t) • e)
        ((c • (1 : ℝ →L[ℝ] ℝ)).smulRight e) (Icc 0 1) s :=
    ((((hasFDerivAt_id (s : ℝ)).const_smul c).const_add a).smul_const e).hasFDerivWithinAt
  -- `f` agrees with such a path on the segment, so it has the same derivative there.
  have hder : HasFDerivWithinAt f _ (Icc 0 1) s :=
    (haff (EuclideanSpace.single 0 1)).congr (fun x hx ↦ hf hx) (hf s.2)
  rw [hder.fderivWithin ((uniqueDiffOn_Icc zero_lt_one) s s.2)]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, PiLp.single_eq_same,
    smul_apply, one_apply_eq_self, Fin.isValue, smul_eq_mul, mul_one]

/-- In the preferred chart at `s`, the unit vector `1 ∈ T_s [0, 1]` has coordinate `1` when `s < 1`
(left chart) and `-1` when `s = 1` (right chart, which reverses the orientation). -/
lemma one_coord (s : Icc (0 : ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0 = if (s : ℝ) < 1 then 1 else -1 := by
  change WithLp.ofLp (oneTangentSpaceIcc s) 0 = _
  have hproj :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) s.1 s.2).mdifferentiableWithinAt
      one_ne_zero
  rw [oneTangentSpaceIcc_def, hproj.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  by_cases hs : (s : ℝ) < 1
  · rw [if_pos hs, Icc_chartedSpaceChartAt_of_le_top hs]
    refine fderivWithin_affine s 0 1 _ fun x hx ↦ ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [projIcc_of_mem _ hx, IccLeftChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Function.comp_apply, id_eq, Fin.isValue,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, sub_zero, zero_add, one_mul, mul_one]
  · rw [if_neg hs, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hs)]
    refine fderivWithin_affine s 1 (-1) _ fun x hx ↦ ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [projIcc_of_mem _ hx, IccRightChart_apply, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Function.comp_apply, id_eq, Fin.isValue,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, sub_eq_add_neg, neg_mul, one_mul,
      mul_one]

/-- The vector field on `[0, 1]` whose value at each point `s` is the unit vector `1`. -/
def unitField (s : Icc (0 : ℝ) 1) : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1) := ⟨s, 1⟩

/-- Pushing the constant field `1` of `ℝ` forward along `projIcc` yields the unit field. -/
lemma unitField_eq (s : Icc (0 : ℝ) 1) :
    unitField s = tangentMapWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((s : ℝ), (1 : ℝ))) := by
  refine Bundle.TotalSpace.ext ?_ ?_
  · exact (projIcc_val zero_le_one s).symm
  · change HEq (1 : TangentSpace (𝓡∂ 1) s)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (s : ℝ)
        (1 : TangentSpace 𝓘(ℝ) (s : ℝ)))
    rw [mfderivWithin_projIcc_one s.2, projIcc_val]

lemma continuous_unitField :
    Continuous unitField := by
  have hsymm := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous
  have hsection : Continuous fun s : Icc (0 : ℝ) 1 ↦
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((s : ℝ), (1 : ℝ)) :=
    hsymm.comp (continuous_subtype_val.prodMk continuous_const)
  have hsmooth := contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)
  have htangent := hsmooth.continuousOn_tangentMapWithin
    le_rfl (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hcomp := htangent.comp_continuous hsection fun s ↦ s.2
  refine hcomp.congr ?_
  intro s
  exact (unitField_eq s).symm

/-- The value on `v ∈ T_s` of the differential of the inclusion `[0, 1] → ℝ`. -/
def dval (s : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s v

lemma eq_smul_one (s : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    v = ((if (s : ℝ) < 1 then 1 else -1) * WithLp.ofLp v 0) • (1 : TangentSpace (𝓡∂ 1) s) := by
  refine PiLp.ext fun i ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  change _ = ((if (s : ℝ) < 1 then 1 else -1) * WithLp.ofLp v 0) *
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0
  rw [one_coord]
  split_ifs
  · ring
  · ring

/-- The differential of the inclusion multiplies the chart coordinate of `v` at `s` by the sign of
that chart. -/
lemma dval_eq (s : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    dval s v = (if (s : ℝ) < 1 then 1 else -1) * WithLp.ofLp v 0 := by
  unfold dval
  conv_lhs =>
    rw [eq_smul_one s v, map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one _

end Models.Interval
