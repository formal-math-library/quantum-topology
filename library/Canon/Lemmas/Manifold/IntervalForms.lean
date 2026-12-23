/-
Differential forms on the unit interval and their cohomology relative to end points.
-/
import Canon.Manifold.RelativeDeRham
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.Segment
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forms on the unit interval

Every smooth one-form on `[0, 1]` is the differential of a function, and the integral of the
differential is the difference of the values at the end points.  Hence the cohomology relative to
one end point vanishes, the one relative to both is the line of the class of `dt`, and the one
relative to nothing is the line of the constants.

## Main results

* `Manifold.IntervalForms.exists_primitive`: smooth one-forms have primitives vanishing at `0`.
* `Manifold.IntervalForms.integral_extDeriv_ofFun`: `∫ df = f 1 - f 0`.
* `Manifold.IntervalForms.subsingleton_cohomology_one`,
  `Manifold.IntervalForms.subsingleton_cohomology_zero`,
  `Manifold.IntervalForms.subsingleton_cohomology_of_two_le`: the vanishing cohomology.
* `Manifold.IntervalForms.bijective_smul_classDt`,
  `Manifold.IntervalForms.bijective_smul_classOne`: the lines.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IntervalForms

/-- A function on the segment as a form of degree zero. -/
def ofFun (f : unitInterval → ℝ) :
    (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 0]→L[ℝ] ℝ :=
  fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ 1) z) (Fin 0) (f z)

/-- The value of a function as a form. -/
@[simp]
theorem ofFun_apply (f : unitInterval → ℝ) (z : unitInterval)
    (v : Fin 0 → TangentSpace (𝓡∂ 1) z) : ofFun f z v = f z := rfl

/-- A form of degree zero is the form of a function. -/
theorem eq_ofFun (η : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 0]→L[ℝ] ℝ) :
    η = ofFun fun z => η z ![] := by
  funext z
  ext v
  rw [ofFun_apply, Subsingleton.elim v ![]]

/-- The form of a function is smooth exactly when the function is. -/
theorem isSmoothForm_ofFun_iff (f : unitInterval → ℝ) :
    IsSmoothForm (𝓡∂ 1) (ofFun f) ↔ ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ f :=
  isSmoothForm_constOfIsEmpty_iff f

/-- The differential of the parameter. -/
def dt : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (𝓡∂ 1) (ofFun fun z => (z : ℝ))

/-- The parameter is a smooth form of degree zero. -/
theorem isSmoothForm_ofFun_coe : IsSmoothForm (𝓡∂ 1) (ofFun fun z : unitInterval => (z : ℝ)) :=
  (isSmoothForm_ofFun_iff _).2 contMDiff_subtypeVal_Icc

/-- The differential of the parameter is smooth. -/
theorem isSmoothForm_dt : IsSmoothForm (𝓡∂ 1) dt :=
  isSmoothForm_ofFun_coe.extDeriv

/-- The differential of the parameter is closed. -/
theorem extDeriv_dt : extDeriv (𝓡∂ 1) dt = 0 :=
  extDeriv_extDeriv isSmoothForm_ofFun_coe

/-- The direction of the preferred chart at a point: `-1` at the right end. -/
def chartDirection (z : unitInterval) : ℝ :=
  if (z : ℝ) < 1 then 1 else -1

/-- The square of a direction is one. -/
theorem chartDirection_mul_self (z : unitInterval) :
    chartDirection z * chartDirection z = 1 := by
  unfold chartDirection; split_ifs <;> norm_num

/-- The coordinate vector of the model line. -/
def unit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

/-- An alternating form of one variable on the model line. -/
theorem apply_eq_mul_apply_unit (a : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : a v = v 0 0 * a fun _ => unit := by
  have hv : v = fun _ => v 0 0 • unit := by
    funext i
    rw [Subsingleton.elim i 0]
    ext j
    rw [Subsingleton.elim j 0]
    simp [unit]
  have h := a.map_smul_univ (fun _ : Fin 1 => v 0 0) (fun _ => unit)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, smul_eq_mul] at h
  exact (congrArg a hv).trans h

/-- The derivative of a function of the parameter along the segment. -/
theorem extDeriv_ofFun_comp_apply {F : ℝ → ℝ} {F' : ℝ} (z : unitInterval)
    (hF : HasDerivAt F F' (z : ℝ)) (v : Fin 1 → TangentSpace (𝓡∂ 1) z) :
    extDeriv (𝓡∂ 1) (ofFun fun w => F w) z v =
      chartDirection z * F' * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0) := by
  have hv : v = ![v 0] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [hv]
  by_cases h : (z : ℝ) < 1
  · have hd := hF.hasFDerivAt.hasMFDerivAt.comp z (hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 h)
    refine (extDeriv_constOfIsEmpty_apply _ z hd.mdifferentiableAt (v 0)).trans ?_
    refine (congrArg (fun L => L (v 0)) hd.mfderiv).trans ?_
    show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0) * F' =
      chartDirection z * F' * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0)
    rw [chartDirection, if_pos h]
    ring
  · have hd := hF.hasFDerivAt.hasMFDerivAt.comp z
      (hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 h))
    refine (extDeriv_constOfIsEmpty_apply _ z hd.mdifferentiableAt (v 0)).trans ?_
    refine (congrArg (fun L => L (v 0)) hd.mfderiv).trans ?_
    show -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0) * F' =
      chartDirection z * F' * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0)
    rw [chartDirection, if_neg h]
    ring

/-- The value of `dt` on a vector. -/
theorem dt_apply (z : unitInterval) (v : Fin 1 → TangentSpace (𝓡∂ 1) z) :
    dt z v = chartDirection z * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0) := by
  have h := extDeriv_ofFun_comp_apply z (F := fun s : ℝ => s) (hasDerivAt_id _) v
  rw [mul_one] at h
  exact h

/-- The coefficient of a one-form with respect to the parameter, constant outside the segment. -/
def coefficient (α : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ) (s : ℝ) : ℝ :=
  chartDirection (projIcc 0 1 zero_le_one s) * α (projIcc 0 1 zero_le_one s) (fun _ => unit)

/-- Away from the right end the coordinate change from the left chart is the identity. -/
theorem tangentCoordChange_left {w z : unitInterval} (hw : (w : ℝ) < 1) (hz : (z : ℝ) < 1)
    (u : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) w z z u = u := by
  have h1 : achart (EuclideanHalfSpace 1) w = achart (EuclideanHalfSpace 1) z := by
    apply Subtype.ext
    simp only [coe_achart]
    rw [Icc_chartedSpaceChartAt_of_le_top hw, Icc_chartedSpaceChartAt_of_le_top hz]
  have h2 : tangentCoordChange (𝓡∂ 1) w z z = tangentCoordChange (𝓡∂ 1) z z z := by
    unfold tangentCoordChange
    rw [h1]
  rw [h2]
  exact tangentCoordChange_self (mem_extChartAt_source z)

/-- The coefficient of a smooth one-form is continuous. -/
theorem continuous_coefficient {α : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ 1) α) :
    ContDiffOn ℝ ∞ (coefficient α) (Icc 0 1) ∧ Continuous (coefficient α) := by
  set ev := ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 1)) ℝ (fun _ : Fin 1 => unit)
  have hleft : ContDiffOn ℝ ∞ (coefficient α) (Ico 0 1) := by
    have key : ∀ s ∈ Ico (0 : ℝ) 1,
        s • unit ∈ (extChartAt (𝓡∂ 1) (0 : unitInterval)).target ∧
        coefficient α s = ev (formInChartB (𝓡∂ 1) (0 : unitInterval) α (s • unit)) := by
      intro s hs
      set z : unitInterval := ⟨s, hs.1, hs.2.le⟩
      have h0 : ((0 : unitInterval) : ℝ) < 1 := zero_lt_one
      have hz : z ∈ (extChartAt (𝓡∂ 1) (0 : unitInterval)).source := by
        rw [extChartAt_source, Icc_chartedSpaceChartAt_of_le_top h0]
        exact hs.2
      have hzs : extChartAt (𝓡∂ 1) (0 : unitInterval) z = s • unit := by
        ext j
        rw [Subsingleton.elim j 0]
        simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top h0, IccLeftChart, unit, z]
      refine ⟨hzs ▸ (extChartAt _ _).map_source hz, ?_⟩
      rw [← hzs, formInChartB, (extChartAt _ _).left_inv hz, coefficient,
        projIcc_of_mem _ ⟨hs.1, hs.2.le⟩]
      show chartDirection z * α z _ = α z _
      rw [chartDirection, if_pos hs.2, one_mul]
      refine congrArg _ (funext fun _ => ?_)
      show unit = tangentCoordChange (𝓡∂ 1) (0 : unitInterval) z z unit
      rw [tangentCoordChange_left h0 hs.2]
    refine ((ev.contDiff.comp_contDiffOn ((hα 0).comp
      ((contDiff_id.smul contDiff_const).contDiffOn) fun s hs => (key s hs).1))).congr
      fun s hs => (key s hs).2
  have hright : ContDiffOn ℝ ∞ (coefficient α) (Ioc 0 1) := by
    have key : ∀ s ∈ Ioc (0 : ℝ) 1,
        (1 - s) • unit ∈ (extChartAt (𝓡∂ 1) (1 : unitInterval)).target ∧
        coefficient α s = -ev (formInChartB (𝓡∂ 1) (1 : unitInterval) α ((1 - s) • unit)) := by
      intro s hs
      set z : unitInterval := ⟨s, hs.1.le, hs.2⟩
      have h1 : (1 : ℝ) ≤ ((1 : unitInterval) : ℝ) := le_rfl
      have hz : z ∈ (extChartAt (𝓡∂ 1) (1 : unitInterval)).source := by
        rw [extChartAt_source, Icc_chartedSpaceChartAt_of_top_le h1]
        exact hs.1
      have hzs : extChartAt (𝓡∂ 1) (1 : unitInterval) z = (1 - s) • unit := by
        ext j
        rw [Subsingleton.elim j 0]
        simp [extChartAt, Icc_chartedSpaceChartAt_of_top_le h1, IccRightChart, unit, z]
      refine ⟨hzs ▸ (extChartAt _ _).map_source hz, ?_⟩
      rw [← hzs, formInChartB, (extChartAt _ _).left_inv hz, coefficient,
        projIcc_of_mem _ ⟨hs.1.le, hs.2⟩]
      show chartDirection z * α z _ = -α z _
      rcases lt_or_eq_of_le hs.2 with h | h
      · have hneg : ∀ u : EuclideanSpace ℝ (Fin 1),
            tangentCoordChange (𝓡∂ 1) (1 : unitInterval) z z u = -u := by
          intro u
          have hcomp := tangentCoordChange_comp (I := 𝓡∂ 1) (w := z) (x := (1 : unitInterval))
            (y := z) (z := z) (v := -u) ⟨⟨mem_extChartAt_source z, hz⟩, mem_extChartAt_source z⟩
          rw [tangentCoordChange_Icc_of_lt_of_top 0 1 h hs.1 h1, neg_neg,
            tangentCoordChange_self (mem_extChartAt_source z)] at hcomp
          exact hcomp
        rw [chartDirection, if_pos h, one_mul]
        have key := apply_eq_mul_apply_unit (α z) (fun _ => -unit)
        have hval : ((-unit : EuclideanSpace ℝ (Fin 1))) 0 = -1 := by simp [unit]
        rw [hval, neg_one_mul] at key
        refine (neg_eq_iff_eq_neg.1 key.symm).trans (congrArg Neg.neg
          (congrArg _ (funext fun _ => ?_)))
        exact (hneg unit).symm
      · rw [chartDirection, if_neg (by simp [z, h]), neg_one_mul]
        have hz1 : z = 1 := Subtype.ext h
        refine congrArg Neg.neg (congrArg _ (funext fun _ => ?_))
        show unit = tangentCoordChange (𝓡∂ 1) (1 : unitInterval) z z unit
        rw [hz1, tangentCoordChange_self (mem_extChartAt_source _)]
    refine ((ev.contDiff.comp_contDiffOn ((hα 1).comp
      (((contDiff_const.sub contDiff_id).smul contDiff_const).contDiffOn)
        fun s hs => (key s hs).1)).neg).congr fun s hs => (key s hs).2
  have hon : ContDiffOn ℝ ∞ (coefficient α) (Icc 0 1) := by
    refine contDiffOn_of_locally_contDiffOn fun s hs => ?_
    rcases lt_or_ge s 1 with h | h
    · exact ⟨Iio 1, isOpen_Iio, h, hleft.mono fun t ht => ⟨ht.1.1, ht.2⟩⟩
    · exact ⟨Ioi 0, isOpen_Ioi, lt_of_lt_of_le zero_lt_one h,
        hright.mono fun t ht => ⟨ht.2, ht.1.2⟩⟩
  refine ⟨hon, ?_⟩
  have h := hon.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc 0 1 zero_le_one s).2
  exact h.congr fun s => by
    simp only [Function.comp_apply, coefficient]
    rw [projIcc_val zero_le_one]
    rfl

/-- A one-form is its coefficient times the differential of the parameter. -/
theorem coefficient_mul_dt (α : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ)
    (z : unitInterval) (v : Fin 1 → TangentSpace (𝓡∂ 1) z) :
    α z v = chartDirection z * coefficient α z * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (v 0) := by
  rw [coefficient, projIcc_val, ← mul_assoc, chartDirection_mul_self, one_mul, mul_comm]
  exact apply_eq_mul_apply_unit (α z) v

/-- **A smooth one-form on the segment has a primitive vanishing at `0`.** -/
theorem exists_primitive {α : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡∂ 1) α) :
    ∃ f : unitInterval → ℝ, IsSmoothForm (𝓡∂ 1) (ofFun f) ∧ f 0 = 0 ∧
      extDeriv (𝓡∂ 1) (ofFun f) = α := by
  obtain ⟨hon, hc⟩ := continuous_coefficient hα
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, coefficient α s
  have hder : ∀ t, HasDerivAt F (coefficient α t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF : ContDiffOn ℝ ∞ F (Icc 0 1) := by
    rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t _ => (hder t).differentiableAt.differentiableWithinAt, hon.congr fun t ht => ?_⟩
    exact (hder t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  refine ⟨fun z => F z, (isSmoothForm_ofFun_iff _).2 ?_, intervalIntegral.integral_same,
    funext fun z => ContinuousAlternatingMap.ext fun v => ?_⟩
  · exact hF.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc fun z => z.2
  · rw [extDeriv_ofFun_comp_apply z (hder z) v, coefficient_mul_dt α z v]

/-- The two end points. -/
abbrev Points : Type :=
  EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The end points in the segment. -/
def ends : Points → unitInterval :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The end points in the segment, as a smooth map. -/
abbrev endsMap : C^∞⟮𝓡 0, Points; 𝓡∂ 1, unitInterval⟯ :=
  ⟨ends, ContMDiff.sumElim contMDiff_const contMDiff_const⟩

/-- A set of end points, as an open set. -/
abbrev part (s : Set Points) : TopologicalSpace.Opens Points :=
  ⟨s, isOpen_discrete s⟩

/-- **The integral of a differential over the segment.** -/
theorem integral_extDeriv_ofFun {f : unitInterval → ℝ} (hf : IsSmoothForm (𝓡∂ 1) (ofFun f)) :
    integral (𝓡∂ 1) (Orientation.icc 0 1) (extDeriv (𝓡∂ 1) (ofFun f)) = f 1 - f 0 := by
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval := instIccChartedSpace 0 1
  let _ : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval := instIsManifoldIcc 0 1
  have hb : ((-Orientation.euclidean 0).sum (Orientation.euclidean 0)).IsBoundary ends
      (Orientation.icc 0 1) := Orientation.isBoundary_endpoints_icc 0 1 rfl rfl
  rw [Orientation.IsBoundary.integral_extDeriv_eq hb
    (ContMDiff.sumElim contMDiff_const contMDiff_const) hf, integral_endpoints]
  rfl

/-- The integral of the differential of the parameter is one. -/
theorem integral_dt : integral (𝓡∂ 1) (Orientation.icc 0 1) dt = 1 :=
  (integral_extDeriv_ofFun isSmoothForm_ofFun_coe).trans (by simp)

/-- A form of degree zero with vanishing pull-back vanishes at those end points. -/
theorem apply_ends_eq_zero {s : Set Points}
    (η : relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends s 0) {y : Points} (hy : y ∈ s) :
    η.1 (ends y) ![] = 0 := by
  have h := congrArg (fun a : TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ => a ![]) (η.2.2 y hy)
  rw [pullback_apply] at h
  rw [Subsingleton.elim (fun i : Fin 0 => mfderiv (𝓡 0) (𝓡∂ 1) ends y (![] i))
    (![] : Fin 0 → TangentSpace (𝓡∂ 1) (ends y))] at h
  exact h

/-- A smooth function vanishing on some end points is a relative form. -/
theorem ofFun_mem_relativeForms {s : Set Points} {f : unitInterval → ℝ}
    (hf : IsSmoothForm (𝓡∂ 1) (ofFun f)) (h : ∀ y ∈ s, f (ends y) = 0) :
    ofFun f ∈ relativeForms (𝓡∂ 1) unitInterval (𝓡 0) ends s 0 :=
  ⟨hf, fun y hy => ContinuousAlternatingMap.ext fun v => by
    rw [pullback_apply, ofFun_apply, h y hy]; rfl⟩

/-- Pull-backs to points of forms of positive degree vanish. -/
theorem pullback_ends_eq_zero {q : ℕ}
    (α : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) (y : Points) :
    pullback (𝓡 0) (𝓡∂ 1) ends α y = 0 := by
  ext v
  rw [pullback_apply]
  refine (α (ends y)).toContinuousMultilinearMap.map_coord_zero (0 : Fin (q + 1)) ?_
  have hv : v 0 = 0 := @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0) 0
  rw [hv]
  exact map_zero _

/-- Forms of degree two and more on the segment vanish, so their cohomology is zero. -/
theorem subsingleton_cohomology_of_two_le {s : Set Points} {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) q) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have key : ∀ c : (z : unitInterval) → TangentSpace (𝓡∂ 1) z [⋀^Fin q]→L[ℝ] ℝ, c = 0 :=
    fun c => eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) c
  exact congrArg _ (Subtype.ext (Subtype.ext ((key _).trans (key _).symm)))

/-- Relative to an end point there is no cohomology of degree zero. -/
theorem subsingleton_cohomology_zero {s : Set Points} (hs : s.Nonempty) :
    Subsingleton (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have key : ∀ c : LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1) unitInterval (𝓡 0) ends s 0),
      c.1.1 = 0 := by
    intro c
    obtain ⟨y, hy⟩ := hs
    funext z
    ext v
    rw [Subsingleton.elim v ![],
      eq_of_extDeriv_eq_zero c.1.2.1 (LinearMap.mem_ker.1 c.2) z (ends y),
      apply_ends_eq_zero c.1 hy]
    rfl
  exact congrArg _ (Subtype.ext (Subtype.ext ((key a).trans (key b).symm)))

/-- Relative to at most one end point there is no cohomology of degree one. -/
theorem subsingleton_cohomology_one {s : Set Points} (hs : s ≠ univ) :
    Subsingleton (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) 1) := by
  have hall :
      ∀ a : relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) 1, a = 0 := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨f, hf, h0, hd⟩ := exists_primitive a.1.2.1
    obtain ⟨p, hp⟩ : ∃ p, p ∉ s := by
      by_contra h
      push Not at h
      exact hs (eq_univ_of_forall h)
    have hpoint : ∀ y ∈ s, y = Sum.swap p := by
      intro y hy
      rcases p with p | p <;> rcases y with y | y
      · exact absurd (Subsingleton.elim y p ▸ hy) hp
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact absurd (Subsingleton.elim y p ▸ hy) hp
    set c := f (ends (Sum.swap p))
    set g : unitInterval → ℝ := fun z => f z + (-c)
    have hsum : ofFun g = ofFun f + ofFun (fun _ => -c) := by
      funext z
      ext v
      rfl
    have hg : IsSmoothForm (𝓡∂ 1) (ofFun g) :=
      hsum ▸ hf.add (isSmoothForm_constOfIsEmpty_const _)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨ofFun g, ofFun_mem_relativeForms hg fun y hy => by
      rw [hpoint y hy]; exact add_neg_cancel c⟩, ?_⟩
    show extDeriv (𝓡∂ 1) (ofFun g) = a.1.1
    rw [hsum]
    exact (extDeriv_add hf (isSmoothForm_constOfIsEmpty_const _)).trans
      ((congrArg₂ (· + ·) hd (extDeriv_constOfIsEmpty_const _)).trans (add_zero _))
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩

/-- The differential of the parameter as a closed form with any relative condition. -/
def closedDt (s : Set Points) :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1) unitInterval (𝓡 0) ends s 1) :=
  ⟨⟨dt, isSmoothForm_dt, fun y _ => pullback_ends_eq_zero dt y⟩, LinearMap.mem_ker.2 extDeriv_dt⟩

/-- **Relative to both end points the cohomology of degree one is the line of `dt`.** -/
theorem bijective_smul_classDt {s : Set Points} (hs : s = univ) :
    Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) 1 (closedDt s) := by
  subst hs
  constructor
  · intro c c' h
    simp only at h
    rw [← map_smul, ← map_smul] at h
    obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.eq _).1 h
    have hd : extDeriv (𝓡∂ 1) ζ.1 = c • dt - c' • dt := hζ
    have hsm := ζ.2.1
    rw [eq_ofFun ζ.1] at hd hsm
    have hint := integral_extDeriv_ofFun hsm
    rw [hd, apply_ends_eq_zero ζ (y := Sum.inr 0) (mem_univ _) |> fun e => (show
      ζ.1 1 ![] = 0 from e), (show ζ.1 0 ![] = 0 from
      apply_ends_eq_zero ζ (y := Sum.inl 0) (mem_univ _)), sub_zero] at hint
    have hsmul : c • dt - c' • dt = extDeriv (𝓡∂ 1) (ofFun fun z => (c - c') * z) := by
      funext z
      ext v
      rw [extDeriv_ofFun_comp_apply z (F := fun s => (c - c') * s)
        ((hasDerivAt_id _).const_mul _) v]
      show c * dt z v - c' * dt z v = _
      rw [dt_apply]
      ring
    rw [hsmul, integral_extDeriv_ofFun (f := fun z => (c - c') * (z : ℝ))
      ((isSmoothForm_ofFun_iff _).2 (contMDiff_const.mul contMDiff_subtypeVal_Icc))] at hint
    simpa [sub_eq_zero] using hint
  · intro a
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨f, hf, h0, hd⟩ := exists_primitive a.1.2.1
    refine ⟨f 1, ?_⟩
    simp only
    rw [← map_smul]
    refine (Submodule.Quotient.eq _).2 ?_
    let g : unitInterval → ℝ := fun z => (f 1) * z - f z
    have hsum : ofFun g = f 1 • ofFun (fun z => (z : ℝ)) - ofFun f := by
      funext z
      ext v
      rfl
    have hg : IsSmoothForm (𝓡∂ 1) (ofFun g) :=
      hsum ▸ (isSmoothForm_ofFun_coe.const_smul _).sub hf
    refine ⟨⟨ofFun g, ofFun_mem_relativeForms hg ?_⟩, ?_⟩
    · rintro (y | y) -
      · simp [g, ends, h0]
      · simp [g, ends]
    · show extDeriv (𝓡∂ 1) (ofFun g) = f 1 • dt - a.1.1
      rw [hsum, sub_eq_add_neg, ← neg_one_smul ℝ (ofFun f),
        extDeriv_add (isSmoothForm_ofFun_coe.const_smul _) (hf.const_smul _),
        extDeriv_smul, extDeriv_smul, hd, neg_one_smul, ← sub_eq_add_neg]
      rfl

/-- The constant one as a closed form relative to nothing. -/
def closedOne {s : Set Points} (hs : s = ∅) :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1) unitInterval (𝓡 0) ends s 0) :=
  ⟨⟨ofFun fun _ => 1, isSmoothForm_constOfIsEmpty_const 1, fun _ h => by
    rw [hs] at h; exact h.elim⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- **Relative to nothing the cohomology of degree zero is the line of the constants.** -/
theorem bijective_smul_classOne {s : Set Points} (hs : s = ∅) :
    Function.Bijective fun c : ℝ =>
      c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part s) 0 (closedOne hs) := by
  subst hs
  constructor
  · intro c c' h
    simp only at h
    rw [← map_smul, ← map_smul] at h
    have h0 := (Submodule.Quotient.eq _).1 h
    have h1 : (c • (closedOne (s := ∅) rfl).1.1 - c' • (closedOne (s := ∅) rfl).1.1) 0 ![] = 0 := by
      rw [show c • (closedOne (s := ∅) rfl).1.1 - c' • (closedOne (s := ∅) rfl).1.1 = 0 from h0]; rfl
    simpa [closedOne, sub_eq_zero] using h1
  · intro a
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine ⟨a.1.1 0 ![], ?_⟩
    simp only
    rw [← map_smul]
    refine congrArg _ (Subtype.ext (Subtype.ext ?_))
    funext z
    ext v
    rw [Subsingleton.elim v ![], eq_of_extDeriv_eq_zero a.1.2.1 (LinearMap.mem_ker.1 a.2) z 0]
    show a.1.1 0 ![] * 1 = _
    rw [mul_one]

end Manifold.IntervalForms

end
