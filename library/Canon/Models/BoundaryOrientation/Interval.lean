import Canon.Models.BoundaryOrientation.HalfLine

namespace Manifold.InducedOrientation.Interval

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement Manifold.BoundaryChart Set
  Manifold.BoundaryChartChange.HalfLine

/-- The sign of the chart of `[0, 1]` at `z`: `1` where it is `t ↦ t`, `-1` where it is
`t ↦ 1 - t`. -/
noncomputable def chartSign (z : Icc (0 : ℝ) 1) : ℝ := if (z : ℝ) < 1 then 1 else -1

/-- The chart sign is never zero. -/
theorem chartSign_ne_zero (z : Icc (0 : ℝ) 1) : chartSign z ≠ 0 := by
  unfold chartSign; split_ifs <;> norm_num

/-- Where both points use the same chart, the tangent chart change is the identity. -/
theorem tangentCoordChange_of_chartAt_eq {x₀ x : Icc (0 : ℝ) 1}
    (h : chartAt (EuclideanHalfSpace 1) x₀ = chartAt (EuclideanHalfSpace 1) x)
    (v : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) x₀ x x v = v := by
  have e : tangentCoordChange (𝓡∂ 1) x₀ x x = tangentCoordChange (𝓡∂ 1) x x x := by
    simp only [tangentCoordChange_def, extChartAt, h]
  rw [e, tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source _ x)]

/-- From the chart `t ↦ 1 - t` at `1` to the chart `t ↦ t` at an inner point, the tangent chart
change is `v ↦ -v`. -/
theorem tangentCoordChange_right_left {x₀ x : Icc (0 : ℝ) 1} (h₀ : ¬ (x₀ : ℝ) < 1)
    (hx : (x : ℝ) < 1) (hx0 : 0 < (x : ℝ)) (v : EuclideanSpace ℝ (Fin 1)) :
    tangentCoordChange (𝓡∂ 1) x₀ x x v = -v := by
  have c₀ : chartAt (EuclideanHalfSpace 1) x₀ = IccRightChart 0 1 :=
    Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h₀)
  have c : chartAt (EuclideanHalfSpace 1) x = IccLeftChart 0 1 :=
    Icc_chartedSpaceChartAt_of_le_top hx
  set c1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 : ℝ) with hc1
  set p := extChartAt (𝓡∂ 1) x₀ x with hp
  have hp0 : p 0 = 1 - (x : ℝ) := by
    simp [hp, extChartAt, c₀, IccRightChart, modelWithCornersEuclideanHalfSpace]
  have hA : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => -u + c1)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) p :=
    ((hasFDerivAt_id p).neg).add_const c1
  have hU : {u : EuclideanSpace ℝ (Fin 1) | 0 < u 0 ∧ u 0 < 1} ∈ nhds p := by
    refine IsOpen.mem_nhds ?_ ⟨by rw [hp0]; linarith, by rw [hp0]; linarith⟩
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
  have heq : ∀ u ∈ {u : EuclideanSpace ℝ (Fin 1) | 0 < u 0 ∧ u 0 < 1},
      (extChartAt (𝓡∂ 1) x ∘ (extChartAt (𝓡∂ 1) x₀).symm) u = -u + c1 := by
    rintro u ⟨hu0, hu1⟩
    ext i
    rw [Subsingleton.elim i 0]
    simp only [Function.comp_apply, extChartAt, c₀, c, OpenPartialHomeomorph.extend,
      PartialEquiv.coe_trans_symm, PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, IccRightChart_symm_apply,
      IccLeftChart_apply, modelWithCornersEuclideanHalfSpace, PartialEquiv.coe_symm_mk,
      Function.update_self, PiLp.add_apply, PiLp.neg_apply, hc1, WithLp.ofLp_toLp]
    rw [max_eq_left hu0.le, max_eq_left (by linarith)]
    ring
  have hg : HasFDerivWithinAt (extChartAt (𝓡∂ 1) x ∘ (extChartAt (𝓡∂ 1) x₀).symm)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (range (𝓡∂ 1)) p :=
    hA.hasFDerivWithinAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hU) heq)
      (heq p ⟨by rw [hp0]; linarith, by rw [hp0]; linarith⟩)
  have hpr : p ∈ range (𝓡∂ 1) := extChartAt_target_subset_range x₀
    ((extChartAt (𝓡∂ 1) x₀).map_source (by
      rw [extChartAt_source, c₀]; exact hx0))
  rw [tangentCoordChange_def, ← hp, hg.fderivWithin ((𝓡∂ 1).uniqueDiffOn p hpr)]
  rfl

/-- Read through the chart sign, every tangent chart change of `[0, 1]` is the identity. -/
theorem chartSign_mul_tangentCoordChange {x₀ x : Icc (0 : ℝ) 1}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 1) x₀).source) (v : EuclideanSpace ℝ (Fin 1)) :
    chartSign x * tangentCoordChange (𝓡∂ 1) x₀ x x v 0 = chartSign x₀ * v 0 := by
  unfold chartSign
  by_cases h₀ : (x₀ : ℝ) < 1 <;> by_cases h : (x : ℝ) < 1
  · rw [tangentCoordChange_of_chartAt_eq (by rw [Icc_chartedSpaceChartAt_of_le_top h₀,
      Icc_chartedSpaceChartAt_of_le_top h]) v, if_pos h, if_pos h₀]
  · rw [Icc_chartedSpaceChartAt_of_le_top h₀] at hx
    exact absurd hx h
  · rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h₀)] at hx
    rw [tangentCoordChange_right_left h₀ h hx v, if_pos h, if_neg h₀]
    simp
  · rw [tangentCoordChange_of_chartAt_eq (by rw [Icc_chartedSpaceChartAt_of_top_le
      (not_lt.1 h₀), Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h)]) v, if_neg h, if_neg h₀]

/-- The standard orientation form `dt` of `[0, 1]`: at `z`, read in the chart at `z`, it is
`v ↦ v₁` where the chart is `t ↦ t` and `v ↦ -v₁` where the chart is `t ↦ 1 - t`. -/
noncomputable def volI : VolumeForm (𝓡∂ 1) (Icc (0 : ℝ) 1) 1 where
  toFun z := chartSign z • form₁
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero z h := by
    have := DFunLike.congr_fun h fun _ => EuclideanSpace.single 0 1
    change chartSign z * form₁ _ = 0 at this
    exact chartSign_ne_zero z (by simpa [form₁_apply] using this)
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := chartSign x₀ * v 0 0)).congr fun x hx => ?_
    change chartSign x * (tangentCoordChange (𝓡∂ 1) x₀ x x (v 0)) 0 = _
    exact chartSign_mul_tangentCoordChange hx (v 0)

/-- The boundary of `[0, 1]` (its two end points). -/
abbrev B : Type := ↥((𝓡∂ 1).boundary (Icc (0 : ℝ) 1))

/-- The end point `0` of `[0, 1]`, a boundary point. -/
def bot : B := ⟨⊥, Icc_isBoundaryPoint_bot⟩

/-- The end point `1` of `[0, 1]`, a boundary point. -/
def top : B := ⟨⊤, Icc_isBoundaryPoint_top⟩

/-- A boundary point of `[0, 1]` lies in the chart at a boundary point `y₀` only if it has the
same chart sign as `y₀`. -/
theorem chartSign_eq_of_mem {y₀ y : Icc (0 : ℝ) 1} (h₀ : y₀ ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1))
    (h : y ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1))
    (hy : y ∈ (chartAt (EuclideanHalfSpace 1) y₀).source) : chartSign y = chartSign y₀ := by
  rw [boundary_Icc] at h₀ h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₀ h
  rcases h₀ with rfl | rfl <;> rcases h with rfl | rfl <;>
    simp_all [chartSign, IccLeftChart, IccRightChart]

/-- The `0`-form on `∂[0, 1]` with value `+1` at `1` and `-1` at `0`, for the restricted
charts. -/
noncomputable def volE :
    letI := Manifold.BoundaryChart.boundaryChartedSpace 1 (Icc (0 : ℝ) 1)
    haveI := isManifold_boundary 1 (Icc (0 : ℝ) 1)
    VolumeForm (𝓡 (1 - 1)) B (1 - 1) :=
  letI := Manifold.BoundaryChart.boundaryChartedSpace 1 (Icc (0 : ℝ) 1)
  haveI := isManifold_boundary 1 (Icc (0 : ℝ) 1)
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun i => i.elim0⟩
  { toFun := fun y => AlternatingMap.constOfIsEmpty ℝ _ (Fin (1 - 1)) (-chartSign y.1)
    finrank_eq := finrank_euclideanSpace_fin
    ne_zero := fun y h => chartSign_ne_zero y.1 (by
      have := DFunLike.congr_fun h fun i => i.elim0
      simpa using this)
    contMDiffOn_coord := fun y₀ _ => by
      refine (contMDiffOn_const (c := -chartSign y₀.1)).congr fun y hy => ?_
      have hy' := hy
      rw [((chartsRestrict_boundaryChartedSpace 1 (Icc (0 : ℝ) 1)).1 y₀).1] at hy'
      change -chartSign y.1 = -chartSign y₀.1
      rw [chartSign_eq_of_mem y₀.2 y.2 hy'] }

/-- The boundary restriction of `s • [v ↦ v₁]` is the `0`-form with value `-s`. -/
theorem boundaryRestriction_smul_form₁_apply (s : ℝ)
    (w : Fin (1 - 1) → boundaryHyperplane (1 - 1)) :
    boundaryRestriction (1 - 1) (s • form₁) w = -s := by
  rw [map_smul, AlternatingMap.smul_apply, boundaryRestriction_form₁_apply, smul_eq_mul]
  ring

/-- The boundary restriction of `dt` at an end point is not zero. -/
theorem boundaryRestriction_volI_ne_zero (y : B) :
    boundaryRestriction (1 - 1) (chartSign y.1 • form₁) ≠ 0 := fun h => by
  have := DFunLike.congr_fun h fun i => i.elim0
  rw [boundaryRestriction_smul_form₁_apply] at this
  exact chartSign_ne_zero y.1 (by simpa using this)

/-- The pointwise boundary orientation of `dt` at an end point `y` is the ray of
`(chartSign y • [v ↦ v₁])(-e₁, ·)`. -/
theorem boundary_volI (y : B) :
    FormOrientation.boundary (Quotient.mk _ volI) y =
      rayOfNeZero ℝ (boundaryRestriction (1 - 1) (chartSign y.1 • form₁))
        (boundaryRestriction_volI_ne_zero y) :=
  rfl

/-- For the restricted charts, the orientation `1 ↦ +1, 0 ↦ -1` of `∂[0, 1]` is induced by
`dt`. -/
theorem inducedBy_volE :
    InducedBy (n := 1) (M := Icc (0 : ℝ) 1)
      (Manifold.BoundaryChart.boundaryChartedSpace 1 _)
      (isManifold_boundary 1 _) (Quotient.mk _ volI) (Quotient.mk _ volE) := by
  let := Manifold.BoundaryChart.boundaryChartedSpace 1 (Icc (0 : ℝ) 1)
  have := isManifold_boundary 1 (Icc (0 : ℝ) 1)
  intro α' y β hβ hα hβo w
  have hα' := pos_iff_of_sameRay (Quotient.exact hα y) (α'.ne_zero y) (volE.ne_zero y) w
  rw [boundary_volI] at hβo
  have hβ' := pos_iff_of_sameRay ((ray_eq_iff _ _).1 hβo) hβ
    (boundaryRestriction_volI_ne_zero y) (fun i => toHyperplane (1 - 1) (w i))
  rw [hα', hβ', boundaryRestriction_smul_form₁_apply]
  rfl

/-- The check on `[0, 1]`: the induced orientation of `∂[0, 1]` is `1 ↦ +1, 0 ↦ -1`. -/
theorem boundaryOrientation_volI :
    boundaryOrientation (n := 1) (Quotient.mk _ volI) = Quotient.mk _ volE :=
  (eq_boundaryOrientation_of_inducedBy _ inducedBy_volE).symm

/-- A `0`-form that is not zero takes a nonzero value on the empty frame. -/
theorem apply_ne_zero_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : V [⋀^Fin 0]→ₗ[ℝ] ℝ} (hf : f ≠ 0) (w : Fin 0 → V) : f w ≠ 0 := fun h =>
  hf (AlternatingMap.ext fun w' => by rw [Subsingleton.elim w' w, h]; rfl)

/-- The check on `[0, 1]`: every `0`-form that represents the induced orientation of `∂[0, 1]`
is positive at `1` and negative at `0`. -/
theorem boundaryOrientation_volI_sign :
    letI := Manifold.BoundaryChart.boundaryChartedSpace 1 (Icc (0 : ℝ) 1)
    haveI := isManifold_boundary 1 (Icc (0 : ℝ) 1)
    ∀ α' : VolumeForm (𝓡 (1 - 1)) B (1 - 1),
      Quotient.mk _ α' = boundaryOrientation (n := 1) (Quotient.mk _ volI) →
      ∀ w : Fin (1 - 1) → EuclideanSpace ℝ (Fin (1 - 1)),
        0 < α'.toFun top w ∧ α'.toFun bot w < 0 := by
  let := Manifold.BoundaryChart.boundaryChartedSpace 1 (Icc (0 : ℝ) 1)
  have := isManifold_boundary 1 (Icc (0 : ℝ) 1)
  intro α' hα w
  rw [boundaryOrientation_volI] at hα
  have ht := pos_iff_of_sameRay (Quotient.exact hα top) (α'.ne_zero top) (volE.ne_zero top) w
  have hb := pos_iff_of_sameRay (Quotient.exact hα bot) (α'.ne_zero bot) (volE.ne_zero bot) w
  have vt : volE.toFun top w = 1 := by
    change -chartSign (⊤ : Icc (0 : ℝ) 1) = 1
    simp [chartSign]
  have vb : volE.toFun bot w = -1 := by
    change -chartSign (⊥ : Icc (0 : ℝ) 1) = -1
    simp [chartSign]
  rw [vt] at ht
  rw [vb] at hb
  refine ⟨ht.2 one_pos, lt_of_le_of_ne (not_lt.1 fun h => by linarith [hb.1 h]) ?_⟩
  exact apply_ne_zero_of_ne_zero (α'.ne_zero bot) w

end Manifold.InducedOrientation.Interval
