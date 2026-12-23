import Canon.Lemmas.Manifold.CircleQuadrantAtlas
import Canon.Geometry.Manifold.Chain.Intersection
import Canon.Geometry.Manifold.Transversality
import Canon.Geometry.Manifold.Orientation


noncomputable section

namespace TorusMeridianLongitude

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

open Set Topology Filter Manifold LagrangianTorusModel
open scoped ContDiff

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "𝓠1" => modelWithCornersEuclideanQuadrant 1

def dMer : E1 →L[ℝ] E2 := (EuclideanSpace.proj (0 : Fin 1)).smulRight (pt 1 0)

def dLon : E1 →L[ℝ] E2 := (EuclideanSpace.proj (0 : Fin 1)).smulRight (pt 0 1)

lemma dMer_apply (v : E1) : dMer v = pt (v 0) 0 :=
  E2_ext (by simp [dMer]) (by simp [dMer])

lemma dLon_apply (v : E1) : dLon v = pt 0 (v 0) :=
  E2_ext (by simp [dLon]) (by simp [dLon])

def mer (θ : S) : Y2 := ((θ : T), (0 : T))

def lon (θ : S) : Y2 := ((0 : T), (θ : T))

lemma writtenInExtChartAt_mer (θ : S) :
    writtenInExtChartAt 𝓠1 (𝓡 2) θ mer =ᶠ[𝓝 (extChartAt 𝓠1 θ θ)]
      fun z ↦ dMer z + pt 0 (1 / 2) := by
  rw [extChartAt_S_self]
  have t : ∀ᶠ z in 𝓝 (pt1 (1 / 2)), z 0 ∈ Ioo (0:ℝ) 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [t] with z hz
  have hv : ((𝓠1).symm z).val = z := val_symm_quadrant hz.1.le
  rw [dMer_apply]
  change pt (rep (ctr θ) (((((𝓠1).symm z).val 0 + ctr θ : ℝ)) : T) - ctr θ)
      (rep (ctr 0) (0 : T) - ctr 0) = pt (z 0) 0 + pt 0 (1 / 2)
  rw [hv, rep_coe ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  have h0 : rep (ctr 0) (0 : T) - ctr 0 = 1 / 2 := rep_ctr 0
  rw [h0]
  exact E2_ext (by simp) (by simp)

lemma writtenInExtChartAt_lon (θ : S) :
    writtenInExtChartAt 𝓠1 (𝓡 2) θ lon =ᶠ[𝓝 (extChartAt 𝓠1 θ θ)]
      fun z ↦ dLon z + pt (1 / 2) 0 := by
  rw [extChartAt_S_self]
  have t : ∀ᶠ z in 𝓝 (pt1 (1 / 2)), z 0 ∈ Ioo (0:ℝ) 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [t] with z hz
  have hv : ((𝓠1).symm z).val = z := val_symm_quadrant hz.1.le
  rw [dLon_apply]
  change pt (rep (ctr 0) (0 : T) - ctr 0)
      (rep (ctr θ) (((((𝓠1).symm z).val 0 + ctr θ : ℝ)) : T) - ctr θ) =
        pt 0 (z 0) + pt (1 / 2) 0
  rw [hv, rep_coe ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  have h0 : rep (ctr 0) (0 : T) - ctr 0 = 1 / 2 := rep_ctr 0
  rw [h0]
  exact E2_ext (by simp) (by simp)

lemma continuous_mer : Continuous mer := continuous_id.prodMk continuous_const

lemma continuous_lon : Continuous lon := continuous_const.prodMk continuous_id

lemma hasMFDerivAt_mer (θ : S) : HasMFDerivAt 𝓠1 (𝓡 2) mer θ dMer := by
  refine ⟨continuous_mer.continuousAt, ?_⟩
  have h := writtenInExtChartAt_mer θ
  exact ((dMer.hasFDerivAt.add_const _).hasFDerivWithinAt).congr_of_eventuallyEq
    (nhdsWithin_le_nhds h) h.eq_of_nhds

lemma hasMFDerivAt_lon (θ : S) : HasMFDerivAt 𝓠1 (𝓡 2) lon θ dLon := by
  refine ⟨continuous_lon.continuousAt, ?_⟩
  have h := writtenInExtChartAt_lon θ
  exact ((dLon.hasFDerivAt.add_const _).hasFDerivWithinAt).congr_of_eventuallyEq
    (nhdsWithin_le_nhds h) h.eq_of_nhds

lemma contMDiff_mer : ContMDiff 𝓠1 (𝓡 2) ∞ mer := fun θ ↦ by
  rw [contMDiffAt_iff]
  refine ⟨continuous_mer.continuousAt, ?_⟩
  have h := writtenInExtChartAt_mer θ
  exact ((dMer.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    h).contDiffWithinAt

lemma contMDiff_lon : ContMDiff 𝓠1 (𝓡 2) ∞ lon := fun θ ↦ by
  rw [contMDiffAt_iff]
  refine ⟨continuous_lon.continuousAt, ?_⟩
  have h := writtenInExtChartAt_lon θ
  exact ((dLon.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    h).contDiffWithinAt

lemma mfderiv_mer (θ : S) : mfderiv 𝓠1 (𝓡 2) mer θ = dMer := (hasMFDerivAt_mer θ).mfderiv

lemma mfderiv_lon (θ : S) : mfderiv 𝓠1 (𝓡 2) lon θ = dLon := (hasMFDerivAt_lon θ).mfderiv


lemma mer_eq_lon_iff (x p : S) : mer x = lon p ↔ x = base ∧ p = base := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma mer_injective : Function.Injective mer := fun _ _ h ↦ congrArg Prod.fst h

lemma lon_injective : Function.Injective lon := fun _ _ h ↦ congrArg Prod.snd h

lemma addRight_mem_groupoid (c : E2) :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡 2) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨(contDiff_id.add (contDiff_const (c := c))).contDiffOn.congr fun _ _ ↦ rfl,
    (contDiff_id.add (contDiff_const (c := -c))).contDiffOn.congr fun _ _ ↦ rfl⟩

lemma chart2_trans_mem_maximalAtlas (a₁ a₂ : ℝ) (c : E2) :
    (chart2 a₁ a₂ ≫ₕ (Homeomorph.addRight c).toOpenPartialHomeomorph) ∈
      IsManifold.maximalAtlas (𝓡 2) ∞ Y2 := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he'
  have h1 : chart2 a₁ a₂ ∈ atlas E2 Y2 := ⟨a₁, a₂, rfl⟩
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡 2)).trans
      ((contDiffGroupoid ∞ (𝓡 2)).symm (addRight_mem_groupoid c))
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 2)) h1 he')
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ (𝓡 2)).trans
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 2)) he' h1)
      (addRight_mem_groupoid c)

def equivMerₗ : (E1 × ℝ) ≃ₗ[ℝ] E2 where
  toFun p := pt (p.1 0) p.2
  invFun w := (pt1 (w 0), w 1)
  map_add' p q := E2_ext (by simp) (by simp)
  map_smul' r p := E2_ext (by simp) (by simp)
  left_inv p := Prod.ext (E1_ext rfl) rfl
  right_inv w := E2_ext rfl rfl

def equivLonₗ : (E1 × ℝ) ≃ₗ[ℝ] E2 where
  toFun p := pt p.2 (p.1 0)
  invFun w := (pt1 (w 1), w 0)
  map_add' p q := E2_ext (by simp) (by simp)
  map_smul' r p := E2_ext (by simp) (by simp)
  left_inv p := Prod.ext (E1_ext rfl) rfl
  right_inv w := E2_ext rfl rfl

lemma zero_ne_neg_half : (0 : T) ≠ ((-1 / 2 : ℝ) : T) := by
  have h := coe_ne_of_mem (a := -1 / 2) (x := 0) ⟨by norm_num, by norm_num⟩
  simpa using h

lemma rep_neg_half_zero : rep (-1 / 2) (0 : T) = 0 := by
  have h := rep_coe (a := -1 / 2) (x := 0) ⟨by norm_num, by norm_num⟩
  simpa using h

lemma isImmersion_mer : IsImmersion 𝓠1 (𝓡 2) ∞ mer := by
  refine ⟨ℝ, inferInstance, inferInstance, fun θ ↦ ?_⟩
  refine IsImmersionAtOfComplement.mk_of_charts equivMerₗ.toContinuousLinearEquiv
    (chart1 (ctr θ))
    (chart2 (ctr θ) (-1 / 2) ≫ₕ (Homeomorph.addRight (pt 0 (-1 / 2))).toOpenPartialHomeomorph)
    (ne_ctr θ) ?_ (IsManifold.chart_mem_maximalAtlas θ)
    (chart2_trans_mem_maximalAtlas _ _ _) ?_ ?_
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨ne_ctr θ, zero_ne_neg_half⟩, trivial⟩
  · intro y hy
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hy, zero_ne_neg_half⟩, trivial⟩
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hv : ((𝓠1).symm z).val = z := (𝓠1).right_inv hz.2
    have h1 : ((𝓠1).symm z).val 0 ∈ Ioo (0:ℝ) 1 := hz.1
    rw [hv] at h1
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm]
    change pt (rep (ctr θ) (((((𝓠1).symm z).val 0 + ctr θ : ℝ)) : T) - ctr θ)
        (rep (-1 / 2) (0 : T) - (-1 / 2)) + pt 0 (-1 / 2) = pt (z 0) 0
    rw [hv, rep_coe ⟨by linarith [h1.1], by linarith [h1.2]⟩, rep_neg_half_zero]
    exact E2_ext (by simp) (by simp)

lemma isImmersion_lon : IsImmersion 𝓠1 (𝓡 2) ∞ lon := by
  refine ⟨ℝ, inferInstance, inferInstance, fun θ ↦ ?_⟩
  refine IsImmersionAtOfComplement.mk_of_charts equivLonₗ.toContinuousLinearEquiv
    (chart1 (ctr θ))
    (chart2 (-1 / 2) (ctr θ) ≫ₕ (Homeomorph.addRight (pt (-1 / 2) 0)).toOpenPartialHomeomorph)
    (ne_ctr θ) ?_ (IsManifold.chart_mem_maximalAtlas θ)
    (chart2_trans_mem_maximalAtlas _ _ _) ?_ ?_
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨zero_ne_neg_half, ne_ctr θ⟩, trivial⟩
  · intro y hy
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨zero_ne_neg_half, hy⟩, trivial⟩
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hv : ((𝓠1).symm z).val = z := (𝓠1).right_inv hz.2
    have h1 : ((𝓠1).symm z).val 0 ∈ Ioo (0:ℝ) 1 := hz.1
    rw [hv] at h1
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm]
    change pt (rep (-1 / 2) (0 : T) - (-1 / 2))
        (rep (ctr θ) (((((𝓠1).symm z).val 0 + ctr θ : ℝ)) : T) - ctr θ) + pt (-1 / 2) 0 =
          pt 0 (z 0)
    rw [hv, rep_coe ⟨by linarith [h1.1], by linarith [h1.2]⟩, rep_neg_half_zero]
    exact E2_ext (by simp) (by simp)

lemma isSmoothEmbedding_mer : IsSmoothEmbedding 𝓠1 (𝓡 2) ∞ mer :=
  ⟨isImmersion_mer, (continuous_mer.isClosedEmbedding mer_injective).isEmbedding⟩

lemma isSmoothEmbedding_lon : IsSmoothEmbedding 𝓠1 (𝓡 2) ∞ lon :=
  ⟨isImmersion_lon, (continuous_lon.isClosedEmbedding lon_injective).isEmbedding⟩

lemma boundary_S : (𝓠1).boundary S = ∅ := by
  ext θ
  simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  show extChartAt 𝓠1 θ θ ∈ interior (range 𝓠1)
  rw [extChartAt_S_self, mem_interior_iff_mem_nhds]
  have t : ∀ᶠ z in 𝓝 (pt1 (1 / 2)), 0 < z 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.eventually
      (lt_mem_nhds (by norm_num))
  exact Filter.mem_of_superset t fun z hz ↦ mem_range_quadrant (le_of_lt hz)

lemma isTransverse_mer_lon : IsTransverse 𝓠1 (𝓡 2) 𝓠1 mer lon := by
  intro x _ p _
  refine ⟨(hasMFDerivAt_mer x).mdifferentiableAt, (hasMFDerivAt_lon p).mdifferentiableAt, ?_⟩
  rw [mfderiv_mer, mfderiv_lon]
  refine eq_top_iff.2 fun w _ ↦ ?_
  rw [show w = dMer (pt1 (w 0)) + dLon (pt1 (w 1)) from
    E2_ext (by simp [dMer_apply, dLon_apply]) (by simp [dMer_apply, dLon_apply])]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

lemma isTransverse_lon_mer : IsTransverse 𝓠1 (𝓡 2) 𝓠1 lon mer := by
  intro x _ p _
  refine ⟨(hasMFDerivAt_lon x).mdifferentiableAt, (hasMFDerivAt_mer p).mdifferentiableAt, ?_⟩
  rw [mfderiv_mer, mfderiv_lon]
  refine eq_top_iff.2 fun w _ ↦ ?_
  rw [show w = dLon (pt1 (w 1)) + dMer (pt1 (w 0)) from
    E2_ext (by simp [dMer_apply, dLon_apply]) (by simp [dMer_apply, dLon_apply])]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩


def volY2 : VolumeForm (𝓡 2) Y2 (1 + 1) where
  toFun _ := std2.det
  finrank_eq := by simp
  ne_zero _ := std2.det_ne_zero
  contMDiffOn_coord x₀ v := contMDiffOn_const.congr fun x hx ↦ by
    change std2.det (fun i ↦ tangentCoordChange (𝓡 2) x₀ x x (v i)) = std2.det v
    rw [tangentCoordChange_Y2 x₀ x hx]
    rfl

def volY2neg : VolumeForm (𝓡 2) Y2 (1 + 1) where
  toFun _ := -std2.det
  finrank_eq := by simp
  ne_zero _ := neg_ne_zero.2 std2.det_ne_zero
  contMDiffOn_coord x₀ v := contMDiffOn_const.congr fun x hx ↦ by
    change -std2.det (fun i ↦ tangentCoordChange (𝓡 2) x₀ x x (v i)) = -std2.det v
    rw [tangentCoordChange_Y2 x₀ x hx]
    rfl

lemma volY2_mer_lon (x : Y2) :
    volY2.toFun x (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1)) = 1 := by
  have h : (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1) : Fin 2 → E2) =
      ⇑std2 := by
    funext i
    fin_cases i
    · change Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1) (Fin.castAdd 1 0) =
        std2 0
      rw [Fin.append_left]
      exact E2_ext (by simp [std2]) (by simp [std2])
    · change Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1) (Fin.natAdd 1 0) =
        std2 1
      rw [Fin.append_right]
      exact E2_ext (by simp [std2]) (by simp [std2])
  change std2.det (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1)) = 1
  rw [h, Module.Basis.det_self]

lemma volY2neg_mer_lon (x : Y2) :
    volY2neg.toFun x (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1)) = -1 := by
  change -std2.det (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1)) = -1
  rw [show std2.det (Fin.append (fun _ : Fin 1 ↦ pt 1 0) (fun _ : Fin 1 ↦ pt 0 1)) = 1 from
    volY2_mer_lon x]

lemma volY2_lon_mer (x : Y2) :
    volY2.toFun x (Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0)) = -1 := by
  have h : (Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0) : Fin 2 → E2) =
      ⇑std2 ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i
    · change Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0) (Fin.castAdd 1 0) =
        std2 (Equiv.swap (0 : Fin 2) 1 0)
      rw [Fin.append_left, Equiv.swap_apply_left]
      exact E2_ext (by simp [std2]) (by simp [std2])
    · change Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0) (Fin.natAdd 1 0) =
        std2 (Equiv.swap (0 : Fin 2) 1 1)
      rw [Fin.append_right, Equiv.swap_apply_right]
      exact E2_ext (by simp [std2]) (by simp [std2])
  change std2.det (Fin.append (fun _ : Fin 1 ↦ pt 0 1) (fun _ : Fin 1 ↦ pt 1 0)) = -1
  rw [h, AlternatingMap.map_swap _ _ (by decide), Module.Basis.det_self]

lemma lon_eq_mer_iff (x p : S) : lon x = mer p ↔ x = base ∧ p = base := by
  rw [eq_comm, mer_eq_lon_iff, and_comm]

def merMap (o : Orientation ℝ E1 (Fin 1)) : OrientedCornerMap.{0} (𝓡 2) Y2 1 where
  carrier := S
  orientation _ := o
  orientation_coordChange := orientation_coordChange_S o
  toFun := mer
  contMDiff_toFun := contMDiff_mer

def lonMap (o : Orientation ℝ E1 (Fin 1)) : OrientedCornerMap.{0} (𝓡 2) Y2 1 where
  carrier := S
  orientation _ := o
  orientation_coordChange := orientation_coordChange_S o
  toFun := lon
  contMDiff_toFun := contMDiff_lon

def meridian : OrientedCornerMap.{0} (𝓡 2) Y2 1 := merMap std1

def longitude : OrientedCornerMap.{0} (𝓡 2) Y2 1 := lonMap std1

def torusOrientation : FormOrientation (𝓡 2) Y2 (1 + 1) := Quotient.mk _ volY2

def torusOrientationNeg : FormOrientation (𝓡 2) Y2 (1 + 1) := Quotient.mk _ volY2neg

lemma not_isTransverse_mer_mer : ¬ IsTransverse 𝓠1 (𝓡 2) 𝓠1 mer mer := by
  intro h
  have h3 := (h base trivial base rfl).2.2
  rw [mfderiv_mer, sup_idem] at h3
  have hm : pt 0 1 ∈ LinearMap.range (dMer : E1 →ₗ[ℝ] E2) := by
    rw [show LinearMap.range (dMer : E1 →ₗ[ℝ] E2) = ⊤ from h3]
    trivial
  obtain ⟨v, hv⟩ := hm
  have h1 := congrArg (fun w : E2 ↦ w 1) hv
  simp [dMer_apply] at h1

end TorusMeridianLongitude
