import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SolidTorusCharts

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "H1" => EuclideanHalfSpace 1

/-- The product model `(ℝ × [0, ∞)) × ℝ`. -/
abbrev J : ModelWithCorners ℝ ((E1 × E1) × E1) (ModelProd (ModelProd E1 H1) E1) :=
  ((𝓡 1).prod (𝓡∂ 1)).prod (𝓡 1)

/-- The model `ℝ² × [0, ∞)` of 3-dimensional cobordisms. -/
abbrev K : ModelWithCorners ℝ (E2 × E1) (ModelProd E2 H1) := (𝓡 2).prod (𝓡∂ 1)

/-- The point `(x, y)` of `ℝ²`. -/
def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

/-- The point `x` of `ℝ`. -/
def pt1 (x : ℝ) : E1 := WithLp.toLp 2 ![x]

/-- A point of `ℝ` is determined by its coordinate. -/
theorem E1_ext {u v : E1} (h : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h

/-- A point of `ℝ²` is determined by its coordinates. -/
theorem E2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

/-- `(x, y) ↦ (x, y)` into `ℝ²` is continuous. -/
theorem continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- `x ↦ x` into `ℝ` is continuous. -/
theorem continuous_pt1 : Continuous pt1 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exact continuous_id

/-- The linear re-ordering `((a, b), c) ↦ ((a, c), b)`. -/
def Lin : ((E1 × E1) × E1) ≃L[ℝ] (E2 × E1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (pt (x.1.1 0) (x.2 0), x.1.2)
      invFun := fun y => ((pt1 (y.1 0), y.2), pt1 (y.1 1))
      map_add' := fun x y => by
        refine Prod.ext (E2_ext ?_ ?_) rfl <;> rfl
      map_smul' := fun r x => by
        refine Prod.ext (E2_ext ?_ ?_) rfl <;> rfl
      left_inv := fun x => Prod.ext (Prod.ext (E1_ext rfl) rfl) (E1_ext rfl)
      right_inv := fun y => Prod.ext (E2_ext rfl rfl) rfl }

/-- The re-ordering `((a, h), c) ↦ ((a, c), h)` of the model spaces. -/
def R : ModelProd (ModelProd E1 H1) E1 ≃ₜ ModelProd E2 H1 where
  toFun x := (pt (x.1.1 0) (x.2 0), x.1.2)
  invFun y := ((pt1 (y.1 0), y.2), pt1 (y.1 1))
  left_inv x := Prod.ext (Prod.ext (E1_ext rfl) rfl) (E1_ext rfl)
  right_inv y := Prod.ext (E2_ext rfl rfl) rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) ?_
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · exact continuous_snd.comp continuous_fst
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ continuous_snd) ?_
    · exact continuous_pt1.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
    · exact continuous_pt1.comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)

/-- The two models are matched by the re-orderings: `K ∘ R = Lin ∘ J`. -/
theorem K_R (x : ModelProd (ModelProd E1 H1) E1) : K (R x) = Lin (J x) := rfl

/-- The range of `K` is the preimage of the range of `J` under `Lin⁻¹`. -/
theorem mem_range_K {y : E2 × E1} : y ∈ range K ↔ Lin.symm y ∈ range J := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨R.symm z, ?_⟩
    rw [Lin.eq_symm_apply, ← K_R, R.apply_symm_apply]
  · rintro ⟨x, hx⟩
    refine ⟨R x, ?_⟩
    rw [K_R, hx, Lin.apply_symm_apply]

/-- On the range of `K`, `K⁻¹ = R ∘ J⁻¹ ∘ Lin⁻¹`. -/
theorem K_symm {y : E2 × E1} (hy : y ∈ range K) : K.symm y = R (J.symm (Lin.symm y)) := by
  obtain ⟨z, rfl⟩ := hy
  rw [K.left_inv, ← R.apply_symm_apply z, K_R, Lin.symm_apply_apply, J.left_inv]

section Product

variable (M N : Type*) [TopologicalSpace M] [ChartedSpace (ModelProd E1 H1) M]
  [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N] [ChartedSpace E1 N]
  [IsManifold (𝓡 1) ∞ N]

/-- The re-ordered product charts of `M × N`, on `ℝ² × [0, ∞)`. -/
@[reducible] def reorderCharts : ChartedSpace (ModelProd E2 H1) (M × N) where
  atlas := (fun e => e.trans R.toOpenPartialHomeomorph) ''
    atlas (ModelProd (ModelProd E1 H1) E1) (M × N)
  chartAt p := (chartAt (ModelProd (ModelProd E1 H1) E1) p).trans R.toOpenPartialHomeomorph
  mem_chart_source p := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact mem_chart_source _ p
  chart_mem_atlas p := ⟨_, chart_mem_atlas _ p, rfl⟩

attribute [local instance] reorderCharts

/-- With the re-ordered charts `M × N` is a smooth manifold with boundary on `ℝ² × [0, ∞)`. -/
theorem isManifold_reorder : IsManifold K ∞ (M × N) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
  have hG := ((contDiffGroupoid ∞ J).compatible hφ hφ').1
  refine ((Lin.contDiff.comp_contDiffOn (hG.comp Lin.symm.contDiff.contDiffOn
    (fun y hy => hy))).mono ?_).congr ?_
  · rintro y ⟨hy, hyK⟩
    have e := K_symm hyK
    refine ⟨?_, mem_range_K.1 hyK⟩
    simp only [mem_preimage, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      preimage_univ, inter_univ, univ_inter,
      mem_inter_iff, Function.comp_apply, OpenPartialHomeomorph.symm_source] at hy ⊢
    rw [e, Homeomorph.symm_apply_apply] at hy
    exact hy
  · rintro y ⟨-, hyK⟩
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      Homeomorph.toOpenPartialHomeomorph_symm_apply]
    rw [K_symm hyK, Homeomorph.symm_apply_apply]
    exact K_R _

attribute [local instance] isManifold_reorder

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- The identity of `M × N` is smooth from the product charts to the re-ordered charts; in
coordinates it is the linear re-ordering. -/
theorem contMDiff_id_J_K : ContMDiff J K ∞ (id : M × N → M × N) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  have h : (extChartAt K (id x) ∘ id ∘ (extChartAt J x).symm) =ᶠ[𝓝[range J] (extChartAt J x x)]
      Lin := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    rw [extChartAt_target] at hz
    obtain ⟨hz1, hz2⟩ := hz
    simp only [Function.comp_apply, id, extChartAt_coe, extChartAt_coe_symm]
    change K (R ((chartAt _ x) ((chartAt _ x).symm (J.symm z)))) = Lin z
    rw [(chartAt _ x).right_inv hz1, K_R, J.right_inv hz2]
  exact Lin.contDiff.contDiffWithinAt.congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- The identity of `M × N` is smooth from the re-ordered charts to the product charts. -/
theorem contMDiff_id_K_J : ContMDiff K J ∞ (id : M × N → M × N) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  have h : (extChartAt J (id x) ∘ id ∘ (extChartAt K x).symm) =ᶠ[𝓝[range K] (extChartAt K x x)]
      Lin.symm := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    rw [extChartAt_target] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hz1' : J.symm (Lin.symm z) ∈ (chartAt (ModelProd (ModelProd E1 H1) E1) x).target := by
      have h1 : R.symm (K.symm z) ∈ (chartAt (ModelProd (ModelProd E1 H1) E1) x).target := by
        have h0 : K.symm z ∈ ((chartAt (ModelProd (ModelProd E1 H1) E1) x).trans
            R.toOpenPartialHomeomorph).target := hz1
        rw [OpenPartialHomeomorph.trans_target] at h0
        exact h0.2
      rwa [K_symm hz2, R.symm_apply_apply] at h1
    simp only [Function.comp_apply, id, extChartAt_coe, extChartAt_coe_symm]
    change J ((chartAt _ x) ((chartAt _ x).symm (R.symm (K.symm z)))) = Lin.symm z
    rw [K_symm hz2, R.symm_apply_apply, (chartAt _ x).right_inv hz1',
      J.right_inv (mem_range_K.1 hz2)]
  exact Lin.symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))

/-- The identity of `M × N`, from the product charts to the re-ordered charts, is a
diffeomorphism. -/
def reorderDiffeo : Diffeomorph J K (M × N) (M × N) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := contMDiff_id_J_K M N
  contMDiff_invFun := contMDiff_id_K_J M N

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- The identity of `M × N` read from the product charts in the re-ordered charts is, near every
point, the linear re-ordering. -/
theorem writtenIn_id_J_K (x : M × N) :
    writtenInExtChartAt J K x (id : M × N → M × N) =ᶠ[𝓝[range J] (extChartAt J x x)] Lin := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  rw [extChartAt_target] at hz
  obtain ⟨hz1, hz2⟩ := hz
  simp only [writtenInExtChartAt, Function.comp_apply, id, extChartAt_coe, extChartAt_coe_symm]
  change K (R ((chartAt _ x) ((chartAt _ x).symm (J.symm z)))) = Lin z
  rw [(chartAt _ x).right_inv hz1, K_R, J.right_inv hz2]

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- The differential of the identity of `M × N`, from the product charts to the re-ordered charts,
is the linear re-ordering. -/
theorem mfderiv_id_J_K (x : M × N) :
    mfderiv J K (id : M × N → M × N) x = (Lin : (E1 × E1) × E1 →L[ℝ] E2 × E1) := by
  have hd : MDifferentiableAt J K (id : M × N → M × N) x :=
    (contMDiff_id_J_K M N x).mdifferentiableAt (by simp)
  have hx : extChartAt J x x ∈ range J :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have h := writtenIn_id_J_K M N x
  refine hd.mfderiv.trans ?_
  rw [h.fderivWithin_eq (h.eq_of_nhdsWithin hx)]
  exact (Lin : (E1 × E1) × E1 →L[ℝ] E2 × E1).fderivWithin (J.uniqueDiffOn _ hx)

/-- The linear re-ordering as a map of tangent spaces, product charts to re-ordered charts. -/
def linTS (p : M × N) : TangentSpace J p ≃ₗ[ℝ] TangentSpace K p := Lin.toLinearEquiv

/-- An orientation of `M × N` for the product charts, read in the re-ordered charts: each tangent
orientation is carried by the linear re-ordering, the differential of the identity. -/
def reorderOrientation {m : ℕ} (o : TangentOrientation J (M × N) m) :
    TangentOrientation K (M × N) m where
  toFun p := Orientation.map (Fin m) (linTS M N p) (o.toFun p)
  exists_frame p₀ := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame p₀
    refine ⟨U, hU, fun i p => tangentMap J K (id : M × N → M × N) (v i p), fun i => ?_, s,
      fun p hp => ?_⟩
    · exact (ContMDiff.continuous_tangentMap (contMDiff_id_J_K M N) (by simp)).comp_continuousOn
        (hv i)
    · obtain ⟨b, hb, hbo⟩ := h p hp
      refine ⟨b.map (linTS M N p), fun i => ⟨(hb i).1, ?_⟩, ?_⟩
      · change Lin (b i) = mfderiv J K (id : M × N → M × N) (v i p).proj (v i p).2
        rw [mfderiv_id_J_K, (hb i).2]
        rfl
      · rw [Module.Basis.orientation_map, (Orientation.map (Fin m) _).injective.eq_iff]
        exact hbo

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- A point is interior for the re-ordered charts iff it is interior for the product charts:
the re-ordering matches the interiors of the two model ranges. -/
theorem isInteriorPoint_reorder_iff (p : M × N) : K.IsInteriorPoint p ↔ J.IsInteriorPoint p := by
  change extChartAt K p p ∈ interior (range K) ↔ extChartAt J p p ∈ interior (range J)
  have e1 : extChartAt K p p = Lin (extChartAt J p p) := rfl
  have e2 : range K = Lin.symm.toHomeomorph ⁻¹' range J := Set.ext fun y => mem_range_K
  rw [e1, e2, ← Homeomorph.preimage_interior, mem_preimage,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.symm_apply_apply]

omit [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 1) ∞ N] in
/-- The boundary of `M × N` for the re-ordered charts is `∂M × N`. -/
theorem boundary_reorder : K.boundary (M × N) = ((𝓡 1).prod (𝓡∂ 1)).boundary M ×ˢ univ := by
  have h : K.boundary (M × N) = J.boundary (M × N) := by
    ext p
    change K.IsBoundaryPoint p ↔ J.IsBoundaryPoint p
    rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact isInteriorPoint_reorder_iff M N p
  rw [h, ModelWithCorners.boundary_prod, ModelWithCorners.Boundaryless.boundary_eq_empty]
  ext p
  simp [Set.prod]

end Product

/-- The product model `ℝ × ℝ` of two curves. -/
abbrev J2 : ModelWithCorners ℝ (E1 × E1) (ModelProd E1 E1) := (𝓡 1).prod (𝓡 1)

/-- The linear identification `(a, c) ↦ (a, c)` of `ℝ × ℝ` with `ℝ²`. -/
def Lin2 : (E1 × E1) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => pt (x.1 0) (x.2 0)
      invFun := fun y => (pt1 (y 0), pt1 (y 1))
      map_add' := fun _ _ => E2_ext rfl rfl
      map_smul' := fun _ _ => E2_ext rfl rfl
      left_inv := fun _ => Prod.ext (E1_ext rfl) (E1_ext rfl)
      right_inv := fun _ => E2_ext rfl rfl }

/-- The identification of the model spaces `ℝ × ℝ ≃ ℝ²`. -/
def R2 : ModelProd E1 E1 ≃ₜ E2 := Lin2.toHomeomorph

/-- The two models are matched: `𝓡 2 ∘ R2 = Lin2 ∘ J2`. -/
theorem K2_R2 (x : ModelProd E1 E1) : (𝓡 2) (R2 x) = Lin2 (J2 x) := rfl

section Product2

variable (N₁ N₂ : Type*) [TopologicalSpace N₁] [ChartedSpace E1 N₁] [IsManifold (𝓡 1) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace E1 N₂] [IsManifold (𝓡 1) ∞ N₂]

/-- The product charts of two curves, followed by `ℝ × ℝ ≃ ℝ²`. -/
@[reducible] def reorderCharts2 : ChartedSpace E2 (N₁ × N₂) where
  atlas := (fun e => e.trans R2.toOpenPartialHomeomorph) '' atlas (ModelProd E1 E1) (N₁ × N₂)
  chartAt p := (chartAt (ModelProd E1 E1) p).trans R2.toOpenPartialHomeomorph
  mem_chart_source p := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact mem_chart_source _ p
  chart_mem_atlas p := ⟨_, chart_mem_atlas _ p, rfl⟩

attribute [local instance] reorderCharts2

/-- With these charts the product of two curves is a smooth surface. -/
theorem isManifold_reorder2 : IsManifold (𝓡 2) ∞ (N₁ × N₂) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
  have hG := ((contDiffGroupoid ∞ J2).compatible hφ hφ').1
  have hR : ∀ y : E2, R2.symm y = J2.symm (Lin2.symm y) := fun _ => rfl
  refine ((Lin2.contDiff.comp_contDiffOn (hG.comp Lin2.symm.contDiff.contDiffOn
    (fun y hy => hy))).mono ?_).congr ?_
  · rintro y ⟨hy, -⟩
    refine ⟨?_, ⟨Lin2.symm y, rfl⟩⟩
    simp only [mem_preimage, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      preimage_univ, inter_univ, univ_inter, mem_inter_iff, Function.comp_apply,
      OpenPartialHomeomorph.symm_source, modelWithCornersSelf_coe_symm, id_eq] at hy ⊢
    rw [hR] at hy
    exact hy
  · rintro y -
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, modelWithCornersSelf_coe_symm, id_eq]
    rw [hR]
    exact K2_R2 _

omit [IsManifold (𝓡 1) ∞ N₁] [IsManifold (𝓡 1) ∞ N₂] in
/-- The identity of `N₁ × N₂` read from the product charts in the charts on `ℝ²` is, near every
point, the identification `ℝ × ℝ ≃ ℝ²`. -/
theorem writtenIn_id_J2 (x : N₁ × N₂) :
    writtenInExtChartAt J2 (𝓡 2) x (id : N₁ × N₂ → N₁ × N₂) =ᶠ[𝓝[range J2] (extChartAt J2 x x)]
      Lin2 := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  rw [extChartAt_target] at hz
  obtain ⟨hz1, hz2⟩ := hz
  simp only [writtenInExtChartAt, Function.comp_apply, id, extChartAt_coe, extChartAt_coe_symm]
  change (𝓡 2) (R2 ((chartAt _ x) ((chartAt _ x).symm (J2.symm z)))) = Lin2 z
  rw [(chartAt _ x).right_inv hz1, K2_R2, J2.right_inv hz2]

omit [IsManifold (𝓡 1) ∞ N₁] [IsManifold (𝓡 1) ∞ N₂] in
/-- The identity of `N₁ × N₂` is smooth from the product charts to the charts on `ℝ²`. -/
theorem contMDiff_id_J2 : ContMDiff J2 (𝓡 2) ∞ (id : N₁ × N₂ → N₁ × N₂) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  have h := writtenIn_id_J2 N₁ N₂ x
  exact Lin2.contDiff.contDiffWithinAt.congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (extChartAt_target_subset_range x (mem_extChartAt_target x)))

omit [IsManifold (𝓡 1) ∞ N₁] [IsManifold (𝓡 1) ∞ N₂] in
/-- The differential of the identity of `N₁ × N₂`, from the product charts to the charts on
`ℝ²`, is the identification `ℝ × ℝ ≃ ℝ²`. -/
theorem mfderiv_id_J2 (x : N₁ × N₂) :
    mfderiv J2 (𝓡 2) (id : N₁ × N₂ → N₁ × N₂) x = (Lin2 : E1 × E1 →L[ℝ] E2) := by
  have hd : MDifferentiableAt J2 (𝓡 2) (id : N₁ × N₂ → N₁ × N₂) x :=
    (contMDiff_id_J2 N₁ N₂ x).mdifferentiableAt (by simp)
  have hx : extChartAt J2 x x ∈ range J2 :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have h := writtenIn_id_J2 N₁ N₂ x
  refine hd.mfderiv.trans ?_
  rw [h.fderivWithin_eq (h.eq_of_nhdsWithin hx)]
  exact (Lin2 : E1 × E1 →L[ℝ] E2).fderivWithin (J2.uniqueDiffOn _ hx)

attribute [local instance] isManifold_reorder2

/-- The identification `ℝ × ℝ ≃ ℝ²` as a map of tangent spaces. -/
def linTS2 (p : N₁ × N₂) : TangentSpace J2 p ≃ₗ[ℝ] TangentSpace (𝓡 2) p := Lin2.toLinearEquiv

/-- An orientation of `N₁ × N₂` for the product charts, read in the charts on `ℝ²`. -/
def reorderOrientation2 {m : ℕ} (o : TangentOrientation J2 (N₁ × N₂) m) :
    TangentOrientation (𝓡 2) (N₁ × N₂) m where
  toFun p := Orientation.map (Fin m) (linTS2 N₁ N₂ p) (o.toFun p)
  exists_frame p₀ := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame p₀
    refine ⟨U, hU, fun i p => tangentMap J2 (𝓡 2) (id : N₁ × N₂ → N₁ × N₂) (v i p), fun i => ?_,
      s, fun p hp => ?_⟩
    · exact (ContMDiff.continuous_tangentMap (contMDiff_id_J2 N₁ N₂) (by simp)).comp_continuousOn
        (hv i)
    · obtain ⟨b, hb, hbo⟩ := h p hp
      refine ⟨b.map (linTS2 N₁ N₂ p), fun i => ⟨(hb i).1, ?_⟩, ?_⟩
      · change Lin2 (b i) = mfderiv J2 (𝓡 2) (id : N₁ × N₂ → N₁ × N₂) (v i p).proj (v i p).2
        rw [mfderiv_id_J2, (hb i).2]
        rfl
      · rw [Module.Basis.orientation_map, (Orientation.map (Fin m) _).injective.eq_iff]
        exact hbo

end Product2

end SolidTorusCharts
