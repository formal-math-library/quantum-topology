import Canon.Geometry.Manifold.Bordism.NormalSide.Sign

/-!
# The orientation induced on a piece of the boundary

A smooth embedding `ι` of a manifold without boundary into the boundary of an oriented manifold
with boundary, one dimension higher, induces an orientation of its source, and an
orientation-preserving diffeomorphism restricts to orientation-preserving maps of the ends.

## Main statements

* `TangentOrientation.exists_isBoundaryOrientation`: the induced orientation exists.
* `TangentOrientation.isPreservedBy_of_isBoundaryOrientation`: restrictions of
  orientation-preserving diffeomorphisms preserve the induced orientations; taken at the identity,
  the induced orientation is unique.
-/

noncomputable section

open Set Topology Filter Module NormalSide
open scoped Manifold ContDiff

namespace TangentOrientation

/-- A basis has one of two opposite orientations and not the other. -/
theorem basis_orientation_eq_neg_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin k) ℝ V) (o : Orientation ℝ V (Fin k)) :
    b.orientation = -o ↔ b.orientation ≠ o :=
  ⟨fun h h' => Module.Ray.ne_neg_self o (h'.symm.trans h), fun h => by
    rcases b.orientation_eq_or_eq_neg o with ho | ho
    · exact absurd ho.symm h
    · exact (_root_.neg_neg b.orientation).symm.trans (congrArg Neg.neg ho).symm⟩

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y] {ι : Y → M}

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 n) ∞ Y] in
/-- The image of a frame of `Y` at a point of the boundary, completed by any vector of negative
last coordinate, is a frame of `M`. -/
theorem exists_completedFrame (hι : Manifold.IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ ι)
    {y : Y}
    (hy : ι y ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M) (eb : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y))
    (u : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)) (hu : lastCoord n u < 0) :
    ∃ c : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)),
      (∀ i, c i.castSucc = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y (eb i)) ∧ c (Fin.last n) = u := by
  have hV : Fintype.card (Fin (n + 1)) = finrank ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)) := by
    show Fintype.card (Fin (n + 1)) = finrank ℝ (ModelE n)
    simp [Module.finrank_prod]
  set T : TangentSpace (𝓡 n) y →ₗ[ℝ] TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y) :=
    (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y).toLinearMap
  set l : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y) →ₗ[ℝ] ℝ := (lastCoord n : ModelE n →ₗ[ℝ] ℝ)
  have hli : LinearIndependent ℝ (T ∘ eb) :=
    eb.linearIndependent.map' T (LinearMap.ker_eq_bot.2 (mfderivInjective ι hι y))
  have hspan : Submodule.span ℝ (range (T ∘ eb)) ≤ LinearMap.ker l := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2
      (lastCoord_mfderiv ι y (lastCoord_eq_zero_of_mem_boundary hy) (eb i))
  exact ⟨basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_finSnoc.2 ⟨hli, fun h => (ne_of_lt hu) (LinearMap.mem_ker.1 (hspan h))⟩)
        hV,
    fun i => by simp [T, Fin.snoc_castSucc], by simp [Fin.snoc_last]⟩

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M] in
/-- At boundary points the derivative of a diffeomorphism keeps the closed half-space of tangent
vectors. -/
theorem lastCoord_mfderiv_nonneg {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M']
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M'] (φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) M
      M' ∞) (x : M)
    (hx : x ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M) (hφx : φ x ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M')
      {u : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) x}
    (hu : 0 ≤ lastCoord n u) : 0 ≤ lastCoord n (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) φ x
      u) := by
  set p := extChartAt ((𝓡 n).prod (𝓡∂ 1)) x x
  have hf := (lastCoord n).hasFDerivAt.comp_hasFDerivWithinAt p
    ((φ.mdifferentiable (by simp) x).hasMFDerivAt).2
  have h0 : lastCoord n (writtenInExtChartAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) x φ p) = 0 :=
    by
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
      (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).left_inv (mem_extChartAt_source x)]
    exact lastCoord_eq_zero_of_mem_boundary hφx
  have hmin : IsLocalMinOn (lastCoord n ∘ writtenInExtChartAt ((𝓡 n).prod (𝓡∂ 1))
    ((𝓡 n).prod (𝓡∂ 1)) x φ)
      (range ((𝓡 n).prod (𝓡∂ 1))) p := by
    refine Filter.Eventually.of_forall fun q => ?_
    show lastCoord n (writtenInExtChartAt ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) x φ p) ≤ _
    rw [h0, Function.comp_apply, writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
    exact (mem_range_iff _).1 (mem_range_self _)
  have hconv : Convex ℝ (range ((𝓡 n).prod (𝓡∂ 1))) := by
    rw [show range ((𝓡 n).prod (𝓡∂ 1)) = {v : ModelE n | 0 ≤ lastCoord n v} from
      Set.ext fun v => mem_range_iff v]
    exact convex_halfSpace_ge (lastCoord n).toLinearMap.isLinear 0
  have hp : p ∈ range ((𝓡 n).prod (𝓡∂ 1)) := extChartAt_target_subset_range x
    (mem_extChartAt_target x)
  have hpu : p + (show ModelE n from u) ∈ range ((𝓡 n).prod (𝓡∂ 1)) := by
    rw [mem_range_iff, map_add, lastCoord_eq_zero_of_mem_boundary hx, zero_add]
    exact hu
  exact hmin.hasFDerivWithinAt_nonneg hf (y := (show ModelE n from u))
    (mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hp hpu))

omit [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M] [IsManifold (𝓡 n) ∞ Y] in
/-- Two completed frames of one point compare alike with orientations of source and target. -/
theorem completedFrames_iff {y : Y} (hy : ι y ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M)
    (o : Orientation ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)) (Fin (n + 1)))
    (σ : Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n))
    (e e' : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y))
    (c c' : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)))
    (hc : ∀ i, c i.castSucc = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y (e i))
    (hc' : ∀ i, c' i.castSucc = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y (e' i))
    (hl : lastCoord n (c (Fin.last n)) < 0) (hl' : lastCoord n (c' (Fin.last n)) < 0)
    (h : c.orientation = o ↔ e.orientation = σ) :
    c'.orientation = o ↔ e'.orientation = σ :=
  orientation_iff_of_mul_pos (U := TangentSpace (𝓡 n) y)
    (V := TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y))
    (lastCoord n : ModelE n →ₗ[ℝ] ℝ) (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y).toLinearMap
    (fun u => lastCoord_mfderiv ι y (lastCoord_eq_zero_of_mem_boundary hy) u) o σ e' e c' c hc' hc
    (mul_pos_of_neg_of_neg hl' hl) h

/-- Every smooth embedding into the boundary of an oriented manifold has an induced orientation. -/
theorem exists_isBoundaryOrientation (o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) M (n + 1))
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ ι)
      (hr : range ι ⊆ ((𝓡 n).prod (𝓡∂ 1)).boundary M) :
    ∃ σ : TangentOrientation (𝓡 n) Y n, o.IsBoundaryOrientation ι σ.toFun := by
  classical
  let ν : ModelE n := (0, EuclideanSpace.single 0 (-1))
  have hν : lastCoord n ν < 0 := by simp [ν, lastCoord_apply]
  let eE : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  choose c hc hcl using fun y : Y =>
    exists_completedFrame hι (hr ⟨y, rfl⟩) (show Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) from eE)
      ν hν
  let σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n) := fun y =>
    if (c y).orientation = o.toFun (ι y) then
      (show Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) from eE).orientation
    else -(show Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) from eE).orientation
  have hσ : o.IsBoundaryOrientation ι σ := by
    intro y c' e' hc' hn'
    refine completedFrames_iff (hr ⟨y, rfl⟩) _ _ _ e' (c y) c' (hc y) hc'
      ((hcl y).symm ▸ hν) hn' ?_
    by_cases h : (c y).orientation = o.toFun (ι y)
    · simp [σ, h]
    · simp [σ, h, Module.Ray.ne_neg_self]
  refine ⟨⟨σ, fun y₀ => ?_⟩, hσ⟩
  let t := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) y₀
  let S := (chartAt (EuclideanSpace ℝ (Fin n)) y₀).source
  have hS : S ∈ 𝓝 y₀ :=
    (chartAt _ y₀).open_source.mem_nhds (mem_chart_source (EuclideanSpace ℝ (Fin n)) y₀)
  let e : Fin n → Y → TangentBundle (𝓡 n) Y := fun i y => ⟨y, t.symm y (eE i)⟩
  have he : ∀ i, ContinuousOn (e i) S := fun i =>
    t.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, mem_univ _⟩
  obtain ⟨U, hU, v, hv, so, hvb⟩ := o.exists_frame (ι y₀)
  have hvproj : ∀ j, ∀ x ∈ U, (v j x).proj = x := fun j x hx => by
    obtain ⟨b, hb, -⟩ := hvb x hx
    exact (hb j).1
  let b₀ : Basis (Fin (n + 1)) ℝ (ModelE n) :=
    (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).prod
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis).reindex finSumFinEquiv
  obtain ⟨bb₀, hbb₀, -⟩ := hvb (ι y₀) (mem_of_mem_nhds hU)
  have hcont : ContinuousAt (frameDet b₀ ι y₀ e (fun _ => ν) v) y₀ :=
    continuousAt_frameDet b₀ hι.contMDiff hS he (fun _ _ _ => rfl) continuousAt_const hU hv hvproj
      bb₀ fun j => (hbb₀ j).2
  have hne := eventually_frameAlong_det_ne_zero b₀ hι.contMDiff.continuous hU hv hvproj bb₀
    fun j => (hbb₀ j).2
  set D := frameDet b₀ ι y₀ e (fun _ => ν) v
  have key : ∀ y, y ∈ S → ι y ∈ U → ι y ∈ (extChartAt ((𝓡 n).prod (𝓡∂ 1)) (ι y₀)).source →
      b₀.det (frameAlong ι y₀ v y) ≠ 0 →
      D y ≠ 0 ∧ ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y),
        (∀ i, (e i y).proj = y ∧ b i = (e i y).2) ∧
          (b.orientation = σ y ↔ (0 < D y ↔ so)) := by
    intro y hy hyU hyc hney
    let B : TangentSpace (𝓡 n) y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv
    let eb : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) := eE.map B.symm
    have heb : ∀ i, eb i = t.symm y (eE i) := fun i =>
      (congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hy) (eE i)).trans
        (t.symmL_apply (R := ℝ) hy (eE i))
    obtain ⟨bb, hbb, hbo⟩ := hvb (ι y) hyU
    set u : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y) := tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) (ι y₀)
      (ι y) (ι y) ν
    have hu : lastCoord n u < 0 := lastCoord_tangentCoordChange_neg (hr ⟨y, rfl⟩) hyc hν
    have hu' : tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) (ι y) (ι y₀) (ι y) u = ν :=
      (tangentCoordChange_comp (I := (𝓡 n).prod (𝓡∂ 1))
        ⟨⟨hyc, mem_extChartAt_source (ι y)⟩, hyc⟩).trans
        (tangentCoordChange_self hyc)
    obtain ⟨c', hc', hcl'⟩ := exists_completedFrame hι (hr ⟨y, rfl⟩) eb u hu
    have hD : D y = bb.det c' := by
      refine frameDet_eq b₀ ι y₀ e (fun _ => ν) v bb c' (fun j => (hbb j).2) (fun i => ?_) ?_ hney
      · rw [hc' i, heb i]
      · rw [hcl']
        exact hu'
    refine ⟨hD ▸ (bb.isUnit_det c').ne_zero, eb, fun i => ⟨rfl, heb i⟩, ?_⟩
    have hV : Fintype.card (Fin (n + 1)) = finrank ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)) := by
      show Fintype.card (Fin (n + 1)) = finrank ℝ (ModelE n)
      simp [Module.finrank_prod]
    have := Module.Finite.of_basis bb
    have h1 := bb.orientation_eq_iff_det_pos c'
    rw [orientation_eq_iff_iff hV _ _ (o.toFun (ι y)), hbo, ← hD] at h1
    exact (hσ y c' eb hc' (hcl' ▸ hu)).symm.trans (iff_iff_of_iff_iff h1)
  have h₀ := key y₀ (mem_of_mem_nhds hS) (mem_of_mem_nhds hU) (mem_extChartAt_source (ι y₀))
    hne.self_of_nhds
  have hsign : ∀ᶠ y in 𝓝 y₀, (0 < D y ↔ 0 < D y₀) := by
    rcases lt_or_gt_of_ne h₀.1 with hlt | hgt
    · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with y hy
      exact ⟨fun _ => hgt, fun _ => hy⟩
  have hιc := hι.contMDiff.continuous.continuousAt (x := y₀)
  have hall : ∀ᶠ y in 𝓝 y₀, y ∈ S ∧ ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y),
      (∀ i, (e i y).proj = y ∧ b i = (e i y).2) ∧
        (b.orientation = σ y ↔ decide (0 < D y₀ ↔ so) = true) := by
    filter_upwards [hS, hιc hU, hιc (extChartAt_source_mem_nhds (I := (𝓡 n).prod (𝓡∂ 1)) (ι y₀)),
      hne, hsign]
      with y hy hyU hyc hney hs
    obtain ⟨-, b, hb, hbo⟩ := key y hy hyU hyc hney
    exact ⟨hy, b, hb, hbo.trans (by rw [decide_eq_true_iff, hs])⟩
  exact ⟨_, hall, e, fun i => (he i).mono fun y hy => hy.1, _, fun y hy => hy.2⟩

omit [IsManifold (𝓡 n) ∞ Y] in
/-- A diffeomorphism which preserves the orientations restricts, between two pieces of the
boundary, to a map which preserves the induced orientations. -/
theorem isPreservedBy_of_isBoundaryOrientation {M' Y' : Type*} [TopologicalSpace M']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M']
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ M'] [TopologicalSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y']
    {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) M (n + 1)}
    {o' : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) M' (n + 1)}
      (φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) M M' ∞)
    (a : Diffeomorph (𝓡 n) (𝓡 n) Y Y' ∞) {ι' : Y' → M'}
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ ι)
    (hι' : Manifold.IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ ι')
      (hr : range ι ⊆ ((𝓡 n).prod (𝓡∂ 1)).boundary M)
    (hr' : range ι' ⊆ ((𝓡 n).prod (𝓡∂ 1)).boundary M') (hcomp : φ ∘ ι = ι' ∘ a)
      (hφ : o.IsPreservedBy o' φ)
    {σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    {σ' : ∀ y : Y', Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientation ι σ) (h' : o'.IsBoundaryOrientation ι' σ') (y : Y)
    (e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y))
    (e' : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (a y)))
    (he : ∀ i, e' i = mfderiv (𝓡 n) (𝓡 n) a y (e i)) :
    e.orientation = σ y ↔ e'.orientation = σ' (a y) := by
  let ν : ModelE n := (0, EuclideanSpace.single 0 (-1))
  have hν : lastCoord n ν < 0 := by simp [ν, lastCoord_apply]
  obtain ⟨c, hc, hcl⟩ := exists_completedFrame hι (hr ⟨y, rfl⟩) e ν hν
  let Φ := φ.mfderivToContinuousLinearEquiv (by simp) (ι y)
  let d : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (φ (ι y))) := c.map
    Φ.toLinearEquiv
  have hd : ∀ i, d i.castSucc = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι' (a y) (e' i) := fun i => by
    show mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) φ (ι y) (c i.castSucc) = _
    rw [hc, he]
    have h1 := mfderiv_comp y (φ.mdifferentiable (by simp) (ι y))
      (hι.contMDiff.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp y (hι'.contMDiff.mdifferentiableAt (by simp) (x := a y))
      (a.mdifferentiable (by simp) y)
    rw [hcomp, h2] at h1
    exact (congrArg (fun L => L (e i)) h1).symm
  have hdl : lastCoord n (d (Fin.last n)) < 0 := by
    have hφb : φ (ι y) ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M' := by
      rw [show φ (ι y) = ι' (a y) from congrFun hcomp y]
      exact hr' ⟨a y, rfl⟩
    refine lt_of_not_ge fun hge => absurd hν (not_lt.2 ?_)
    have h5 := lastCoord_mfderiv_nonneg φ.symm (φ (ι y)) hφb
      ((φ.symm_apply_apply (ι y)).symm ▸ hr ⟨y, rfl⟩) hge
    have h3 := mfderiv_comp (ι y) (φ.symm.mdifferentiable (by simp) (φ (ι y)))
      (φ.mdifferentiable (by simp) (ι y))
    rw [show (⇑φ.symm ∘ ⇑φ) = id from funext φ.symm_apply_apply, mfderiv_id] at h3
    have h4 : mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) φ.symm (φ (ι y)) (d (Fin.last n)) = c
      (Fin.last n) :=
      (congrArg (fun L => L (c (Fin.last n))) h3).symm
    rw [h4, hcl] at h5
    exact h5
  have hpt : ∀ z (_ : φ (ι y) = z) (g : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) z)),
      (∀ i, g i = d i) → (g.orientation = o'.toFun z ↔ e.orientation = σ y) := by
    rintro _ rfl g hg
    obtain rfl : g = d := Basis.eq_of_apply_eq hg
    exact (hφ (ι y) c d fun i => rfl).symm.trans (h y c e hc (hcl ▸ hν))
  let d' : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι' (a y))) := d
  exact (hpt _ (congrFun hcomp y) d' fun _ => rfl).symm.trans (h' (a y) d' e' hd hdl)

end TangentOrientation
