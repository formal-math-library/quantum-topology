/-
Local transports of the oriented frame bundle.
-/
import Canon.Lemmas.Manifold.FrameBundleLift

/-!
# Transport of frames near a point

Near a point `x₀` of an oriented manifold a positively oriented frame at `x` is moved to a
positively oriented frame at `y` by keeping its coordinates in the chart at `x₀`.  The result
depends continuously on the frame and on `y`.  So the projection of the oriented frame bundle
has local transports, hence the covering homotopy property
(`ContinuousMap.exists_lift_homotopy_of_forall_local`).

## Main statement

* `Manifold.OrientedFrameBundle.exists_isOpen_transport`: the local transports.
-/

open scoped Manifold Topology
open Module

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The projection of the oriented frame bundle has local transports: every point `x₀` has an
open neighbourhood `U` and a map `T` such that, for a frame `q` at a point of `U` and a point
`y` of `U`, the frame `T q y` is a frame at `y` and depends continuously on `(q, y)`, and
`T q y = q` when `y` is the base point of `q`. -/
theorem exists_isOpen_transport (o : Orientation I M) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ T : OrientedFrameBundle o → M → OrientedFrameBundle o,
      ContinuousOn (fun z : OrientedFrameBundle o × M => T z.1 z.2)
        {z | proj z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q y, proj q ∈ U → y ∈ U → proj (T q y) = y) ∧ ∀ q, proj q ∈ U → T q (proj q) = q := by
  classical
  obtain ⟨V, hVsub, hVo, hxV⟩ := eventually_nhds_iff.1 (o.locally_const x₀)
  set U : Set M := V ∩ (chartAt H x₀).source with hUdef
  have hUo : IsOpen U := hVo.inter (chartAt H x₀).open_source
  have hVsub' : ∀ y, ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I x₀, y ∈ V →
      (∀ v, A v = tangentCoordChange I y x₀ y v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun y) = o.toFun x₀ := by
    intro y
    by_cases hy : y ∈ V
    · obtain ⟨A, h1, h2⟩ := hVsub y hy
      exact ⟨A, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨LinearEquiv.refl ℝ E, fun h => absurd h hy⟩
  choose A hA' using hVsub'
  have hA : ∀ y ∈ V, ∀ v, A y v = tangentCoordChange I y x₀ y v := fun y hy => (hA' y hy).1
  have hAo : ∀ y ∈ V, _root_.Orientation.map (Fin (finrank ℝ E)) (A y) (o.toFun y) =
      o.toFun x₀ := fun y hy => (hA' y hy).2
  have hsrc : ∀ y ∈ U, y ∈ (extChartAt I x₀).source := fun y hy => by
    rw [extChartAt_source]
    exact hy.2
  have hsymm : ∀ y ∈ U, ∀ u : TangentSpace I x₀,
      (A y).symm u = tangentCoordChange I x₀ y y u := fun y hy u =>
    (LinearEquiv.symm_apply_eq (A y)).2 ((hA y hy.1 _).trans
      ((tangentCoordChange_comp ⟨⟨hsrc y hy, mem_extChartAt_source y⟩, hsrc y hy⟩).trans
        (tangentCoordChange_self (hsrc y hy)))).symm
  -- the coordinates of the vectors of a frame in the chart at `x₀`
  let w : OrientedFrameBundle o → Fin (finrank ℝ E) → E := fun q i =>
    ((trivializationAt E (TangentSpace I) x₀) (q.1.2 i)).2
  have hw : ∀ q : OrientedFrameBundle o, ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q.1.1),
      (∀ i, q.1.2 i = ⟨q.1.1, b i⟩) → ∀ i, w q i = tangentCoordChange I q.1.1 x₀ q.1.1 (b i) := by
    intro q b hv i
    change ((trivializationAt E (TangentSpace I) x₀) (q.1.2 i)).2 = _
    rw [hv i]
    rfl
  -- the transported frame
  have hframe : ∀ q : OrientedFrameBundle o, ∀ y, proj q ∈ U → y ∈ U →
      IsOrientedFrame o (y, fun i => ⟨y, tangentCoordChange I x₀ y y (w q i)⟩) := by
    intro q y hq hy
    obtain ⟨b, hbo, hv⟩ := q.2
    have hq1 : q.1.1 ∈ V := hq.1
    have hor : ((b.map (A q.1.1)).map (A y).symm).orientation = o.toFun y := by
      rw [Basis.orientation_map, Basis.orientation_map, hbo, hAo _ hq1, ← hAo y hy.1,
        ← Orientation.map_symm, Equiv.symm_apply_apply]
    refine ⟨(b.map (A q.1.1)).map (A y).symm, hor, fun i => ?_⟩
    change (⟨y, tangentCoordChange I x₀ y y (w q i)⟩ : TangentBundle I M) =
      ⟨y, (A y).symm (A q.1.1 (b i))⟩
    congr 1
    exact (congrArg (tangentCoordChange I x₀ y y)
      ((hw q b hv i).trans (hA _ hq1 (b i)).symm)).trans (hsymm y hy _).symm
  let T : OrientedFrameBundle o → M → OrientedFrameBundle o := fun q y =>
    if h : proj q ∈ U ∧ y ∈ U then
      ⟨(y, fun i => ⟨y, tangentCoordChange I x₀ y y (w q i)⟩), hframe q y h.1 h.2⟩
    else q
  refine ⟨U, hUo, ⟨hxV, mem_chart_source H x₀⟩, T, ?_, fun q y hq hy => ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous fun z : {z : OrientedFrameBundle o × M | proj z.1 ∈ U ∧ z.2 ∈ U} =>
        (⟨(z.1.2, fun i => ⟨z.1.2, tangentCoordChange I x₀ z.1.2 z.1.2 (w z.1.1 i)⟩),
          hframe z.1.1 z.1.2 z.2.1 z.2.2⟩ : OrientedFrameBundle o) := by
      have hy : Continuous fun z : {z : OrientedFrameBundle o × M | proj z.1 ∈ U ∧ z.2 ∈ U} =>
          z.1.2 := continuous_snd.comp continuous_subtype_val
      refine Continuous.subtype_mk (hy.prodMk (continuous_pi fun i => ?_)) _
      -- the coordinates are continuous
      have hwc : Continuous fun z : {z : OrientedFrameBundle o × M | proj z.1 ∈ U ∧ z.2 ∈ U} =>
          w z.1.1 i := by
        have h1 : Continuous fun z : {z : OrientedFrameBundle o × M | proj z.1 ∈ U ∧ z.2 ∈ U} =>
            z.1.1.1.2 i :=
          (continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val)))
        have h2 := (trivializationAt E (TangentSpace I) x₀).continuousOn
        refine continuous_snd.comp (h2.comp_continuous h1 fun z => ?_)
        rw [Bundle.Trivialization.mem_source]
        obtain ⟨b, -, hv⟩ := z.1.1.2
        rw [hv i]
        exact z.2.1.2
      refine continuous_iff_continuousAt.2 fun z₁ => ?_
      rw [FiberBundle.continuousAt_totalSpace]
      refine ⟨hy.continuousAt, ?_⟩
      have hev : ∀ᶠ z in 𝓝 z₁, ((trivializationAt E (TangentSpace I) z₁.1.2)
          (⟨z.1.2, tangentCoordChange I x₀ z.1.2 z.1.2 (w z.1.1 i)⟩ : TangentBundle I M)).2 =
            tangentCoordChange I x₀ z₁.1.2 z.1.2 (w z.1.1 i) := by
        have hs : ∀ᶠ z in 𝓝 z₁, z.1.2 ∈ (chartAt H z₁.1.2).source :=
          hy.continuousAt (chart_source_mem_nhds H z₁.1.2)
        filter_upwards [hs] with z hs
        change tangentCoordChange I z.1.2 z₁.1.2 z.1.2
          (tangentCoordChange I x₀ z.1.2 z.1.2 (w z.1.1 i)) = _
        exact tangentCoordChange_comp
          ⟨⟨hsrc _ z.2.2, mem_extChartAt_source _⟩, by rwa [extChartAt_source]⟩
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have hopen : IsOpen ((extChartAt I x₀).source ∩ (extChartAt I z₁.1.2).source) :=
        (isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source z₁.1.2)
      have hat : ContinuousAt (tangentCoordChange I x₀ z₁.1.2) z₁.1.2 :=
        (continuousOn_tangentCoordChange x₀ z₁.1.2).continuousAt
          (hopen.mem_nhds ⟨hsrc _ z₁.2.2, mem_extChartAt_source _⟩)
      exact (ContinuousAt.comp (g := tangentCoordChange I x₀ z₁.1.2)
        (f := fun z : {z : OrientedFrameBundle o × M | proj z.1 ∈ U ∧ z.2 ∈ U} => z.1.2) hat
        hy.continuousAt).clm_apply hwc.continuousAt
    refine hcont.congr fun z => ?_
    have h1 : T z.1.1 z.1.2 = ⟨(z.1.2, fun i => ⟨z.1.2,
        tangentCoordChange I x₀ z.1.2 z.1.2 (w z.1.1 i)⟩), hframe z.1.1 z.1.2 z.2.1 z.2.2⟩ :=
      dif_pos z.2
    exact h1.symm
  · have h1 : T q y = ⟨(y, fun i => ⟨y, tangentCoordChange I x₀ y y (w q i)⟩), hframe q y hq hy⟩ :=
      dif_pos ⟨hq, hy⟩
    rw [h1]
    rfl
  · have h1 : T q (proj q) = ⟨(proj q, fun i => ⟨proj q,
        tangentCoordChange I x₀ (proj q) (proj q) (w q i)⟩), hframe q (proj q) hq hq⟩ :=
      dif_pos ⟨hq, hq⟩
    rw [h1]
    obtain ⟨b, hbo, hv⟩ := q.2
    refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    change (⟨q.1.1, tangentCoordChange I x₀ q.1.1 q.1.1 (w q i)⟩ : TangentBundle I M) = q.1.2 i
    rw [hv i, hw q b hv i]
    congr 1
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hsrc _ hq⟩,
      mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))

end OrientedFrameBundle

end Manifold
