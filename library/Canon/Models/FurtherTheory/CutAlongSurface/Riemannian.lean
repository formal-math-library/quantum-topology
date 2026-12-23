/-
Surfaces in Riemannian 3-manifolds have short paths on their sides.
-/
import Canon.Models.FurtherTheory.CutAlongSurface.PathClosureCut
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Cutting a Riemannian 3-manifold along a surface

The charts of a Riemannian manifold have Lipschitz inverses near each point.  So, near a point where
a surface is a slice of a chart, two points on one side of the surface are joined on this side by a
path that is short when they are near each other.

## Main results

* `FurtherTheory.exists_lipschitzOnWith_extend_symm`: inverses of charts are Lipschitz near a point.
* `FurtherTheory.PathClosure.isCutAlongSurface_iff_of_riemannian`: cutting a compact Riemannian
  3-manifold along a properly embedded surface is taking the path-metric closure.
-/

open Bundle Set Metric MeasureTheory Filter Manifold Manifold3 TopManifold
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherTheory


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  {S : Set M}

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the preferred chart at a point of a Riemannian manifold is Lipschitz near the
point. -/
theorem exists_lipschitzOnWith_extChartAt_symm (x : M) :
    ∃ K : ℝ≥0, ∃ r > 0, ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∧
      LipschitzOnWith K (extChartAt I x).symm (ball (extChartAt I x x) r ∩ range I) := by
  obtain ⟨K, -, hK⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr, hsub⟩ := mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hK)
  have hconv : Convex ℝ (ball (extChartAt I x x) r ∩ range I) :=
    (convex_ball _ _).inter I.convex_range
  refine ⟨K, r, hr, fun z hz => (hsub hz).1, fun a ha b hb => ?_⟩
  rw [IsRiemannianManifold.out (I := I)]
  let η : ℝ → E := fun t => a + t • (b - a)
  have hη : MapsTo η (Icc 0 1) (ball (extChartAt I x x) r ∩ range I) :=
    fun t ht => hconv.add_smul_sub_mem ha hb ht
  have hηd : ∀ t, HasDerivAt η (b - a) t := fun t => by
    simpa [η] using ((hasDerivAt_id t).smul_const (b - a)).const_add a
  have hηm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) :=
    (contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const))).contMDiffOn
  refine (riemannianEDist_le_pathELength (γ := (extChartAt I x).symm ∘ η)
    ((contMDiffOn_extChartAt_symm x).comp hηm fun t ht => (hsub (hη ht)).1) (by simp [η])
    (by simp [η]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) I ((extChartAt I x).symm ∘ η) (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, K * ‖b - a‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hc : mfderivWithin 𝓘(ℝ, ℝ) I ((extChartAt I x).symm ∘ η) (Icc 0 1) t =
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (η t)).comp
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) :=
          mfderivWithin_comp t (mdifferentiableWithinAt_extChartAt_symm (hsub (hη ht)).1)
            (hηm.mdifferentiableOn one_ne_zero t ht) (fun s hs => (hη hs).2)
            (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ) = b - a := by
          rw [mfderivWithin_eq_fderivWithin]
          show fderivWithin ℝ η (Icc 0 1) t 1 = b - a
          rw [fderivWithin_derivWithin]
          exact (hηd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [hc]
        show ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (η t)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ))‖ₑ ≤ _
        rw [h1]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
        gcongr
        exact (hsub (hη ht)).2.le
    _ = K * edist a b := by
        simp [edist_comm a b, edist_eq_enorm_sub]

/-- The inverse of a chart of the maximal atlas of a Riemannian manifold is Lipschitz near each
point of the chart. -/
theorem exists_lipschitzOnWith_extend_symm {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {x : M} (hx : x ∈ e.source) :
    ∃ K : ℝ≥0, ∃ r > 0, ball (e.extend I x) r ∩ range I ⊆ (e.extend I).target ∧
      LipschitzOnWith K (e.extend I).symm (ball (e.extend I x) r ∩ range I) := by
  obtain ⟨K, r, hr, hsub, hK⟩ := exists_lipschitzOnWith_extChartAt_symm I x
  have hc : ContDiffWithinAt ℝ 1 (I.extendCoordChange e (chartAt H x)) (range I) (e.extend I x) :=
    I.contDiffWithinAt_extendCoordChange' he (IsManifold.chart_mem_maximalAtlas x) hx
      (mem_chart_source H x)
  obtain ⟨L, t, ht, hL⟩ := hc.exists_lipschitzOnWith I.convex_range
  have hsrc := I.extendCoordChange_source_mem_nhdsWithin' hx (mem_chart_source H x)
  have hball : I.extendCoordChange e (chartAt H x) ⁻¹' ball (extChartAt I x x) r ∈
      𝓝[range I] (e.extend I x) := by
    refine hc.continuousWithinAt (isOpen_ball.mem_nhds ?_)
    have : I.extendCoordChange e (chartAt H x) (e.extend I x) = extChartAt I x x :=
      congrArg (extChartAt I x) (e.extend_left_inv hx)
    rw [this]
    exact mem_ball_self hr
  obtain ⟨s, hs, hsub'⟩ := mem_nhdsWithin_iff.1 (inter_mem (inter_mem ht hsrc) hball)
  refine ⟨K * L, s, hs, fun z hz => ?_, fun a ha b hb => ?_⟩
  · exact (hsub' hz).1.2.1
  · have key : ∀ z ∈ ball (e.extend I x) s ∩ range I, (extChartAt I x).symm
        (I.extendCoordChange e (chartAt H x) z) = (e.extend I).symm z := fun z hz =>
      (extChartAt I x).left_inv (hsub' hz).1.2.2
    have hmem : ∀ z ∈ ball (e.extend I x) s ∩ range I, I.extendCoordChange e (chartAt H x) z ∈
        ball (extChartAt I x x) r ∩ range I := fun z hz =>
      ⟨(hsub' hz).2, extChartAt_target_subset_range x
        ((I.extendCoordChange e (chartAt H x)).map_source (hsub' hz).1.2).1⟩
    rw [← key a ha, ← key b hb]
    refine (hK (hmem a ha) (hmem b hb)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    exact hL (hsub' ha).1.1 (hsub' hb).1.1

/-- Near a point of a Riemannian manifold where `S` is an affine slice of a chart, points that are
connected off `S` are joined off `S` by short paths. -/
theorem exists_short_paths {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    {y : M} (hy : y ∈ e.source) {O : Set M} (hO : O ∈ 𝓝 y) (l : E →ᴬ[ℝ] ℝ)
    (hl : ∀ x ∈ O, x ∈ S ↔ l (e.extend I x) = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 y, ∀ C ⊆ V \ S, IsPreconnected C → ∀ p q : ↥Sᶜ, (p : M) ∈ C → (q : M) ∈ C →
      pathEDist S p q < ε := by
  obtain ⟨K, r, hr, hsub, hK⟩ := exists_lipschitzOnWith_extend_symm I he hy
  -- a small convex set of coordinates
  have h1 : (e.extend I).symm ⁻¹' O ∈ 𝓝 (e.extend I y) :=
    (e.continuousAt_extend_symm hy).preimage_mem_nhds (by rwa [e.extend_left_inv hy])
  have h2 : ∀ᶠ z in 𝓝 (e.extend I y), K * edist z (e.extend I y) < ε / 2 :=
    (((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (continuous_id.edist continuous_const)).tendsto' _ 0 (by simp)).eventually_lt_const
      (ENNReal.half_pos hε.ne')
  obtain ⟨s, hs, hss⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem h1 h2) (ball_mem_nhds _ hr))
  have hB : Convex ℝ (ball (e.extend I y) s ∩ range I) := (convex_ball _ _).inter I.convex_range
  have hz : ∀ z ∈ ball (e.extend I y) s ∩ range I, (e.extend I).symm z ∈ S → l z = 0 :=
    fun z hz hzS => by
      have := (hl _ (hss hz.1).1.1).1 hzS
      rwa [(e.extend I).right_inv (hsub ⟨(hss hz.1).2, hz.2⟩)] at this
  -- the estimate on one side of the slice
  have key : ∀ m : E →ᴬ[ℝ] ℝ, (∀ z, m z = 0 ↔ l z = 0) → ∀ p q : ↥Sᶜ,
      (p : M) ∈ e.source → (q : M) ∈ e.source → e.extend I p ∈ ball (e.extend I y) s →
      e.extend I q ∈ ball (e.extend I y) s → 0 < m (e.extend I p) → 0 < m (e.extend I q) →
      pathEDist S p q < ε := by
    intro m hm p q hp hq hpB hqB hmp hmq
    let D := (ball (e.extend I y) s ∩ range I) ∩ {z | 0 < m z}
    have hD : Convex ℝ D := hB.inter ((convex_Ioi (0 : ℝ)).affine_preimage m.toAffineMap)
    let f : ↥D → M := fun z => (e.extend I).symm z
    have hf : LipschitzWith K f := (hK.mono fun z (hz : z ∈ D) =>
      ⟨(hss hz.1.1).2, hz.1.2⟩).to_restrict
    have hfS : ∀ z, f z ∉ S := fun z h => z.2.2.out.ne' ((hm _).2 (hz z z.2.1 h))
    have hr : ∀ x : M, e.extend I x ∈ range I := fun x => ⟨_, rfl⟩
    have h := pathEDist_le_of_convex hD hf hfS ⟨_, ⟨hpB, hr p⟩, hmp⟩ ⟨_, ⟨hqB, hr q⟩, hmq⟩
    have hpe : (⟨f ⟨_, ⟨hpB, hr p⟩, hmp⟩, hfS _⟩ : ↥Sᶜ) = p := Subtype.ext (e.extend_left_inv hp)
    have hqe : (⟨f ⟨_, ⟨hqB, hr q⟩, hmq⟩, hfS _⟩ : ↥Sᶜ) = q := Subtype.ext (e.extend_left_inv hq)
    rw [hpe, hqe] at h
    calc pathEDist S p q ≤ K * edist (e.extend I p) (e.extend I q) := h
      _ ≤ K * (edist (e.extend I p) (e.extend I y) + edist (e.extend I q) (e.extend I y)) := by
        gcongr
        exact edist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := by
        rw [mul_add]
        exact ENNReal.add_lt_add (hss hpB).1.2 (hss hqB).1.2
      _ = ε := ENNReal.add_halves ε
  have hV : e.source ∩ e.extend I ⁻¹' ball (e.extend I y) s ∈ 𝓝 y :=
    inter_mem (e.open_source.mem_nhds hy)
      ((e.continuousAt_extend hy).preimage_mem_nhds (ball_mem_nhds _ hs))
  refine ⟨_, inter_mem hO hV, fun C hC hCc p q hp hq => ?_⟩
  have hne : ∀ x ∈ C, l (e.extend I x) ≠ 0 := fun x hx h => (hC hx).2 ((hl x (hC hx).1.1).2 h)
  have hcC : ContinuousOn (fun x => l (e.extend I x)) C := l.continuous.comp_continuousOn
    ((e.continuousOn_extend (I := I)).mono fun x hx => (e.extend_source (I := I)) ▸ (hC hx).1.2.1)
  have hno : ∀ x ∈ C, ∀ x' ∈ C, l (e.extend I x) < 0 → ¬ 0 < l (e.extend I x') :=
    fun x hx x' hx' h h' => by
      obtain ⟨z, hz, hz0⟩ := hCc.intermediate_value hx hx' hcC ⟨h.le, h'.le⟩
      exact hne z hz hz0
  rcases lt_or_gt_of_ne (hne p hp) with h | h
  · exact key (-l) (by simp) p q (hC hp).1.2.1 (hC hq).1.2.1 (hC hp).1.2.2 (hC hq).1.2.2
      (by simpa using h) (by simpa using lt_of_le_of_ne (not_lt.1 (hno p hp q hq h)) (hne q hq))
  · exact key l (fun _ => Iff.rfl) p q (hC hp).1.2.1 (hC hq).1.2.1 (hC hp).1.2.2 (hC hq).1.2.2 h
      (lt_of_le_of_ne (not_lt.1 fun h' => hno q hq p hp h' h) (hne q hq).symm)

/-- **Cutting a Riemannian 3-manifold.**  Let `S` be a properly embedded surface of a compact
Riemannian 3-manifold with boundary: closed, and near each of its points a coordinate plane of a
chart, which meets the boundary transversally.  The maps that cut along `S` are the map of the
path-metric closure of the complement of `S`, up to a homeomorphism over the 3-manifold. -/
theorem PathClosure.isCutAlongSurface_iff_of_riemannian {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ 3) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡∂ 3) x)]
    [IsRiemannianManifold (𝓡∂ 3) M] {S : Set M} (hS : IsClosed S)
    (hch : ∀ y ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) 1 M, y ∈ e.source ∧
      ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0) {X : Type*} [TopologicalSpace X] {ρ : X → M} :
    IsCutAlongSurface S ρ ↔ ∃ h : X ≃ₜ PathClosure S, ∀ x, PathClosure.toSpace (h x) = ρ x := by
  have hM : IsTopologicalManifold 3 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  refine PathClosure.isCutAlongSurface_iff (fun y ε hε => ?_) fun y => ?_
  · by_cases hy : y ∈ S
    · obtain ⟨e, he, hye, hl⟩ := hch y hy
      exact exists_short_paths (𝓡∂ 3) he hye (e.open_source.mem_nhds hye)
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toContinuousAffineMap
        hl hε
    · exact exists_short_paths (𝓡∂ 3) (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source _ y)
        (hS.isOpen_compl.mem_nhds hy) (ContinuousAffineMap.const ℝ _ 1)
        (fun x hx => iff_of_false hx one_ne_zero) hε
  · by_cases hy : y ∈ S
    · obtain ⟨e, -, hye, hl⟩ := hch y hy
      exact ⟨e.transHomeomorph splitLast, fun x hx => (hl x hx).trans (by
        show _ ↔ (splitLast (e x)).2 = 0
        rw [splitLast_snd]), hye⟩
    · exact exists_isSliceChart_of_notMem hM hS hy

end FurtherTheory
