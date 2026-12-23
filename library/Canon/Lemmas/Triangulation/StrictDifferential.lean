import Canon.Lemmas.Checks.WhiteheadTriangulation
import Canon.Lemmas.Triangulation.CoordinateDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Smooth functions and barycentric coordinates of a `C¹` triangulation

Near a point `x` of a manifold with a `C¹` triangulation a smooth function is strictly
differentiable along the triangulation: its differences at points of one simplex are, up to small
errors, a linear function of the differences of the barycentric coordinates.  Conversely the
coordinates are Lipschitz functions in charts.

## Main results

* `ContDiffWithinAt.eventually_norm_sub_le`: functions of class `C¹` on a convex set are strictly
  differentiable.
* `TriangulationB.IsOfClass.exists_forall_eventually_norm_sub_le_of_mem`: strict differentiability
  on the simplices of a triangulation.
* `TriangulationB.IsOfClass.exists_norm_coordinates_sub_le`: the coordinates are locally Lipschitz.
-/

open Set Filter Topology AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

/-- On a convex set a function of class `C¹` is strictly differentiable. -/
theorem ContDiffWithinAt.eventually_norm_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {C : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ 1 f C x) (hC : Convex ℝ C) (hx : x ∈ C) {L : E →L[ℝ] F}
    (hL : HasFDerivWithinAt f L C x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (x, x), p.1 ∈ C → p.2 ∈ C → ‖f p.1 - f p.2 - L (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖ := by
  rw [← zero_add (1 : WithTop ℕ∞), contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp),
    insert_eq_of_mem hx] at hf
  obtain ⟨u, hu, -, -, f', hf', hcont⟩ := hf
  have hLf : ∀ y ∈ C, L (y - x) = f' x (y - x) := fun y hy =>
    hL.unique_on (hf' x (mem_of_mem_nhdsWithin hx hu))
      (mem_tangentConeAt_of_segment_subset (hC.segment_subset hx hy))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hu
    (hcont.continuousWithinAt (Metric.closedBall_mem_nhds _ hε)))
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hδ) (Metric.ball_mem_nhds x hδ)]
    with p hp h1 h2
  have := ((convex_ball x δ).inter hC).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy => (hf' y (hball hy).1).mono inter_subset_right)
    (fun y hy => (dist_eq_norm (f' y) (f' x)).symm.trans_le (hball hy).2) ⟨hp.2, h2⟩ ⟨hp.1, h1⟩
  rwa [show L (p.1 - p.2) = f' x (p.1 - p.2) by
    rw [← sub_sub_sub_cancel_right p.1 p.2 x, map_sub L (p.1 - x), hLf _ h1, hLf _ h2, ← map_sub]]

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- The coordinates of a point lie in a closed simplex of the realisation. -/
theorem exists_coordinates_mem (x : M) : ∃ s ∈ T.faces, coordinates T x ∈ closedFace s := by
  obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  exact ⟨s, hs, h⟩

/-- Each point of a closed simplex of the realisation has coordinates. -/
theorem exists_coordinates_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s) : ∃ x, coordinates T x = y :=
  ⟨T.toHomeomorph ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩,
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)⟩

/-- The simplex of the vertices at which a point has non-zero coordinates. -/
theorem exists_carrier (x : M) : ∃ s ∈ T.faces, coordinates T x ∈ closedFace s ∧
    ∀ v, v ∈ s ↔ coordinates T x v ≠ 0 := by
  classical
  obtain ⟨s, hs, hx⟩ := exists_coordinates_mem (T := T) x
  refine ⟨s.filter (coordinates T x · ≠ 0), T.down_closed s hs _ (Finset.filter_subset _ _) ?_,
    ⟨hx.1, fun v hv => ?_⟩, fun v => ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h1 := hx.1.2
    rw [Finset.sum_eq_zero fun v _ => ?_] at h1
    · exact zero_ne_one h1
    · by_cases hv : v ∈ s
      · exact not_not.1 (h hv)
      · exact hx.2 v hv
  · by_cases hvs : v ∈ s
    · by_contra h
      exact hv (Finset.mem_filter.2 ⟨hvs, h⟩)
    · exact hx.2 v hvs
  · exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨by_contra fun hv => h (hx.2 v hv), h⟩⟩

/-- Near a point there are only simplices through it. -/
theorem eventually_forall_mem_closedFace (x : M) : ∀ᶠ y in 𝓝 x, ∀ s : Finset (Fin T.numVertices),
    coordinates T y ∈ closedFace s → coordinates T x ∈ closedFace s :=
  eventually_all.2 fun s => by
    by_cases hx : coordinates T x ∈ closedFace s
    · exact Eventually.of_forall fun _ _ => hx
    · exact ((continuous_coordinates.tendsto x).eventually
        ((isClosed_closedFace s).isOpen_compl.mem_nhds hx)).mono fun y hy h => absurd h hy

variable [ChartedSpace H M] [IsManifold I 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A smooth function is strictly differentiable on the simplices of a `C¹` triangulation.**  Near
a point `x` the differences of a function of class `C¹` at points of one simplex are, up to small
errors, a linear function of the differences of the barycentric coordinates, the same one for all
simplices. -/
theorem IsOfClass.exists_forall_eventually_norm_sub_le_of_mem (hT : T.IsOfClass I 1) {h : M → F}
    {x : M} (hh : ContMDiffAt I 𝓘(ℝ, F) 1 h x) :
    ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] F, L (coordinates T x) = 0 ∧ ∀ ε > 0,
      ∀ᶠ p in 𝓝 (x, x), ∀ s ∈ T.faces, coordinates T p.1 ∈ closedFace s →
        coordinates T p.2 ∈ closedFace s →
          ‖h p.1 - h p.2 - L (coordinates T p.1 - coordinates T p.2)‖ ≤
            ε * ‖coordinates T p.1 - coordinates T p.2‖ := by
  classical
  set X := coordinates T x with hX
  -- the triangulation as a function on the ambient space
  let g : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else x
  have hg : ∀ y : T.complex.stdRealization, g y = T.toHomeomorph y := fun y => dif_pos y.2
  have hgc : ∀ y, g (coordinates T y) = y := fun y =>
    (hg (T.toHomeomorph.symm y)).trans (T.toHomeomorph.apply_symm_apply y)
  have hC : ∀ s ∈ T.faces, X ∈ closedFace s → ContDiffWithinAt ℝ 1 (h ∘ g) (closedFace s) X := by
    intro s hs hx
    obtain ⟨g', hg', hsm, -⟩ := hT.2 s hs
    have heq : ∀ y ∈ closedFace s, g y = g' y := fun y hy =>
      (hg ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩).trans (hg' ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩⟩ hy).symm
    have h1 : ContMDiffWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 g (closedFace s) X :=
      (hsm X hx).congr heq (heq X hx)
    have h2 : ContMDiffAt I 𝓘(ℝ, F) 1 h (g X) := by rwa [hgc]
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h2.comp_contMDiffWithinAt X h1)
  have hD : ∀ s : Finset (Fin T.numVertices), ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] F,
      s ∈ T.faces → X ∈ closedFace s → HasFDerivWithinAt (h ∘ g) L (closedFace s) X := fun s => by
    by_cases hs : s ∈ T.faces ∧ X ∈ closedFace s
    · exact ⟨_, fun _ _ => ((hC s hs.1 hs.2).differentiableWithinAt one_ne_zero).hasFDerivWithinAt⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose L hL using hD
  -- the derivatives in the directions of the vertices
  have hB : ∀ v, ∃ w : F, ∀ s ∈ T.faces, X ∈ closedFace s → v ∈ s →
      L s (Pi.single v 1 - X) = w := fun v => by
    by_cases hv : ∃ t ∈ T.faces, X ∈ closedFace t ∧ v ∈ t
    · obtain ⟨t, ht, hxt, hvt⟩ := hv
      refine ⟨L t (Pi.single v 1 - X), fun s hs hxs hvs => ?_⟩
      exact ((hL s hs hxs).mono inter_subset_left).unique_on
        ((hL t ht hxt).mono inter_subset_right) (mem_tangentConeAt_of_segment_subset
          (((convex_closedFace s).inter (convex_closedFace t)).segment_subset ⟨hxs, hxt⟩
            ⟨single_mem_closedFace hvs, single_mem_closedFace hvt⟩))
    · exact ⟨0, fun s hs hxs hvs => absurd ⟨s, hs, hxs, hvs⟩ hv⟩
  choose B hB using hB
  let L₀ : (Fin T.numVertices → ℝ) →L[ℝ] F :=
    ∑ v, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v).smulRight (B v)
  have hL₀ : ∀ s ∈ T.faces, X ∈ closedFace s → ∀ d : Fin T.numVertices → ℝ, (∀ v ∉ s, d v = 0) →
      L₀ d = L s (d - (∑ v, d v) • X) := fun s hs hxs d hd => by
    have h1 : d - (∑ v, d v) • X = ∑ v, d v • (Pi.single v 1 - X) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      congr 1
      ext w
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum]
    simp only [L₀, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ s
    · rw [hB v s hs hxs hv]
    · rw [hd v hv, zero_smul, zero_smul]
  obtain ⟨s₀, hs₀, hx₀⟩ := exists_coordinates_mem (T := T) x
  refine ⟨L₀, by rw [hL₀ s₀ hs₀ hx₀ X hx₀.2, hx₀.1.2, one_smul, sub_self, map_zero],
    fun ε hε => ?_⟩
  have hcont : Tendsto (fun p : M × M => (coordinates T p.1, coordinates T p.2)) (𝓝 (x, x))
      (𝓝 (X, X)) :=
    ((continuous_coordinates.comp continuous_fst).prodMk
      (continuous_coordinates.comp continuous_snd)).tendsto (x, x)
  have hall : ∀ᶠ p in 𝓝 (x, x), ∀ s, s ∈ T.faces → X ∈ closedFace s →
      coordinates T p.1 ∈ closedFace s → coordinates T p.2 ∈ closedFace s →
        ‖h p.1 - h p.2 - L s (coordinates T p.1 - coordinates T p.2)‖ ≤
          ε * ‖coordinates T p.1 - coordinates T p.2‖ := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ T.faces ∧ X ∈ closedFace s
    · filter_upwards [hcont.eventually ((hC s hs.1 hs.2).eventually_norm_sub_le
        (convex_closedFace s) hs.2 (hL s hs.1 hs.2) hε)] with p hp _ _ h1 h2
      simpa only [Function.comp_apply, hgc] using hp h1 h2
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hs
  filter_upwards [hall, continuous_fst.continuousAt.eventually
    (eventually_forall_mem_closedFace (T := T) x)] with p hp hp1 s hs h1 h2
  have hx := hp1 s h1
  rw [hL₀ s hs hx _ fun v hv => by simp [h1.2 v hv, h2.2 v hv]]
  simpa [Finset.sum_sub_distrib, h1.1.2, h2.1.2] using hp s hs hx h1 h2

/-- Near a point `x` the differences of a function of class `C¹` at points whose barycentric
coordinates differ only where those of `x` do not vanish are, up to small errors, a linear function
of the differences of the coordinates. -/
theorem IsOfClass.exists_forall_eventually_norm_sub_le (hT : T.IsOfClass I 1) {h : M → F} {x : M}
    (hh : ContMDiffAt I 𝓘(ℝ, F) 1 h x) :
    ∃ L : (Fin T.numVertices → ℝ) →L[ℝ] F, ∀ ε > 0, ∀ᶠ p in 𝓝 (x, x),
      (∀ v, coordinates T x v = 0 → coordinates T p.1 v = coordinates T p.2 v) →
        ‖h p.1 - h p.2 - L (coordinates T p.1 - coordinates T p.2)‖ ≤
          ε * ‖coordinates T p.1 - coordinates T p.2‖ := by
  obtain ⟨L, -, hL⟩ := hT.exists_forall_eventually_norm_sub_le_of_mem hh
  refine ⟨L, fun ε hε => ?_⟩
  filter_upwards [hL ε hε, continuous_fst.continuousAt.eventually
    (eventually_forall_mem_closedFace (T := T) x)] with p hp hp1 hd
  obtain ⟨s, hs, h1⟩ := exists_coordinates_mem (T := T) p.1
  obtain ⟨t, -, ht⟩ := exists_coordinates_mem (T := T) p.2
  exact hp s hs h1 ⟨ht.1, fun v hv => by rw [← hd v ((hp1 s h1).2 v hv), h1.2 v hv]⟩

/-- On a closed simplex the barycentric coordinates of a `C¹` triangulation are Lipschitz near each
point, in the chart at this point. -/
theorem IsOfClass.exists_norm_coordinates_sub_le_simplex (hT : T.IsOfClass I 1) {x : M}
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hx : coordinates T x ∈ closedFace s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (x, x), coordinates T p.1 ∈ closedFace s →
      coordinates T p.2 ∈ closedFace s →
        ‖coordinates T p.1 - coordinates T p.2‖ ≤
          C * ‖extChartAt I x p.1 - extChartAt I x p.2‖ := by
  obtain ⟨G, L, δ, hδ, -, hG, hC, hL, hinj⟩ := hT.exists_chartFun (T.toHomeomorph.symm x) hs hx
  simp only [T.toHomeomorph.apply_symm_apply] at hG
  have hGc : ∀ y, coordinates T y ∈ closedFace s → G (coordinates T y) = extChartAt I x y :=
    fun y hy => (hG (T.toHomeomorph.symm y) hy).trans (by rw [T.toHomeomorph.apply_symm_apply])
  have hC' : ContDiffWithinAt ℝ 1 G (closedFace s) (coordinates T x) :=
    (hC _ ⟨hx, Metric.mem_ball_self hδ⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)))
  -- the directions of the simplex
  let D : Submodule ℝ (Fin T.numVertices → ℝ) :=
    { carrier := {v | (∀ i, i ∉ s → v i = 0) ∧ ∑ i, v i = 0}
      add_mem' := fun hv hw => ⟨fun i hi => by simp [hv.1 i hi, hw.1 i hi], by
        simp [Finset.sum_add_distrib, hv.2, hw.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c v hv => ⟨fun i hi => by simp [hv.1 i hi], by
        simp [← Finset.mul_sum, hv.2]⟩ }
  obtain ⟨c, hc, hanti⟩ := LinearMap.exists_antilipschitzWith (L.toLinearMap.domRestrict D)
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (hinj v v.2.1 v.2.2 hv))
  have hc0 : (0 : ℝ) < c := hc
  have hcont : Tendsto (fun p : M × M => (coordinates T p.1, coordinates T p.2)) (𝓝 (x, x))
      (𝓝 (coordinates T x, coordinates T x)) :=
    ((continuous_coordinates.comp continuous_fst).prodMk
      (continuous_coordinates.comp continuous_snd)).tendsto (x, x)
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [hcont.eventually (hC'.eventually_norm_sub_le (convex_closedFace s) hx hL
    (ε := (2 * (c : ℝ))⁻¹) (by positivity))] with p hp h1 h2
  have h3 := hp h1 h2
  rw [hGc _ h1, hGc _ h2] at h3
  have hd : coordinates T p.1 - coordinates T p.2 ∈ D :=
    ⟨fun i hi => by simp [h1.2 i hi, h2.2 i hi], by
      simp [Finset.sum_sub_distrib, h1.1.2, h2.1.2]⟩
  have h4 : ‖coordinates T p.1 - coordinates T p.2‖ ≤
      c * ‖L (coordinates T p.1 - coordinates T p.2)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist ⟨_, hd⟩ 0
  have h5 := norm_le_norm_sub_add (L (coordinates T p.1 - coordinates T p.2))
    (extChartAt I x p.1 - extChartAt I x p.2)
  rw [norm_sub_rev] at h5
  have h6 : (c : ℝ) * ((2 * (c : ℝ))⁻¹ * ‖coordinates T p.1 - coordinates T p.2‖) =
      ‖coordinates T p.1 - coordinates T p.2‖ / 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h5 hc0.le, mul_le_mul_of_nonneg_left h3 hc0.le]

omit [IsManifold I 1 M] in
/-- When the coordinates are Lipschitz on the parts of a small ball that lie in one simplex, they
are so on the ball. -/
theorem norm_coordinates_sub_le_of_closedFace {x : M} {r C : ℝ}
    (hr : Metric.ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target)
    (h : ∀ y ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r,
      ∀ z ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r,
      ∀ s ∈ T.faces, coordinates T y ∈ closedFace s → coordinates T z ∈ closedFace s →
        ‖coordinates T y - coordinates T z‖ ≤ C * ‖extChartAt I x y - extChartAt I x z‖)
    {y z : M} (hy : y ∈ (extChartAt I x).source ∩
      extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r)
    (hz : z ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r) :
    ‖coordinates T y - coordinates T z‖ ≤ C * ‖extChartAt I x y - extChartAt I x z‖ := by
  set φ := extChartAt I x
  let c : ℝ → E := fun a => AffineMap.lineMap (φ y) (φ z) a
  have hcb : ∀ a ∈ Icc (0 : ℝ) 1, c a ∈ Metric.ball (φ x) r ∩ range I := fun a ha =>
    ((convex_ball _ _).inter I.convex_range).lineMap_mem ⟨hy.2, mem_range_self _⟩
      ⟨hz.2, mem_range_self _⟩ ha
  have hc : ∀ a ∈ Icc (0 : ℝ) 1, c a ∈ φ.target := fun a ha => hr (hcb a ha)
  have hcs : ∀ a ∈ Icc (0 : ℝ) 1, φ.symm (c a) ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) r :=
    fun a ha => ⟨φ.map_target (hc a ha), by
      rw [mem_preimage, φ.right_inv (hc a ha)]
      exact (hcb a ha).1⟩
  let k : ℝ → Fin T.numVertices → ℝ := fun a => coordinates T (φ.symm (c a))
  have hcont : ContinuousOn k (Icc 0 1) :=
    (continuous_coordinates (T := T)).comp_continuousOn
      ((continuousOn_extChartAt_symm (I := I) x).comp AffineMap.lineMap_continuous.continuousOn hc)
  have hy0 : k 0 = coordinates T y := by
    simp only [k, c, AffineMap.lineMap_apply_zero, φ.left_inv hy.1]
  have hz1 : k 1 = coordinates T z := by
    simp only [k, c, AffineMap.lineMap_apply_one, φ.left_inv hz.1]
  rw [← hy0, ← hz1]
  refine Checks.WhiteheadTriangulation.norm_sub_le_of_cover hcont
    (A := fun s : {s // s ∈ T.faces} => Icc 0 1 ∩ k ⁻¹' closedFace s.1)
    (fun s => hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_closedFace _))
    (fun a ha => ?_) fun s a ha b hb => ?_
  · obtain ⟨s, hs, has⟩ := exists_coordinates_mem (T := T) (φ.symm (c a))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, ha, has⟩
  · have h1 := h _ (hcs a ha.1) _ (hcs b hb.1) s.1 s.2 ha.2 hb.2
    rw [φ.right_inv (hc a ha.1), φ.right_inv (hc b hb.1)] at h1
    have h2 : ‖c a - c b‖ = ‖φ y - φ z‖ * |a - b| := by
      have := dist_lineMap_lineMap (φ y) (φ z) a b
      simp only [dist_eq_norm, Real.norm_eq_abs] at this
      rw [this, mul_comm]
    rwa [h2, ← mul_assoc] at h1

/-- **The barycentric coordinates of a `C¹` triangulation are locally Lipschitz** in charts. -/
theorem IsOfClass.exists_norm_coordinates_sub_le (hT : T.IsOfClass I 1) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (x, x),
      ‖coordinates T p.1 - coordinates T p.2‖ ≤ C * ‖extChartAt I x p.1 - extChartAt I x p.2‖ := by
  classical
  have hsimplex : ∀ s : Finset (Fin T.numVertices), ∃ C : ℝ, 0 ≤ C ∧ (s ∈ T.faces →
      coordinates T x ∈ closedFace s → ∀ᶠ p in 𝓝 (x, x), coordinates T p.1 ∈ closedFace s →
        coordinates T p.2 ∈ closedFace s →
          ‖coordinates T p.1 - coordinates T p.2‖ ≤
            C * ‖extChartAt I x p.1 - extChartAt I x p.2‖) := fun s => by
    by_cases hs : s ∈ T.faces ∧ coordinates T x ∈ closedFace s
    · exact (hT.exists_norm_coordinates_sub_le_simplex hs.1 hs.2).imp fun C hC =>
        ⟨hC.1, fun _ _ => hC.2⟩
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose C hC0 hC using hsimplex
  set φ := extChartAt I x
  -- near `x` all points lie in the simplices through `x`
  obtain ⟨N, hN, hNp⟩ : ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N, ∀ s ∈ T.faces, coordinates T y ∈ closedFace s →
      coordinates T z ∈ closedFace s → ‖coordinates T y - coordinates T z‖ ≤ C s * ‖φ y - φ z‖ := by
    have h : ∀ᶠ p in 𝓝 (x, x), ∀ s, s ∈ T.faces → coordinates T x ∈ closedFace s →
        coordinates T p.1 ∈ closedFace s → coordinates T p.2 ∈ closedFace s →
          ‖coordinates T p.1 - coordinates T p.2‖ ≤ C s * ‖φ p.1 - φ p.2‖ :=
        eventually_all.2 fun s => by
      by_cases hs : s ∈ T.faces ∧ coordinates T x ∈ closedFace s
      · exact (hC s hs.1 hs.2).mono fun p hp _ _ => hp
      · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hs
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
    exact ⟨_, inter_mem (inter_mem hU hV) (eventually_forall_mem_closedFace (T := T) x),
      fun y hy z hz s hs h1 h2 =>
        hUV (mk_mem_prod hy.1.1 hz.1.2) s hs (hy.2 s h1) h1 h2⟩
  have hball : ∀ᶠ p in 𝓝[range I] (φ x), p ∈ φ.target ∧ φ.symm p ∈ N := by
    refine Eventually.and (extChartAt_target_mem_nhdsWithin (I := I) x)
      (eventually_nhdsWithin_of_eventually_nhds ?_)
    have := continuousAt_extChartAt_symm (I := I) x
    rw [ContinuousAt, extChartAt_to_inv] at this
    exact this.eventually hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.1 hball
  refine ⟨∑ s, C s, Finset.sum_nonneg fun s _ => hC0 s, ?_⟩
  have hnear : {y | y ∈ φ.source ∧ φ y ∈ Metric.ball (φ x) r} ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds (I := I) x)
      ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [prod_mem_nhds hnear hnear] with p hp
  have hmem : ∀ y ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, y ∈ N := fun y hy => by
    have := (hrN ⟨hy.2, mem_range_self _⟩).2
    rwa [φ.left_inv hy.1] at this
  exact norm_coordinates_sub_le_of_closedFace (fun q hq => (hrN hq).1)
    (fun y hy z hz s hs h1 h2 => (hNp y (hmem y hy) z (hmem z hz) s hs h1 h2).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun s _ => hC0 s) (Finset.mem_univ s))
        (norm_nonneg _))) hp.1 hp.2

end TriangulationB
