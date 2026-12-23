/-
Composites and inverses of orientation-preserving homeomorphisms of manifolds with boundary.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Topology.LocalDegree
import Canon.Topology.OrientationPreserving

/-!
# Composites and inverses of orientation-preserving homeomorphisms

A homeomorphism between manifolds of one dimension sends interior points to interior points, by
invariance of domain.  Granting this, composites and inverses of orientation-preserving
homeomorphisms preserve orientation, and so does the identity, with or without boundary.

* `Manifold.Orientation.HomeomorphPreserves.trans_of_isInteriorPoint`
* `Manifold.Orientation.HomeomorphPreserves.symm_of_isInteriorPoint`
* `Manifold.Orientation.homeomorphPreserves_id`
* `Manifold.Orientation.homeomorphPreserves_linear`
* `Manifold.Orientation.HomeomorphPreserves.isOrientationPreservingAt`
-/

open scoped Manifold Topology
open Module Set Metric

namespace Manifold

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- The identity homeomorphism preserves every orientation. -/
theorem homeomorphPreserves_id (o : Orientation I M) :
    o.HomeomorphPreserves o (Homeomorph.refl M) := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  refine ⟨LinearEquiv.refl ℝ _, (extChartAt I x).target, fun p => p.1, ?_, ?_, ?_, ?_⟩
  · refine (Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
  · exact mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  · exact continuous_fst.continuousOn
  · intro v hv
    refine ⟨?_, ?_, fun t _ => Iff.rfl⟩
    · exact ((extChartAt I x).right_inv hv).symm
    · rfl

/-- A composite of orientation-preserving homeomorphisms preserves orientation, if the first
sends interior points to interior points: the two deformations are carried out one after the
other. -/
theorem HomeomorphPreserves.trans_of_isInteriorPoint [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''} {h : M ≃ₜ M'}
    {h' : M' ≃ₜ M''}
    (hh : o.HomeomorphPreserves o' h) (hh' : o'.HomeomorphPreserves o'' h')
    (hint : ∀ x, I.IsInteriorPoint x → I'.IsInteriorPoint (h x)) :
    o.HomeomorphPreserves o'' (h.trans h') := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨A₁, U₁, G₁, hA₁, hU₁, hG₁, hv₁⟩ := homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  obtain ⟨A₂, U₂, G₂, hA₂, hU₂, hG₂, hv₂⟩ :=
    homeomorphPreserves_iff_forall_exists_chart.1 hh' (h x) (hint x hx)
  set p : E := extChartAt I x x with hp
  set q : E' := extChartAt I' (h x) (h x) with hq
  set r : E'' := extChartAt I'' (h' (h x)) (h' (h x)) with hr
  have hpU₁ : p ∈ U₁ := mem_of_mem_nhds hU₁
  have hG₁p : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (p, t) = q := fun t ht => ((hv₁ p hpU₁).2.2 t ht).2 rfl
  -- a neighbourhood of `p` on which the first deformation stays in `U₂`
  have hev : ∀ᶠ v in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, (v, t) ∈ U₁ ×ˢ Icc (0 : ℝ) 1 → G₁ (v, t) ∈ U₂ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousWithinAt G₁ (U₁ ×ˢ Icc (0 : ℝ) 1) (p, t) := hG₁ (p, t) ⟨hpU₁, ht⟩
    have hU₂' : U₂ ∈ 𝓝 (G₁ (p, t)) := by rwa [hG₁p t ht]
    exact eventually_nhdsWithin_iff.1 (hc.eventually hU₂')
  have hV₀ : (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) ∈ 𝓝 p :=
    extChartAt_preimage_mem_nhds
      (h.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (h x)))
  refine ⟨A₁.trans A₂, U₁ ∩ (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) ∩
      {v | ∀ t ∈ Icc (0 : ℝ) 1, (v, t) ∈ U₁ ×ˢ Icc (0 : ℝ) 1 → G₁ (v, t) ∈ U₂},
    fun z => G₂ (G₁ (z.1, min (2 * z.2) 1), max (2 * z.2 - 1) 0), ?_,
    Filter.inter_mem (Filter.inter_mem hU₁ hV₀) hev, ?_, ?_⟩
  · refine (Orientation.PreservesAt.reindex_map_trans A₁ A₂ A₁.finrank_eq A₂.finrank_eq
      (A₁.trans A₂).finrank_eq (o.toFun x)).trans ?_
    exact (congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr A₂.finrank_eq)
      (_root_.Orientation.map _ A₂ t)) hA₁).trans hA₂
  · have hmin : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
    have hmax : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → max (2 * t - 1) 0 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
    have hK1 : ContinuousOn (fun z : E × ℝ => G₁ (z.1, min (2 * z.2) 1))
        ((U₁ ∩ (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) ∩
          {v | ∀ t ∈ Icc (0 : ℝ) 1, (v, t) ∈ U₁ ×ˢ Icc (0 : ℝ) 1 → G₁ (v, t) ∈ U₂}) ×ˢ
          Icc (0 : ℝ) 1) :=
      hG₁.comp (Continuous.continuousOn (by fun_prop)) (fun z hz => ⟨hz.1.1.1, hmin _ hz.2⟩)
    have hK2 : Continuous (fun z : E × ℝ => max (2 * z.2 - 1) 0) := by fun_prop
    have hK : ContinuousOn (fun z : E × ℝ => (G₁ (z.1, min (2 * z.2) 1), max (2 * z.2 - 1) 0))
        ((U₁ ∩ (extChartAt I x).symm ⁻¹' (h ⁻¹' (extChartAt I' (h x)).source) ∩
          {v | ∀ t ∈ Icc (0 : ℝ) 1, (v, t) ∈ U₁ ×ˢ Icc (0 : ℝ) 1 → G₁ (v, t) ∈ U₂}) ×ˢ
          Icc (0 : ℝ) 1) :=
      hK1.prodMk hK2.continuousOn
    exact hG₂.comp hK (fun z hz =>
      ⟨hz.1.2 _ (hmin _ hz.2) ⟨hz.1.1.1, hmin _ hz.2⟩, hmax _ hz.2⟩)
  · intro v hv
    have hvU₁ : v ∈ U₁ := hv.1.1
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, G₁ (v, t) ∈ U₂ := fun t ht => hv.2 t ht ⟨hvU₁, ht⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have e1 : min (2 * (0 : ℝ)) 1 = 0 := by norm_num
      have e2 : max (2 * (0 : ℝ) - 1) 0 = 0 := by norm_num
      simp only [e1, e2]
      rw [(hv₂ _ (hin 0 h0)).1, (hv₁ v hvU₁).1, (extChartAt I' (h x)).left_inv hv.1.2]
      rfl
    · have e1 : min (2 * (1 : ℝ)) 1 = 1 := by norm_num
      have e2 : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
      simp only [e1, e2]
      have k1 := (hv₂ _ (hin 1 h1)).2.1
      have k2 := (hv₁ v hvU₁).2.1
      exact k1.trans (congrArg A₂ k2)
    · intro t ht
      have hmin : min (2 * t) 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
      have hmax : max (2 * t - 1) 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
      exact ((hv₂ _ (hin _ hmin)).2.2 _ hmax).trans ((hv₁ v hvU₁).2.2 _ hmin)

/-- The inverse of an orientation-preserving homeomorphism preserves orientation, if it sends
interior points to interior points: the deformation is run backwards and read through the
inverse. -/
theorem HomeomorphPreserves.symm_of_isInteriorPoint [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h)
    (hint : ∀ y, I'.IsInteriorPoint y → I.IsInteriorPoint (h.symm y)) :
    o'.HomeomorphPreserves o h.symm := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := h.surjective y
  -- the statement for a point `x'` equal to `x`, so that no type depends on `h.symm (h x)`
  have key : ∀ x' : M, x' = x →
      ∃ (A' : TangentSpace I' (h x) ≃ₗ[ℝ] TangentSpace I x') (U' : Set E') (G' : E' × ℝ → E),
        _root_.Orientation.reindex ℝ (TangentSpace I x') (finCongr A'.finrank_eq)
            (_root_.Orientation.map (Fin (finrank ℝ E')) A' (o'.toFun (h x))) = o.toFun x' ∧
          U' ∈ 𝓝 (extChartAt I' (h x) (h x)) ∧ ContinuousOn G' (U' ×ˢ Icc (0 : ℝ) 1) ∧
          ∀ w ∈ U',
            G' (w, 0) = extChartAt I x' (h.symm ((extChartAt I' (h x)).symm w)) ∧
            G' (w, 1) - extChartAt I x' x' = A' (w - extChartAt I' (h x) (h x)) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, G' (w, t) = extChartAt I x' x' ↔
              w = extChartAt I' (h x) (h x) := by
    have hx0 : I.IsInteriorPoint x := h.symm_apply_apply x ▸ hint (h x) hy
    rintro x' rfl
    obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
      homeomorphPreserves_iff_forall_exists_chart.1 hh x' hx0
    let A₀ : E ≃ₗ[ℝ] E' := A
    set p : E := extChartAt I x' x' with hp
    set q : E' := extChartAt I' (h x') (h x') with hq
    -- the inverse homeomorphism read in the charts
    set Fi : E' → E := fun w => extChartAt I x' (h.symm ((extChartAt I' (h x')).symm w)) with hFi
    set V : Set M := (extChartAt I x').source ∩ extChartAt I x' ⁻¹' U with hV
    have hVn : V ∈ 𝓝 x' := Filter.inter_mem (extChartAt_source_mem_nhds x')
      ((continuousAt_extChartAt x').preimage_mem_nhds hU)
    have hVn' : h.symm ⁻¹' V ∈ 𝓝 (h x') := by
      refine h.symm.continuous.continuousAt.preimage_mem_nhds ?_
      rwa [h.symm_apply_apply]
    set U' : Set E' := (extChartAt I' (h x')).target ∩
      (extChartAt I' (h x')).symm ⁻¹' (h.symm ⁻¹' V) with hU'
    have hU'n : U' ∈ 𝓝 q :=
      Filter.inter_mem (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hy))
        (extChartAt_preimage_mem_nhds hVn')
    have hFiU : ∀ w ∈ U', Fi w ∈ U := fun w hw => hw.2.2
    have hFic : ContinuousOn Fi U' := by
      have h1 : ContinuousOn (fun w => h.symm ((extChartAt I' (h x')).symm w)) U' :=
        h.symm.continuous.comp_continuousOn
          ((continuousOn_extChartAt_symm (h x')).mono inter_subset_left)
      exact (continuousOn_extChartAt x').comp h1 (fun w hw => hw.2.1)
    -- the homeomorphism read in the charts undoes `Fi`
    have hFFi : ∀ w ∈ U', G (Fi w, 0) = w := by
      intro w hw
      rw [(hv _ (hFiU w hw)).1, hFi]
      simp only
      rw [(extChartAt I x').left_inv hw.2.1, h.apply_symm_apply,
        (extChartAt I' (h x')).right_inv hw.1]
    have hFiq : Fi q = p := by
      rw [hFi, hq]
      simp only
      rw [(extChartAt I' (h x')).left_inv (mem_extChartAt_source (h x')), h.symm_apply_apply]
    have hqU' : q ∈ U' := mem_of_mem_nhds hU'n
    let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A₀.symm : E' →ₗ[ℝ] E)
    have hBA : ∀ v : E, B (A₀ v) = v := fun v => A₀.symm_apply_apply v
    have hB0 : ∀ w : E', B w = 0 ↔ w = 0 := fun w => A₀.symm.map_eq_zero_iff
    refine ⟨A₀.symm, U', fun z => p + B (G (Fi z.1, 1 - z.2) - q), ?_, hU'n, ?_, ?_⟩
    · let ox : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x'
      have h1 := Orientation.PreservesAt.reindex_map_trans A₀ A₀.symm A₀.finrank_eq
        A₀.symm.finrank_eq (A₀.trans A₀.symm).finrank_eq ox
      have h2 : A₀.trans A₀.symm = LinearEquiv.refl ℝ E := LinearEquiv.self_trans_symm A₀
      have h3 : _root_.Orientation.reindex ℝ E (finCongr (A₀.trans A₀.symm).finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ E)) (A₀.trans A₀.symm) ox) = ox := by
        refine (Orientation.reindex_finCongr_self _ _).trans ?_
        rw [h2]
        exact DFunLike.congr_fun
          (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
      exact ((congrArg (fun t => _root_.Orientation.reindex ℝ E (finCongr A₀.symm.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E')) A₀.symm t)) hA).symm.trans h1.symm).trans h3
    · have h1 : ContinuousOn (fun z : E' × ℝ => (Fi z.1, 1 - z.2)) (U' ×ˢ Icc (0 : ℝ) 1) :=
        (hFic.comp continuousOn_fst (fun z hz => hz.1)).prodMk
          (continuous_const.sub continuous_snd).continuousOn
      have h2 : ContinuousOn (fun z : E' × ℝ => G (Fi z.1, 1 - z.2)) (U' ×ˢ Icc (0 : ℝ) 1) :=
        hG.comp h1 (fun z hz => ⟨hFiU _ hz.1, by
          constructor <;> linarith [hz.2.1, hz.2.2]⟩)
      exact continuousOn_const.add (B.continuous.comp_continuousOn (h2.sub continuousOn_const))
    · intro w hw
      refine ⟨?_, ?_, fun t ht => ?_⟩
      · show p + B (G (Fi w, 1 - 0) - q) = Fi w
        rw [sub_zero, (hv _ (hFiU w hw)).2.1]
        have := hBA (Fi w - p)
        rw [show B (A (Fi w - p)) = Fi w - p from this]
        abel
      · show p + B (G (Fi w, 1 - 1) - q) - p = A₀.symm (w - q)
        rw [sub_self, hFFi w hw, add_sub_cancel_left]
        rfl
      · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith [ht.1, ht.2]
        show p + B (G (Fi w, 1 - t) - q) = p ↔ w = q
        rw [add_eq_left, hB0, sub_eq_zero, (hv _ (hFiU w hw)).2.2 _ ht']
        constructor
        · intro hw'
          rw [← hFFi w hw, hw', ← hFiq, hFFi q hqU']
        · rintro rfl
          exact hFiq
  exact key _ (h.symm_apply_apply x)

/-- An invertible linear map of positive determinant preserves a constant orientation of a
finite-dimensional normed space. -/
theorem homeomorphPreserves_linear (s : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (L : E ≃L[ℝ] E) (hL : 0 < LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E)) :
    (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) L.toHomeomorph := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  refine ⟨L.toLinearEquiv, univ, fun p => L p.1, ?_, Filter.univ_mem,
    (L.continuous.comp continuous_fst).continuousOn, fun v _ => ?_⟩
  · exact (Orientation.reindex_finCongr_self _ _).trans
      ((_root_.Orientation.map_eq_iff_det_pos s L.toLinearEquiv (Fintype.card_fin _)).2 hL)
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, PartialEquiv.refl_symm]
    exact ⟨rfl, (map_sub L v x).symm, fun t _ => L.injective.eq_iff⟩

/-- On a finite-dimensional normed space with a constant orientation, a homeomorphism that
preserves orientation has local degree one at every point. -/
theorem HomeomorphPreserves.isOrientationPreservingAt
    {s : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {h : E ≃ₜ E}
    (hh : (ofModel 𝓘(ℝ, E) s).HomeomorphPreserves (ofModel 𝓘(ℝ, E) s) h) (x : E) :
    IsOrientationPreservingAt h x := by
  obtain ⟨A, U, G, hAo, hU, hG, hv⟩ :=
    homeomorphPreserves_iff_forall_exists_chart.1 hh x BoundarylessManifold.isInteriorPoint
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_symm] at hU hv
  let A' : E ≃ₗ[ℝ] E := A
  have hdet : 0 < LinearMap.det (A' : E →ₗ[ℝ] E) :=
    (_root_.Orientation.map_eq_iff_det_pos s A' (Fintype.card_fin _)).1
      ((Orientation.reindex_finCongr_self _ _).symm.trans hAo)
  let Ac : E →L[ℝ] E := LinearMap.toContinuousLinearMap (A' : E →ₗ[ℝ] E)
  let B : E →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E →ₗ[ℝ] E)
  have hBA : ∀ w : E, B (A' w) = w := fun w => A'.symm_apply_apply w
  have hAB : ∀ w : E, A' (B w) = w := fun w => A'.apply_symm_apply w
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hop : IsOrientationPreservingAt (B ∘ h) x := by
    refine isOrientationPreservingAt_of_homotopy
      (B.continuous.continuousAt.comp h.continuous.continuousAt) hε
      (fun t y => B (G (y, t) - h x)) ?_ ?_ ?_ ?_
    · have h1 : ContinuousOn (fun z : ℝ × E => G (z.2, z.1))
          (Icc (0 : ℝ) 1 ×ˢ (ball x ε \ {x})) :=
        hG.comp (by fun_prop : Continuous fun z : ℝ × E => (z.2, z.1)).continuousOn
          (fun z hz => ⟨hball hz.2.1, hz.1⟩)
      exact B.continuous.comp_continuousOn (h1.sub continuousOn_const)
    · intro y hy
      show B (G (y, 0) - h x) = B (h y) - B (h x)
      rw [(hv y (hball hy.1)).1, map_sub]
    · intro y hy
      show B (G (y, 1) - h x) = y - x
      rw [(hv y (hball hy.1)).2.1]
      exact hBA _
    · intro t ht y hy h0
      have h1 : G (y, t) - h x = 0 := by
        have h2 := congrArg A' h0
        rwa [hAB, map_zero] at h2
      exact hy.2 (((hv y (hball hy.1)).2.2 t ht).1 (sub_eq_zero.1 h1))
  have hA1 : IsOrientationPreservingAt Ac ((B ∘ h) x) :=
    Ac.isOrientationPreservingAt_of_det_pos hdet _
  have h3 := IsOrientationPreservingAt.comp hA1 hop
  have e : (Ac : E → E) ∘ (B ∘ h) = h := funext fun y => hAB (h y)
  rwa [e] at h3

end Orientation

end Manifold
