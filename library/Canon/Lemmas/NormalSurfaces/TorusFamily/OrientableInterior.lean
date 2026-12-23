/-
An orientation of the interior of a manifold with boundary extends to the boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationAtlas

/-!
# Orientations from the interior

A manifold with boundary or corners is orientable as soon as an open set containing its interior
is.  In the preferred chart at a point the interior points near the point form a convex set, so
the orientation read in the chart is constant there, and this orients the tangent space at the
point.

## Main results

* `NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem`.
-/

open Module Set Topology Filter TopologicalSpace Manifold
open scoped Manifold

namespace NormalSurfaces.TorusFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Near a point the derivatives of one change of coordinates carry orientations alike. -/
theorem eventually_map_tangentCoordChange_eq {x y w : M}
    (hw : w ∈ (extChartAt I x).source ∩ (extChartAt I y).source) :
    ∀ᶠ z in 𝓝 w, z ∈ (extChartAt I x).source ∩ (extChartAt I y).source ∧
      ∀ A B : E ≃ₗ[ℝ] E, (∀ v, A v = tangentCoordChange I x y z v) →
        (∀ v, B v = tangentCoordChange I x y w v) →
        ∀ ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
          _root_.Orientation.map (Fin (finrank ℝ E)) A ω =
            _root_.Orientation.map (Fin (finrank ℝ E)) B ω := by
  have hO : IsOpen ((extChartAt I x).source ∩ (extChartAt I y).source) :=
    (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source y)
  have hne : (tangentCoordChange I x y w).det ≠ 0 := by
    obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hw
    rw [← (ContinuousLinearMap.ext hL : (L : E →L[ℝ] E) = _)]
    exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hc : ContinuousAt (fun z => (tangentCoordChange I x y z).det *
      (tangentCoordChange I x y w).det) w :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange x y).continuousAt (hO.mem_nhds hw))).mul
      continuousAt_const
  filter_upwards [hO.mem_nhds hw, hc.eventually (lt_mem_nhds (mul_self_pos.2 hne))] with z hz hpos
  refine ⟨hz, fun A B hA hB ω => ?_⟩
  refine _root_.Orientation.map_eq_map_of_det_mul_det_pos (by simp) A B ?_ ω
  rwa [show (A : E →ₗ[ℝ] E) = (tangentCoordChange I x y z : E →L[ℝ] E) from LinearMap.ext hA,
    show (B : E →ₗ[ℝ] E) = (tangentCoordChange I x y w : E →L[ℝ] E) from LinearMap.ext hB]

omit [FiniteDimensional ℝ E] in
/-- The derivatives of changes of coordinates compose on orientations. -/
theorem map_map_tangentCoordChange {x y w z : M}
    (hz : z ∈ (extChartAt I x).source ∩ (extChartAt I y).source ∩ (extChartAt I w).source)
    {A B C : E ≃ₗ[ℝ] E} (hA : ∀ v, A v = tangentCoordChange I x y z v)
    (hB : ∀ v, B v = tangentCoordChange I y w z v) (hC : ∀ v, C v = tangentCoordChange I x w z v)
    (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.map (Fin (finrank ℝ E)) B (_root_.Orientation.map (Fin (finrank ℝ E)) A ω) =
      _root_.Orientation.map (Fin (finrank ℝ E)) C ω := by
  have hABC : A.trans B = C := LinearEquiv.ext fun v => by
    rw [LinearEquiv.trans_apply, hB, hA, hC, tangentCoordChange_comp hz]
  rw [← hABC]
  induction ω using Module.Ray.ind with
  | h v hv => rfl

/-- **Orientability from the interior.**  A manifold with boundary or corners is orientable when
an open set containing its interior points is. -/
theorem isOrientableB_of_forall_isInteriorPoint_mem {U : Opens M}
    (hU : ∀ z, I.IsInteriorPoint z → z ∈ U) (h : IsOrientableB I U) : IsOrientableB I M := by
  classical
  obtain ⟨o⟩ := h
  -- the orientation at a point is the one seen at the interior points near it
  have key : ∀ x : M, ∃ ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      ∀ᶠ q in 𝓝[interior (Set.range I)] (extChartAt I x x), q ∈ interior (extChartAt I x).target ∧
        ∀ hq : (extChartAt I x).symm q ∈ U, ∀ A : E ≃ₗ[ℝ] E,
          (∀ v, A v = tangentCoordChange I ((extChartAt I x).symm q) x
            ((extChartAt I x).symm q) v) →
          _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun ⟨_, hq⟩) = ω := by
    intro x
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    set W : Set E := Metric.ball (extChartAt I x x) r ∩ interior (Set.range I) with hW
    have hWo : IsOpen W := Metric.isOpen_ball.inter isOpen_interior
    have hWt : W ⊆ interior (extChartAt I x).target :=
      interior_maximal (fun q hq => hball ⟨hq.1, interior_subset hq.2⟩) hWo
    have hWc : IsPreconnected W :=
      ((convex_ball _ _).inter I.convex_range.interior).isPreconnected
    have hWn : W ∈ 𝓝[interior (Set.range I)] (extChartAt I x x) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin
    have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hWc
    have hWU : ∀ q : W, (extChartAt I x).symm q ∈ U := fun q =>
      hU _ (isInteriorPoint_extChartAt_symm (hWt q.2))
    have hsrc : ∀ q : W, (extChartAt I x).symm q ∈
        (extChartAt I ((extChartAt I x).symm q)).source ∩ (extChartAt I x).source := fun q =>
      ⟨mem_extChartAt_source _, (extChartAt I x).map_target (interior_subset (hWt q.2))⟩
    choose L hL using fun q : W =>
      exists_continuousLinearEquiv_tangentCoordChange (I := I) (hsrc q)
    let g : W → _root_.Orientation ℝ E (Fin (finrank ℝ E)) := fun q =>
      _root_.Orientation.map (Fin (finrank ℝ E)) (L q).toLinearEquiv (o.toFun ⟨_, hWU q⟩)
    have hg : IsLocallyConstant g := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₁ => ?_
      let p : W → U := fun q => ⟨_, hWU q⟩
      have hp : Continuous p :=
        (((continuousOn_extChartAt_symm_interior (I := I) x).mono hWt).domRestrict).subtype_mk _
      filter_upwards [hp.continuousAt.eventually (o.locally_const (p q₁)),
        (continuous_subtype_val.comp hp).continuousAt.eventually
          (eventually_map_tangentCoordChange_eq (I := I) (hsrc q₁))] with q ho hq
      obtain ⟨A, hA, hAo⟩ := ho
      obtain ⟨hq₂, hcc⟩ := hq
      obtain ⟨B, hB⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hq₂
      have hA' : ∀ v, A v = tangentCoordChange I (p q).1 (p q₁).1 (p q).1 v := fun v => by
        rw [hA v, tangentCoordChange_opens]
      show _root_.Orientation.map _ (L q).toLinearEquiv (o.toFun (p q)) =
        _root_.Orientation.map _ (L q₁).toLinearEquiv (o.toFun (p q₁))
      rw [← map_map_tangentCoordChange (A := A) (B := B.toLinearEquiv)
        ⟨⟨(hsrc q).1, hq₂.1⟩, hq₂.2⟩ hA' hB (hL q) (o.toFun (p q))]
      exact (congrArg _ hAo).trans (hcc _ _ hB (hL q₁) _)
    obtain ⟨q₀⟩ : Nonempty W :=
      ((neBot_nhdsWithin_interior_range (I := I) x).nonempty_of_mem hWn).to_subtype
    refine ⟨g q₀, Filter.mem_of_superset hWn fun q hq => ⟨hWt hq, fun hqU A hA => ?_⟩⟩
    rw [← hg.apply_eq_of_preconnectedSpace ⟨q, hq⟩ q₀]
    show _ = _root_.Orientation.map _ (L ⟨q, hq⟩).toLinearEquiv _
    rw [show A = (L ⟨q, hq⟩).toLinearEquiv from
      LinearEquiv.ext fun v => (hA v).trans (hL ⟨q, hq⟩ v).symm]
  choose f hf using key
  refine ⟨⟨f, fun x₀ => ?_⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hf x₀)
  have h1 : ∀ᶠ x in 𝓝 x₀, extChartAt I x₀ x ∈ Metric.ball (extChartAt I x₀ x₀) r :=
    (continuousAt_extChartAt (I := I) x₀).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [h1, extChartAt_source_mem_nhds (I := I) x₀] with x hxb hxs
  have hov : x ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source :=
    ⟨mem_extChartAt_source x, hxs⟩
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hov
  refine ⟨L.toLinearEquiv, hL, ?_⟩
  -- an interior point near `x` seen in both charts
  have hT : Tendsto (extChartAt I x).symm (𝓝[interior (Set.range I)] (extChartAt I x x)) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := I) x
    rw [ContinuousAt, extChartAt_to_inv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hne := neBot_nhdsWithin_interior_range (I := I) x
  obtain ⟨q, ⟨hqt, hqx⟩, ⟨hq1, hqcc⟩, hqb⟩ :=
    ((hf x).and ((hT.eventually (eventually_map_tangentCoordChange_eq (I := I) hov)).and
      (hT.eventually ((continuousAt_extChartAt' hxs).eventually
        (Metric.isOpen_ball.mem_nhds hxb))))).exists
  set z := (extChartAt I x).symm q
  have hzi : I.IsInteriorPoint z := isInteriorPoint_extChartAt_symm hqt
  have hq₀ : extChartAt I x₀ z ∈ interior (extChartAt I x₀).target :=
    extChartAt_mem_interior_target hq1.2 hzi
  have hx₀ := (hball ⟨hqb, interior_mono (extChartAt_target_subset_range x₀) hq₀⟩).2
  rw [(extChartAt I x₀).left_inv hq1.2] at hx₀
  obtain ⟨B, hB⟩ := exists_continuousLinearEquiv_tangentCoordChange (I := I) hq1
  obtain ⟨A, hA⟩ :=
    exists_continuousLinearEquiv_tangentCoordChange (I := I) (x := z) (y := x) (z := z)
      ⟨mem_extChartAt_source z, hq1.1⟩
  obtain ⟨C, hC⟩ :=
    exists_continuousLinearEquiv_tangentCoordChange (I := I) (x := z) (y := x₀) (z := z)
      ⟨mem_extChartAt_source z, hq1.2⟩
  rw [← hx₀ (hU z hzi) C.toLinearEquiv hC, ← hqx (hU z hzi) A.toLinearEquiv hA]
  exact (hqcc _ _ hB hL _).symm.trans
    (map_map_tangentCoordChange ⟨⟨mem_extChartAt_source z, hq1.1⟩, hq1.2⟩ hA hB hC _)

end NormalSurfaces.TorusFamily
