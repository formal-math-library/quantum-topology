/-
The standard bifold at a tetrahedral point.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.Tetrahedron
import Canon.Lemmas.FurtherProofs.ConicalBifolds.AxesNumber

/-!
# The standard bifold at a tetrahedral point

The cone on the edges of a regular tetrahedron is a local model of foams.  All four axes of a bifold
vanish at its apex, so a bifold over space-time that is singular along the cone and flat near the
apex is isometric to the standard one there.

## Main results

* `StatementNotions.ConicalBifold.tetrahedralModel_corner`: the cone is the model of a tetrahedral
  point.
* `StatementNotions.ConicalBifold.exists_isIsometryAt_metric`: flat bifolds at a tetrahedral point.
* `StatementNotions.ConicalBifold.exists_flat`: coordinates in which the metric is flat.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.Tetrahedron FoamBifolds GaugeAnalysis

noncomputable section

namespace StatementNotions.ConicalBifold

/-- The cone on the edges of a regular tetrahedron is the model of a tetrahedral point. -/
theorem tetrahedralModel_corner : tetrahedralModel corner middleArc = tetrahedralCone := by
  have h3 : √3 * (√3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hc (j) : corner j = (√3)⁻¹ • tetrahedronVertex j := rfl
  have hv (j) : tetrahedronVertex j = √3 • corner j := by rw [hc, smul_smul, h3, one_smul]
  ext q
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, k, hjk, s, t, u, hs, ht, hu, hq⟩
    refine ⟨j, k, s * (√3)⁻¹ + u / 2, t * (√3)⁻¹ + u / 2, by positivity, by positivity, ?_⟩
    have h4 : √3 / 2 * (√3)⁻¹ = 1 / 2 := by linear_combination h3 / 2
    rw [hq, middleArc, if_pos hjk, hc, hc, ← smul_add (√3)⁻¹, smul_smul (√3 / 2), h4]
    module
  · rintro ⟨j, k, s, t, hs, ht, hq⟩
    have key {j k : Fin 4} (hjk : j < k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
        (h : q.2 = s • tetrahedronVertex j + t • tetrahedronVertex k) :
        ∃ j k, j < k ∧ q.2 ∈ arcSector (corner j) (corner k) (middleArc j k) :=
      ⟨j, k, hjk, s * √3, t * √3, 0, by positivity, by positivity, le_rfl, by
        rw [h, hv, hv, smul_smul, smul_smul, zero_smul, add_zero]⟩
    rcases lt_trichotomy j k with h | rfl | h
    · exact key h hs ht hq
    · obtain ⟨l, h⟩ := exists_ne j
      obtain h | h := h.symm.lt_or_gt
      · exact key h (add_nonneg hs ht) le_rfl (by rw [hq, zero_smul, add_zero, add_smul])
      · exact key h le_rfl (add_nonneg hs ht) (by rw [hq, zero_smul, zero_add, add_smul])
    · exact key h ht hs (hq.trans (add_comm _ _))

/-- **Flat bifolds at a tetrahedral point** are isometric: every one is the standard one, up to a
map which keeps the cone. -/
theorem exists_isIsometryAt_metric {B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime tetrahedralCone}
    {g : BifoldMetric B} {i : B.Index} {x : Coord 4} (hx : x ∈ B.domain i) (h0 : B.chart i x = 0)
    (hg : ∀ᶠ y in 𝓝 x, g.gram i y = 1) : ∃ h : SpaceTime → SpaceTime, h 0 = 0 ∧
      (∀ᶠ q in 𝓝 0, h q ∈ tetrahedralCone ↔ q ∈ tetrahedralCone) ∧
        TetrahedralCone.metric.IsIsometryAt g h 0 := by
  let A := TetrahedralCone.atlas
  have hS : (0 : SpaceTime) ∈ tetrahedralCone := ⟨rfl, 0, 0, 0, 0, le_rfl, le_rfl, by simp⟩
  have ha0 : A.chart () 0 = 0 :=
    timeEquiv.symm_apply_eq.2 (TetrahedralCone.fold_zero.trans (map_zero _).symm)
  -- all axes vanish at the apex
  have h1 := card_eq_card (A := A) (A' := B) (e := .refl SpaceTime) (fun _ _ => .rfl)
    (i := ()) (x := 0) (mem_univ _) (mem_univ _) (ha0 ▸ hS) hx (h0.trans ha0.symm)
  have h2 : {k ∈ B.axes i | x k = 0} = Finset.univ :=
    Finset.eq_univ_of_card _ (h1.symm.trans (by simp [A, TetrahedralCone.atlas]))
  have h3 (k) : k ∈ B.axes i ∧ x k = 0 := Finset.mem_filter.1 (h2 ▸ Finset.mem_univ k)
  obtain rfl : x = 0 := coord_ext fun k => (h3 k).2
  have hax : B.axes i = Finset.univ := Finset.eq_univ_of_forall fun k => (h3 k).1
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 (B.isOpen_domain i) _ hx
  -- so the two orbit spaces agree
  choose _ σ hσ hσ' using A.exists_chart
  have h4 {y : Coord 4} (hy : y ∈ Metric.ball 0 r) :
      B.chart i (σ (A.chart () y)) = B.chart i y := by
    obtain ⟨s, hs, e⟩ := (A.chart_eq_iff () y (mem_univ _) _ (mem_univ _)).1 (hσ' _).symm
    have hy' : σ (A.chart () y) ∈ Metric.ball 0 r := by
      have h5 : ‖signAct s y‖ = ‖y‖ := (TetrahedralCone.move s (.refl _)).norm_map y
      rwa [e, mem_ball_zero_iff, h5, ← mem_ball_zero_iff]
    exact ((B.chart_eq_iff i y (hrB hy) _ (hrB hy')).2 ⟨s, hax ▸ hs, e⟩).symm
  refine ⟨fun q => B.chart i (σ q), ?_, ?_, (), i, id, 0, mem_univ _, ha0, hx, ?_, ?_⟩
  · have h5 := h4 (Metric.mem_ball_self hr)
    rwa [ha0, h0] at h5
  · have h5 := A.isOpen_image () _ Metric.isOpen_ball (subset_univ (Metric.ball 0 r))
    filter_upwards [h5.mem_nhds ⟨0, Metric.mem_ball_self hr, ha0⟩] with q ⟨y, hy, hq⟩
    rw [← hq, h4 hy, B.chart_mem_iff i y (hrB hy), A.chart_mem_iff () y (mem_univ _), hax]
    rfl
  · exact (Diffeomorph.refl 𝓘(ℝ, Coord 4) (Coord 4) ∞).isLocalDiffeomorph 0
  · filter_upwards [hg, Metric.ball_mem_nhds 0 hr] with y h5 h6
    refine ⟨(h4 h6).symm, ?_⟩
    rw [id, h5, GaugeAnalysis.jacobian_id, Matrix.transpose_one, one_mul, mul_one]
    rfl

/-- Where a Riemannian bifold is standard it is flat, in some coordinates of a chart. -/
theorem exists_flat {S : Set CylinderSpace}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S} {g : BifoldMetric A} {K₀ K₁ : Web}
    {F : Foam K₀ K₁} {q : SpaceTime} (h : g.IsTetrahedralAt F q) :
    ∃ i, ∃ φ : Coord 4 → Coord 4, φ 0 ∈ A.domain i ∧ A.chart i (φ 0) = (q.1, toSphere q.2) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧
        ∀ᶠ y in 𝓝 0, (jacobian φ y)ᵀ * g.gram i (φ y) * jacobian φ y = 1 := by
  obtain ⟨ψ, hψ, h, -⟩ := h
  rw [← hψ]
  obtain ⟨i, y, hy, hyp⟩ := A.exists_chart (ψ 0)
  have ha0 : TetrahedralCone.atlas.chart () 0 = 0 :=
    timeEquiv.symm_apply_eq.2 (TetrahedralCone.fold_zero.trans (map_zero _).symm)
  obtain ⟨φ, rfl, h1, h2⟩ := h.exists_lift (mem_univ _) ha0 hy hyp
  exact ⟨i, φ, hy, hyp, h1, h2.mono fun _ h => h.2⟩

end StatementNotions.ConicalBifold
