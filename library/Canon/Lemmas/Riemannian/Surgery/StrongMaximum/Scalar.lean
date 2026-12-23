/-
The strong minimum principle for supersolutions of the heat equation of a Ricci flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Barrier

/-!
# The strong minimum principle: scalar version

A non-negative supersolution of the heat equation of a smooth family of metrics, possibly with a
continuous drift and potential, which is positive somewhere is positive everywhere at every later
time.  Nothing is asked of the space beyond
connectedness: neither compactness nor completeness nor bounded curvature.  For a Ricci flow with
`R ≥ 0` it gives `R > 0` from the first positive value on.

## Main results

* `Riemannian.Coord.pos_of_supersolution`: the principle on a convex open set of `ℝⁿ`.
* `Riemannian.forall_of_local_propagation`: spreading over a connected space.
* `Riemannian.IsRicciFlowOn.scal_pos_of_scal_pos`: the scalar curvature of a flow.
* `Riemannian.IsRicciFlowOn.scal_eq_zero_of_scal_eq_zero`: a zero forces zero at earlier times.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
  {U : Set (Space n)}

/-- A smooth family of metrics restricts to a smaller open set. -/
theorem IsMetricFamilyOn.restrict_space (hG : IsMetricFamilyOn G I U) {V : Set (Space n)}
    (hV : IsOpen V) (hVU : V ⊆ U) : IsMetricFamilyOn G I V where
  ordConnected := hG.ordConnected
  nontrivial := hG.nontrivial
  isMetricOn t ht := ⟨hV, (hG.isMetricOn t ht).contDiffOn.mono hVU, (hG.isMetricOn t ht).symm,
    fun z hz => (hG.isMetricOn t ht).pos z (hVU hz)⟩
  contDiffOn := hG.contDiffOn.mono (prod_mono subset_rfl hVU)

/-- **The strong minimum principle in coordinates.** -/
theorem pos_of_supersolution (hG : IsMetricFamilyOn G I U) (hUo : IsOpen U) (hUc : Convex ℝ U)
    {u u' : ℝ → Space n → ℝ} (hu : ContinuousOn (uncurry u) (I ×ˢ U))
    (hus : ∀ t ∈ I, ContDiffOn ℝ ∞ (u t) U)
    (hu' : ∀ t ∈ I, ∀ y ∈ U, HasDerivWithinAt (fun s => u s y) (u' t y) I t)
    {d : ℝ → Space n → Fin n → ℝ} {c : ℝ → Space n → ℝ}
    (hd : ∀ i, ContinuousOn (fun z : ℝ × Space n => d z.1 z.2 i) (I ×ˢ U))
    (hc : ContinuousOn (fun z : ℝ × Space n => c z.1 z.2) (I ×ˢ U))
    (hsup : ∀ t ∈ I, ∀ y ∈ U,
      lap (G t) (u t) y + ∑ i, d t y i * pd i (u t) y + c t y * u t y ≤ u' t y)
    (h0 : ∀ t ∈ I, ∀ y ∈ U, 0 ≤ u t y) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    {p q : Space n} (hp : p ∈ U) (hq : q ∈ U) (hpos : 0 < u a p) : 0 < u b q := by
  have hI : Icc a b ⊆ I := hG.ordConnected.out ha hb
  set w := (b - a)⁻¹ • (q - p) with hw
  obtain ⟨δ, hδ, htube⟩ := exists_tube_subset hUo hUc hp hq hab
  -- positivity on a small closed ball at the initial time
  have hnear : ∀ᶠ z in 𝓝 p, u a p / 2 < u a z :=
    (((hus a ha).continuousOn.continuousAt (hUo.mem_nhds hp))).eventually_const_lt (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ := min δ (r / 2)
  have hρ : 0 < ρ := lt_min hδ (by linarith)
  obtain ⟨hend, hU⟩ := htube ρ (min_le_left _ _)
  rw [← hw] at hend hU
  obtain ⟨K, hK⟩ := exists_barrier_isSubsolution hG hI hρ hU hd hc
  set ε := u a p / (2 * ρ ^ 4)
  have hε : 0 < ε := by positivity
  set v := barrier ε K ρ a p w
  -- the damped difference has no negative minimum
  set Q := tube ρ a b p w with hQ
  have hQsub : Q ⊆ I ×ˢ U := fun z hz => ⟨hI hz.1, hU z hz⟩
  obtain ⟨C, hC⟩ := isCompact_tube.exists_bound_of_continuousOn (hc.mono hQsub)
  let W : ℝ × Space n → ℝ := fun z => Real.exp (-(C + 1) * z.1) * (u z.1 z.2 - v z.1 z.2)
  have hWc : ContinuousOn W Q :=
    (Continuous.continuousOn (by fun_prop)).mul ((hu.mono hQsub).sub
      continuous_barrier.continuousOn)
  have hne : (b, q) ∈ Q := ⟨right_mem_Icc.2 hab.le, by rw [hend]; simpa using hρ.le⟩
  obtain ⟨⟨t, y⟩, hty, hmin⟩ := isCompact_tube.exists_isMinOn ⟨_, hne⟩ hWc
  suffices hW : 0 ≤ W (t, y) by
    have h1 : 0 ≤ W (b, q) := hW.trans (hmin hne)
    have h2 : 0 < v b q := hend ▸ barrier_centre_pos hε hρ.ne'
    have h3 := nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
    simp only at h3
    linarith
  by_contra hneg
  rw [not_le] at hneg
  have hd' : u t y - v t y < 0 := by
    by_contra h
    exact hneg.not_ge (mul_nonneg (Real.exp_pos _).le (not_lt.1 h))
  have hU' : y ∈ U := hU _ hty
  have hta : a < t := lt_of_le_of_ne hty.1.1 fun h => by
    subst h
    have hy : ‖y - p‖ ≤ ρ := by simpa using hty.2
    have h1 : v a y ≤ ε * ρ ^ 4 := barrier_initial_le hε.le hy
    have h2 : ε * ρ ^ 4 = u a p / 2 := by
      simp only [ε]
      field_simp
    have h3 : u a p / 2 < u a y := hball (by
      rw [dist_eq_norm]
      linarith [min_le_right δ (r / 2)])
    linarith
  have hint : ‖y - movingCentre a p w t‖ < ρ := lt_of_le_of_ne hty.2 fun h => by
    linarith [h0 t (hI hty.1) y hU', (barrier_eq_zero h : v t y = 0)]
  -- second derivative test in space
  have hnb : ∀ᶠ z in 𝓝 y, (t, z) ∈ Q := by
    filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt
      (x := y)).eventually_lt_const hint] with z hz
    exact ⟨hty.1, hz.le⟩
  have hsmin : IsLocalMin (u t - v t) y := by
    filter_upwards [hnb] with z hz
    exact le_of_mul_le_mul_left (hmin hz) (Real.exp_pos _)
  have hvs : ContDiffOn ℝ ∞ (v t) U := contDiff_barrier.contDiffOn
  have hgrad : ∀ i, pd i (u t) y = pd i (v t) y := fun i => by
    have h := hsmin.fderiv_eq_zero
    rw [fderiv_sub (differentiableAt_of_contDiffOn hUo (hus t (hI hty.1)) hU')
      (differentiableAt_of_contDiffOn hUo hvs hU'), sub_eq_zero] at h
    rw [pd, pd, h]
  have hlap : lap (G t) (v t) y ≤ lap (G t) (u t) y := by
    have := lap_nonneg_of_isLocalMin (hG.isMetricOn t (hI hty.1)) hU'
      ((((hus t (hI hty.1)).sub hvs).contDiffAt (hUo.mem_nhds hU')).of_le
        (WithTop.coe_le_coe.2 le_top)) hsmin
    change 0 ≤ lap (G t) (u t - v t) y at this
    rw [lap_sub hUo (hus t (hI hty.1)) hvs hU'] at this
    linarith
  obtain ⟨v', hv', hv'le⟩ := hK ε hε.le t y hty
  -- first derivative test in time
  have hder : HasDerivWithinAt (fun s => W (s, y))
      (Real.exp (-(C + 1) * t) * (-(C + 1) * 1) * (u t y - v t y) +
        Real.exp (-(C + 1) * t) * (u' t y - v')) I t :=
    ((((hasDerivAt_id' t).const_mul (-(C + 1))).exp).hasDerivWithinAt).mul
      ((hu' t (hI hty.1) y hU').sub hv'.hasDerivWithinAt)
  have hpast : ∀ᶠ s in 𝓝[<] t, (s, y) ∈ Q := by
    filter_upwards [Ioo_mem_nhdsLT hta, ((((continuous_const.sub
      continuous_movingCentre).norm).continuousAt (x := t)).eventually_lt_const
      hint).filter_mono nhdsWithin_le_nhds] with s hs hs'
    exact ⟨⟨hs.1.le, hs.2.le.trans hty.1.2⟩, hs'.le⟩
  have hle := le_zero_of_hasDerivWithinAt_of_eventually_le (hder.mono (s := Icc a t)
    fun s hs => hI ⟨hs.1, hs.2.trans hty.1.2⟩) hta (hpast.mono fun s hs => hmin hs)
  rw [mul_one, mul_assoc, ← mul_add] at hle
  have h1 : -(C + 1) * (u t y - v t y) + (u' t y - v') ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  have h2 := hsup t (hI hty.1) y hU'
  simp only [hgrad] at h2
  have h3 : c t y ≤ C := (abs_le.1 (Real.norm_eq_abs _ ▸ hC (t, y) hty)).2
  nlinarith [mul_le_mul_of_nonpos_right h3 hd'.le]
where
  le_zero_of_hasDerivWithinAt_of_eventually_le {f : ℝ → ℝ} {a t d : ℝ}
      (hf : HasDerivWithinAt f d (Icc a t) t) (hat : a < t)
      (h : ∀ᶠ s in 𝓝[<] t, f t ≤ f s) : d ≤ 0 := by
    have hf' : HasDerivWithinAt f d (Ico a t) t := hf.mono Ico_subset_Icc_self
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ico_eq_nhdsLT hat] at hf'
    refine le_of_tendsto hf' ?_
    filter_upwards [h, self_mem_nhdsWithin] with s hs hst
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs) (sub_nonpos.2 (le_of_lt hst))

end Coord

/-- A property of time and place that spreads forward in time inside small open sets spreads
forward in time over a connected space. -/
theorem forall_of_local_propagation {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {I : Set ℝ} (hI : I.OrdConnected) {P : ℝ → X → Prop}
    (hloc : ∀ x, ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, ∀ s ∈ I, ∀ t ∈ I, s < t → P s y → P t z)
    {s : ℝ} {x : X} (hs : s ∈ I) (hx : P s x) {t : ℝ} (ht : t ∈ I) (hst : s < t) (z : X) :
    P t z := by
  let S : Set X := {z | ∀ t ∈ I, s < t → P t z}
  have hstep : ∀ y, ∃ W ∈ 𝓝 y, ∀ y' ∈ W, ∀ z' ∈ W, y' ∈ S → z' ∈ S := fun y => by
    obtain ⟨W, hW, h⟩ := hloc y
    refine ⟨W, hW, fun y' hy' z' hz' hS t ht hst => ?_⟩
    obtain ⟨m, hm, hmt⟩ := exists_between hst
    have hmI : m ∈ I := hI.out hs ht ⟨hm.le, hmt.le⟩
    exact h y' hy' z' hz' m hmI t ht hmt (hS m hmI hm)
  have hclopen : IsClopen S := by
    refine ⟨isClosed_iff_frequently.2 fun y hy => ?_, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · obtain ⟨W, hW, h⟩ := hstep y
      obtain ⟨y', hy'S, hy'W⟩ := (hy.and_eventually hW).exists
      exact h y' hy'W y (mem_of_mem_nhds hW) hy'S
    · obtain ⟨W, hW, h⟩ := hstep y
      exact mem_of_superset hW fun z hz => h y (mem_of_mem_nhds hW) z hz hy
  obtain ⟨W, hW, h⟩ := hloc x
  have hne : S.Nonempty :=
    ⟨x, fun t ht hst => h x (mem_of_mem_nhds hW) x (mem_of_mem_nhds hW) s hs t ht hst hx⟩
  exact (hclopen.eq_univ hne ▸ mem_univ z : z ∈ S) t ht hst

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {I : Set ℝ}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Every point has a neighbourhood inside the source of its chart whose image is a ball. -/
theorem exists_convex_chart_nhds (x : M) :
    ∃ W ∈ 𝓝 x, ∃ V : Set (Coord.Space n), IsOpen V ∧ Convex ℝ V ∧
      V ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      W ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∧
      MapsTo (chartAt (EuclideanSpace ℝ (Fin n)) x) W V := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x)
    (e.map_source (mem_chart_source _ x))
  exact ⟨e.source ∩ e ⁻¹' ball (e x) r, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨mem_chart_source _ x, mem_ball_self hr⟩, ball (e x) r, isOpen_ball, convex_ball _ _, hball,
    inter_subset_left, fun z hz => hz.2⟩

/-- **The strong minimum principle for the scalar curvature.**  On a connected manifold a Ricci
flow of non-negative scalar curvature has positive scalar curvature everywhere after any time at
which it is positive somewhere. -/
theorem IsRicciFlowOn.scal_pos_of_scal_pos [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ x, 0 ≤ Global.scal (g t) x) {s : ℝ} {x : M} (hs : s ∈ I)
    (hx : 0 < Global.scal (g s) x) {t : ℝ} (ht : t ∈ I) (hst : s < t) (z : M) :
    0 < Global.scal (g t) z := by
  refine forall_of_local_propagation h.ordConnected (P := fun t x => 0 < Global.scal (g t) x)
    (fun x₀ => ?_) hs hx ht hst z
  obtain ⟨W, hW, V, hVo, hVc, hVsub, hWsub, hmaps⟩ := exists_convex_chart_nhds (n := n) x₀
  refine ⟨W, hW, fun y hy z hz a ha b hb hab hpos => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  have hflow := h.isFlowOn_chart he
  have hfam := h.isMetricFamilyOn_chart he
  simp only [Global.scal_eq _ he (hWsub hy)] at hpos
  simp only [Global.scal_eq _ he (hWsub hz)]
  refine Coord.pos_of_supersolution (u := fun t => Coord.scal (chartMetric (g t).inner e))
    (G := fun t => chartMetric (g t).inner e)
    (hfam.restrict_space hVo hVsub) hVo hVc
    (hfam.contDiffOn_scal.continuousOn.mono (prod_mono subset_rfl hVsub))
    (fun t ht => (Coord.contDiffOn_scal (hfam.isMetricOn t ht)).mono hVsub)
    (fun t ht y hy => hflow.hasDerivWithinAt_scal h.ordConnected h.nontrivial ht (hVsub hy))
    (d := fun _ _ _ => 0) (c := fun _ _ => 0) (fun _ => continuousOn_const) continuousOn_const
    (fun t ht y hy => by
      simpa using mul_nonneg zero_le_two
        (Coord.tensorInner_self_nonneg (hfam.isMetricOn t ht) (hVsub hy) _))
    (fun t ht y hy => ?_) ha hb hab (hmaps hy) (hmaps hz) hpos
  have := h0 t ht (e.symm y)
  rwa [Global.scal_eq _ he (e.map_target (hVsub hy)), e.right_inv (hVsub hy)] at this

/-- If the scalar curvature of a flow with `R ≥ 0` on a connected manifold vanishes somewhere, it
vanishes everywhere at all earlier times. -/
theorem IsRicciFlowOn.scal_eq_zero_of_scal_eq_zero [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ x, 0 ≤ Global.scal (g t) x) {t : ℝ} {z : M} (ht : t ∈ I)
    (hz : Global.scal (g t) z = 0) {s : ℝ} (hs : s ∈ I) (hst : s < t) (x : M) :
    Global.scal (g s) x = 0 :=
  ((h0 s hs x).eq_or_lt.resolve_right fun hx =>
    (h.scal_pos_of_scal_pos h0 hs hx ht hst z).ne' hz).symm

end Riemannian
