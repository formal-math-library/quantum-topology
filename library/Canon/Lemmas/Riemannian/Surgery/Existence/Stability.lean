/-
Canonical neighbourhoods are stable along a flow.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood

/-!
# Canonical neighbourhoods are stable along a flow

On a closed three-manifold canonical neighbourhoods with strictly better parameters at one time
of a Ricci flow give canonical neighbourhoods at all nearby times. The neck through a point near
the middle sphere of a given one is the given neck after a dilation of the shell.

* `Riemannian.Surgery.continuousOn_norm_iteratedFDeriv_slice`: the derivatives in space of a
  smooth function of a parameter and a point are continuous in both.
* `Riemannian.IsRicciFlowOn.eventually_inner_le`, `eventually_ball_subset_ball`: nearby times
  have nearly the same metric and balls.
* `Riemannian.IsRicciFlowOn.eventually_isNeck_dilate`: necks persist with worse quality.
* `Riemannian.IsRicciFlowOn.eventually_hasCanonicalNeighbourhoods`: openness.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space vec)

namespace Surgery

variable {n : ℕ}

/-- The derivatives in space of a function smooth in a parameter and a point are continuous in
both. -/
theorem continuousOn_norm_iteratedFDeriv_slice {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set P} {U : Set (Space n)}
    (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (j : ℕ) :
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : P → Space n → V},
      ContDiffOn ℝ ∞ (fun q : P × Space n => F q.1 q.2) (S ×ˢ U) →
      ContinuousOn (fun q : P × Space n => ‖iteratedFDeriv ℝ j (F q.1) q.2‖) (S ×ˢ U) := by
  induction j with
  | zero =>
    intro V _ _ F hF
    simpa only [norm_iteratedFDeriv_zero] using hF.continuousOn.norm
  | succ j ih =>
    intro V _ _ F hF
    have hd : ∀ q ∈ S ×ˢ U, fderiv ℝ (F q.1) q.2 =
        (fderivWithin ℝ (fun q : P × Space n => F q.1 q.2) (S ×ˢ U) q).comp
          (ContinuousLinearMap.inr ℝ P (Space n)) := fun q hq => by
      have hc : HasFDerivWithinAt (fun z : Space n => (q.1, z)) (ContinuousLinearMap.inr ℝ P (Space n)) U q.2 :=
        (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
      have hm : MapsTo (fun z : Space n => (q.1, z)) U (S ×ˢ U) := fun z hz => ⟨hq.1, hz⟩
      exact (((hF q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
        (g := fun q : P × Space n => F q.1 q.2) q.2 hc hm
        |>.hasFDerivAt (hU.mem_nhds hq.2)).fderiv
    have h1 : ContDiffOn ℝ ∞ (fun q : P × Space n => fderiv ℝ (F q.1) q.2) (S ×ˢ U) :=
      (((hF.fderivWithin (hS.prod hU.uniqueDiffOn) (m := ∞) (by simp)).clm_comp
        contDiffOn_const).congr hd)
    simpa only [norm_iteratedFDeriv_fderiv] using ih (F := fun p z => fderiv ℝ (F p) z) h1

/-- Forms near a positive definite one are positive definite. -/
theorem eventually_forall_pos {α : Type*} {l : Filter α}
    {B : α → Space n →L[ℝ] Space n →L[ℝ] ℝ} {B₀ : Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hB : Tendsto B l (𝓝 B₀)) (h0 : ∀ u, u ≠ 0 → 0 < B₀ u u) :
    ∀ᶠ a in l, ∀ u, u ≠ 0 → 0 < B a u u := by
  obtain ⟨c, hc, hle⟩ := LocalModels.exists_pos_mul_sq_le B₀ h0
  filter_upwards [Metric.tendsto_nhds.1 hB c hc] with a ha u hu
  rw [dist_eq_norm] at ha
  have h1 := (B a - B₀).le_opNorm₂ u u
  simp only [sub_apply, Real.norm_eq_abs] at h1
  have hu2 : 0 < ‖u‖ * ‖u‖ := mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hu)
  nlinarith [(abs_le.1 h1).1, hle u, mul_lt_mul_of_pos_right ha hu2]

/-- A property that holds near each point of a compact set holds on the whole set. -/
theorem eventually_forall_mem_of_isCompact {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (hK : IsCompact K) {P : α → β → Prop}
    (h : ∀ z ∈ K, ∀ᶠ p in l ×ˢ 𝓝 z, P p.1 p.2) : ∀ᶠ a in l, ∀ z ∈ K, P a z := by
  have h1 : ∀ᶠ p in l ×ˢ 𝓝ˢ K, P p.1 p.2 := hK.mem_prod_nhdsSet_of_forall h
  exact h1.curry.mono fun _ h2 => h2.self_of_nhdsSet

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]

/-- Pulling back by a dilated parametrisation. -/
theorem pullback_comp_smul (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) {φ : Space n → M} {c : ℝ} {z : Space n}
    (hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ (c • z)) :
    pullback g (fun z => φ (c • z)) z = c ^ 2 • pullback g φ (c • z) := by
  have hs : HasMFDerivAt (𝓡 n) (𝓡 n) (fun z : Space n => c • z) z
      (c • ContinuousLinearMap.id ℝ (Space n)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id z).const_smul c)
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ (c • z)
  let A' : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (fun z => φ (c • z)) z
  let B : Space n →L[ℝ] Space n →L[ℝ] ℝ := g.inner (φ (c • z))
  have hA : A' = A.comp (c • ContinuousLinearMap.id ℝ (Space n)) :=
    (hφ.hasMFDerivAt.comp z hs).mfderiv
  ext u v
  show B (A' u) (A' v) = c ^ 2 * B (A u) (A v)
  simp [hA, pow_two, mul_assoc]

end Surgery

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {I : Set ℝ} {t₀ : ℝ}

open Surgery

omit [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M] in
/-- Times and points near `(t₀, x₀)` are near it in a chart. -/
theorem tendsto_time_chart {e : OpenPartialHomeomorph M (Space n)} {x₀ : M}
    (hx : x₀ ∈ e.source) : Tendsto (fun p : ℝ × M => (p.1, e p.2)) (𝓝[I] t₀ ×ˢ 𝓝 x₀)
      (𝓝[I ×ˢ e.target] (t₀, e x₀)) := by
  rw [nhdsWithin_prod_eq]
  refine Tendsto.prodMap (f := id) tendsto_id (tendsto_nhdsWithin_iff.2 ⟨e.continuousAt hx, ?_⟩)
  filter_upwards [e.open_source.mem_nhds hx] with z hz using e.map_source hz

/-- Joint continuity of a function of time and point, as a limit. -/
theorem tendsto_of_continuousOn_prod {β : Type*} [TopologicalSpace β] {u : ℝ × M → β}
    (hu : ContinuousOn u (I ×ˢ univ)) (ht : t₀ ∈ I) (x₀ : M) :
    Tendsto u (𝓝[I] t₀ ×ˢ 𝓝 x₀) (𝓝 (u (t₀, x₀))) := by
  have h := hu (t₀, x₀) ⟨ht, mem_univ _⟩
  rwa [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at h

/-- The pullbacks of the metrics of a flow are smooth in time and point together. -/
theorem IsRicciFlowOn.contDiffOn_pullback (hg : IsRicciFlowOn g I) {φ : Space n → M}
    {W : Set (Space n)} (hW : IsOpen W) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space n => pullback (g q.1) φ q.2) (I ×ˢ W) := by
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  obtain ⟨e, he, hqs⟩ : ∃ e : OpenPartialHomeomorph M (Space n),
      e ∈ atlas (Space n) M ∧ φ q.2 ∈ e.source :=
    ⟨_, chart_mem_atlas (Space n) _, mem_chart_source (Space n) _⟩
  set N := W ∩ φ ⁻¹' e.source
  have hN : IsOpen N := hφ.continuousOn.isOpen_inter_preimage hW e.open_source
  refine ⟨univ ×ˢ N, isOpen_univ.prod hN, ⟨mem_univ _, hq.2, hqs⟩, ?_⟩
  have hsub : I ×ˢ W ∩ univ ×ˢ N ⊆ I ×ˢ N := fun p hp => ⟨hp.1.1, hp.2.2⟩
  refine ContDiffOn.mono ?_ hsub
  have hτ : ContDiffOn ℝ ∞ (e ∘ φ) N := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
      (hφ.mono inter_subset_left) fun z hz => hz.2)
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => fderiv ℝ (e ∘ φ) p.2) (I ×ˢ N) :=
    (hτ.fderiv_of_isOpen hN (by simp)).comp contDiffOn_snd fun p hp => hp.2
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => chartMetric (g p.1).inner e ((e ∘ φ) p.2))
      (I ×ˢ N) :=
    ContDiffOn.comp (g := fun p : ℝ × Space n => chartMetric (g p.1).inner e p.2)
      (f := fun p : ℝ × Space n => (p.1, (e ∘ φ) p.2)) (hg.contDiffOn_chartMetric e he)
      (contDiffOn_fst.prodMk (hτ.comp contDiffOn_snd fun p hp => hp.2))
      fun p hp => ⟨hp.1, e.map_source hp.2.2⟩
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v =>
    ((hG.clm_apply (hd.clm_apply (contDiffOn_const (c := u)))).clm_apply
      (hd.clm_apply (contDiffOn_const (c := v)))).congr fun p hp => ?_
  obtain ⟨-, hpW, hps⟩ := hp
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ p.2
  let D : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) e (φ p.2)
  have hAD : fderiv ℝ (e ∘ φ) p.2 = D.comp A := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp p.2 ((mdifferentiable_of_mem_atlas (I := 𝓡 n) he).1 _ hps |>.mdifferentiableAt
      (e.open_source.mem_nhds hps))
      ((hφ.contMDiffAt (hW.mem_nhds hpW)).mdifferentiableAt (by simp))
  rw [hAD]
  exact (chartMetric_apply_mfderiv (g p.1) he hps (A u) (A v)).symm

/-- The norm of the differential of the scalar curvature of a flow is continuous in time and
point together. -/
theorem IsRicciFlowOn.continuousOn_gradInner_scal (hg : IsRicciFlowOn g I) :
    ContinuousOn (fun p : ℝ × M =>
      Global.gradInner (g p.1) (Global.scal (g p.1)) (Global.scal (g p.1)) p.2) (I ×ˢ univ) :=
  Global.continuousOn_of_chart
    (u := fun s => Global.gradInner (g s) (Global.scal (g s)) (Global.scal (g s)))
    (F := fun e s => Coord.gradInner (chartMetric (g s).inner e)
      (Coord.scal (chartMetric (g s).inner e)) (Coord.scal (chartMetric (g s).inner e)))
    (fun e he => ((hg.isMetricFamilyOn_chart he).contDiffOn_gradInner
      (F := fun s => Coord.scal (chartMetric (g s).inner e))
      (H := fun s => Coord.scal (chartMetric (g s).inner e))
      (hg.isMetricFamilyOn_chart he).contDiffOn_scal
      (hg.isMetricFamilyOn_chart he).contDiffOn_scal).continuousOn)
    fun e he s _ z hz => by
      have h1 : Global.scal (g s) ∘ e.symm =ᶠ[𝓝 (e z)] Coord.scal (chartMetric (g s).inner e) := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with y hy
        rw [Function.comp_apply, Global.scal_eq _ he (e.map_target hy), e.right_inv hy]
      have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (Global.scal (g s)) z :=
        (Global.contMDiff_scal (g s) z).of_le (WithTop.coe_le_coe.2 le_top)
      simp only [Global.gradInner_eq _ he hz h2 h2, Coord.gradInner, Coord.pd_congr h1]

/-- The time derivative of the scalar curvature of a flow is continuous in time and point
together. -/
theorem IsRicciFlowOn.continuousOn_lap_scal_add (hg : IsRicciFlowOn g I) :
    ContinuousOn (fun p : ℝ × M =>
      Global.lap (g p.1) (Global.scal (g p.1)) p.2 + 2 * Global.ricNormSq (g p.1) p.2)
      (I ×ˢ univ) :=
  Global.continuousOn_of_chart
    (u := fun s x => Global.lap (g s) (Global.scal (g s)) x + 2 * Global.ricNormSq (g s) x)
    (F := fun e s y => Coord.lap (chartMetric (g s).inner e)
        (Coord.scal (chartMetric (g s).inner e)) y +
      2 * Coord.tensorInner (chartMetric (g s).inner e) (Coord.ric (chartMetric (g s).inner e))
        (Coord.ric (chartMetric (g s).inner e)) y)
    (fun e he => by
      have h := hg.isMetricFamilyOn_chart he
      exact ((h.contDiffOn_lap (F := fun s => Coord.scal (chartMetric (g s).inner e))
        h.contDiffOn_scal).add (contDiffOn_const.mul
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
          ContDiffOn.sum fun l _ => ((h.contDiffOn_ginv i k).mul (h.contDiffOn_ginv j l)).mul
            ((h.contDiffOn_ric i j).mul (h.contDiffOn_ric k l))))).continuousOn)
    fun e he s hs z hz => ((hg.isMetricFamilyOn_chart he).uniqueDiffWithinAt hs).eq_deriv _
      (hg.hasDerivWithinAt_scal hs z)
      (((hg.isFlowOn_chart he).hasDerivWithinAt_scal hg.ordConnected hg.nontrivial hs
        (e.map_source hz)).congr (fun r _ => Global.scal_eq _ he hz) (Global.scal_eq _ he hz))

/-- Positive Ricci curvature at a time and point persists nearby. -/
theorem IsRicciFlowOn.eventually_ricciTensor_pos (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I) {z : M}
    (hpos : ∀ v : TangentSpace (𝓡 n) z, v ≠ 0 → 0 < ricciTensor (g t₀) z v v) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 z, ∀ v : TangentSpace (𝓡 n) p.2, v ≠ 0 →
      0 < ricciTensor (g p.1) p.2 v v := by
  obtain ⟨e, he, hz⟩ : ∃ e : OpenPartialHomeomorph M (Space n),
      e ∈ atlas (Space n) M ∧ z ∈ e.source :=
    ⟨_, chart_mem_atlas (Space n) z, mem_chart_source (Space n) z⟩
  have hm := mdifferentiable_of_mem_atlas (I := 𝓡 n) he
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ × Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ,
      ContinuousOn R (I ×ˢ e.target) ∧ ∀ q w, R q w w =
        ∑ i, ∑ j, w i * w j * Coord.ric (chartMetric (g q.1).inner e) i j q.2 := by
    refine ⟨fun q => ∑ i, ∑ j, Coord.ric (chartMetric (g q.1).inner e) i j q.2 •
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj j : Space n →L[ℝ] ℝ),
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hg.isMetricFamilyOn_chart he).contDiffOn_ric i j).continuousOn.smul continuousOn_const,
      fun q w => ?_⟩
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      PiLp.proj_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hval : ∀ (s : ℝ), ∀ y ∈ e.source, ∀ (v : TangentSpace (𝓡 n) y) (w : Space n),
      w = mfderiv (𝓡 n) (𝓡 n) e y v → ricciTensor (g s) y v v = R (s, e y) w w := by
    intro s y hy v w hw
    rw [hR2]
    have h1 := Coord.ricci_eq_sum_ric (isMetricOn_chartMetric (g s) he) (e.map_source hy) w w
    refine (ricciTensor_eq_ricci (g s) he hy v v).trans ?_
    rw [← hw]
    exact h1
  have h0 : ∀ u, u ≠ 0 → 0 < R (t₀, e z) u u := fun u hu => by
    obtain ⟨v, hv⟩ := hm.mfderiv_surjective hz u
    have h := hpos v fun h => hu (by rw [← hv, h]; exact map_zero _)
    rwa [hval t₀ z hz v u hv.symm] at h
  filter_upwards [eventually_forall_pos ((hR _ ⟨ht, e.map_source hz⟩).tendsto.comp
    (tendsto_time_chart hz)) h0, tendsto_snd.eventually (e.open_source.mem_nhds hz)] with p hp hps v hv
  obtain ⟨w, hw⟩ : ∃ w : Space n, w = mfderiv (𝓡 n) (𝓡 n) e p.2 v := ⟨_, rfl⟩
  rw [hval p.1 p.2 hps v w hw]
  exact hp w fun h => hv ((hm.mfderiv_injective hps) ((hw ▸ h).trans (map_zero _).symm))

variable [CompactSpace M]

/-- Nearby times of a flow on a closed manifold have nearly the same metric. -/
theorem IsRicciFlowOn.eventually_inner_le (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I) {c : ℝ}
    (hc : 1 < c) : ∀ᶠ t in 𝓝[I] t₀, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      (g t).inner x v v ≤ c * (g t₀).inner x v v := by
  suffices h : ∀ᶠ t in 𝓝[I] t₀, ∀ x ∈ (univ : Set M), ∀ v : TangentSpace (𝓡 n) x,
      (g t).inner x v v ≤ c * (g t₀).inner x v v from h.mono fun t h x => h x (mem_univ x)
  refine eventually_forall_mem_of_isCompact
    (P := fun t x => ∀ v : TangentSpace (𝓡 n) x, (g t).inner x v v ≤ c * (g t₀).inner x v v)
    isCompact_univ fun z _ => ?_
  obtain ⟨e, he, hz⟩ : ∃ e : OpenPartialHomeomorph M (Space n),
      e ∈ atlas (Space n) M ∧ z ∈ e.source :=
    ⟨_, chart_mem_atlas (Space n) z, mem_chart_source (Space n) z⟩
  have hm := mdifferentiable_of_mem_atlas (I := 𝓡 n) he
  have h1 : ContinuousOn (fun q : ℝ × Space n =>
      c • chartMetric (g t₀).inner e q.2 - chartMetric (g q.1).inner e q.2) (I ×ˢ e.target) :=
    (((Riemannian.contDiffOn_chartMetric (g t₀) he).continuousOn.comp continuousOn_snd fun q hq => hq.2)
      |>.const_smul c).sub (hg.contDiffOn_chartMetric e he).continuousOn
  have h0 : ∀ u, u ≠ 0 →
      0 < (c • chartMetric (g t₀).inner e (e z) - chartMetric (g t₀).inner e (e z)) u u :=
    fun u hu => by
      have := (isMetricOn_chartMetric (g t₀) he).pos _ (e.map_source hz) u hu
      simp only [sub_apply, smul_apply, smul_eq_mul]
      nlinarith
  filter_upwards [eventually_forall_pos ((h1 (t₀, e z) ⟨ht, e.map_source hz⟩).tendsto.comp
    (tendsto_time_chart hz)) h0, tendsto_snd.eventually (e.open_source.mem_nhds hz)] with p hp hps v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  obtain ⟨w, hw⟩ : ∃ w : Space n, w = mfderiv (𝓡 n) (𝓡 n) e p.2 v := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => hv ((hm.mfderiv_injective hps) ((hw ▸ h).trans (map_zero _).symm))
  have h : 0 < (c • chartMetric (g t₀).inner e (e p.2) - chartMetric (g p.1).inner e (e p.2)) w w :=
    hp w hw0
  simp only [sub_apply, smul_apply, smul_eq_mul] at h
  have e₁ : chartMetric (g p.1).inner e (e p.2) w w = (g p.1).inner p.2 v v := by
    rw [hw]; exact chartMetric_apply_mfderiv (g p.1) he hps v v
  have e₂ : chartMetric (g t₀).inner e (e p.2) w w = (g t₀).inner p.2 v v := by
    rw [hw]; exact chartMetric_apply_mfderiv (g t₀) he hps v v
  rw [← e₁, ← e₂]
  exact (sub_pos.1 h).le

/-- A ball of a flow on a closed manifold lies in any larger ball about a nearby point at a
nearby time. -/
theorem IsRicciFlowOn.eventually_ball_subset_ball (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    (x₀ : M) {s₁ s : ℝ} (h₁ : 0 ≤ s₁) (hs : s₁ < s) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, ball (g t₀) x₀ s₁ ⊆ ball (g p.1) p.2 s := by
  obtain ⟨s₂, h12, h2s⟩ := exists_between hs
  have hs₂ : 0 < s₂ := h₁.trans_lt h12
  set c := s / s₂ with hc'
  have hc : 1 < c := (one_lt_div hs₂).2 h2s
  have hx : ball (g t₀) x₀ (s₂ - s₁) ∈ 𝓝 x₀ := by
    refine (isOpen_ball (g t₀) x₀ _).mem_nhds ?_
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(g t₀).toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 n) x₀ x₀ < _
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 h12)
  filter_upwards [(hg.eventually_inner_le ht (one_lt_pow₀ hc two_ne_zero)).prod_inl _,
    tendsto_snd.eventually hx] with p hp hpx z hz
  have hz' : z ∈ ball (g t₀) p.2 s₂ := by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(g t₀).toRiemannianMetric⟩
    calc Manifold.riemannianEDist (𝓡 n) p.2 z
        ≤ Manifold.riemannianEDist (𝓡 n) p.2 x₀ + Manifold.riemannianEDist (𝓡 n) x₀ z :=
          Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (s₂ - s₁) + ENNReal.ofReal s₁ := by
          rw [Manifold.riemannianEDist_comm]
          exact ENNReal.add_lt_add hpx hz
      _ = ENNReal.ofReal s₂ := by rw [← ENNReal.ofReal_add (sub_pos.2 h12).le h₁, sub_add_cancel]
  have h := ball_subset_ball_of_inner_le (g t₀) (g p.1) (one_pos.trans hc) hp p.2 s₂ hz'
  rwa [hc', div_mul_cancel₀ _ hs₂.ne'] at h

omit [CompactSpace M] in
/-- A neck of a flow persists, with a worse quality, at nearby times and after dilations of the
shell near the identity. -/
theorem IsRicciFlowOn.eventually_isNeck_dilate (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    {ε₁ ε Q : ℝ} {φ : Space n → M} (h : IsNeck (g t₀) ε₁ Q φ) (hε : ε₁ < ε) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 (1 : ℝ), IsNeck (g p.1) ε Q (fun z => φ (p.2 • z)) := by
  have hε₁ := h.quality_pos
  have hε0 : 0 < ε := hε₁.trans hε
  have hinv : ε⁻¹ < ε₁⁻¹ := inv_strictAnti₀ hε₁ hε
  set d := (ε₁⁻¹ - ε⁻¹) / 3 with hd'
  have hd : 0 < d := by positivity
  set U := shell n (ε⁻¹ + 2 * d)
  set J := Ioo (Real.exp (-d)) (Real.exp d)
  set W := shell n ε₁⁻¹
  have hJ : J ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hd)) (Real.one_lt_exp_iff.2 hd)
  have hJU : ∀ c ∈ J, ∀ z ∈ U, c • z ∈ W := fun c hc z hz => by
    have hc0 : 0 < c := (Real.exp_pos _).trans hc.1
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hz)
    have e : ε₁⁻¹ = d + (ε⁻¹ + 2 * d) := by rw [hd']; ring
    show Real.exp (-ε₁⁻¹) < ‖c • z‖ ∧ ‖c • z‖ < Real.exp ε₁⁻¹
    rw [norm_smul, Real.norm_of_nonneg hc0.le, e, neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_lt_mul'' hc.1 hz.1 (Real.exp_pos _).le (Real.exp_pos _).le,
      mul_lt_mul'' hc.2 hz.2 hc0.le hz0.le⟩
  set S := I ×ˢ J
  set F : ℝ × ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun p z =>
    Q • p.2 ^ 2 • pullback (g p.1) φ (p.2 • z) - cylinder z with hF'
  have hF : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Space n => F q.1 q.2) (S ×ˢ U) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Space n => pullback (g q.1.1) φ (q.1.2 • q.2))
        (S ×ˢ U) :=
      ContDiffOn.comp (g := fun q : ℝ × Space n => pullback (g q.1) φ q.2)
        (f := fun q : (ℝ × ℝ) × Space n => (q.1.1, q.1.2 • q.2))
        (hg.contDiffOn_pullback (isOpen_shell n _) h.contMDiffOn)
        ((contDiffOn_fst.comp contDiffOn_fst fun _ _ => mem_univ _).prodMk
          ((contDiffOn_snd.comp contDiffOn_fst fun _ _ => mem_univ _).smul contDiffOn_snd)
          : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Space n => (q.1.1, q.1.2 • q.2)) (S ×ˢ U))
        fun q hq => ⟨hq.1.1, hJU _ hq.1.2 _ hq.2⟩
    refine ((((contDiffOn_snd.comp contDiffOn_fst fun _ _ => mem_univ _).pow 2).smul h1).const_smul
      Q).sub ?_
    exact ((contDiffOn_const (c := (2 : ℝ))).div
      ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn fun q hq =>
        pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero_of_mem_shell hq.2))).smul contDiffOn_const
  have hS : UniqueDiffOn ℝ S := by
    obtain ⟨a, ha, b, hb, hab⟩ := hg.nontrivial.exists_lt
    exact (uniqueDiffOn_convex hg.ordConnected.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hg.ordConnected.out ha hb)) isOpen_Ioo))).prod
      isOpen_Ioo.uniqueDiffOn
  set K := {z : Space n | Real.exp (-(ε⁻¹ + d)) ≤ ‖z‖} ∩ Metric.closedBall 0 (Real.exp (ε⁻¹ + d))
  have hK : IsCompact K :=
    (isCompact_closedBall 0 _).inter_left (isClosed_le continuous_const continuous_norm)
  have hKU : K ⊆ U := fun z hz => ⟨(Real.exp_lt_exp.2 (by linarith)).trans_le hz.1,
    (mem_closedBall_zero_iff.1 hz.2).trans_lt (Real.exp_lt_exp.2 (by linarith))⟩
  have hKs : shell n ε⁻¹ ⊆ K := fun z hz => ⟨((Real.exp_lt_exp.2 (by linarith)).trans hz.1).le,
    mem_closedBall_zero_iff.2 (hz.2.trans (Real.exp_lt_exp.2 (by linarith))).le⟩
  have h1S : ((t₀, (1 : ℝ)) : ℝ × ℝ) ∈ S := ⟨ht, mem_of_mem_nhds hJ⟩
  have hl : 𝓝[I] t₀ ×ˢ 𝓝 (1 : ℝ) = 𝓝[S] (t₀, 1) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.2 hJ]
  have key : ∀ j ∈ Finset.range (⌊ε⁻¹⌋₊ + 1), ∀ᶠ p in 𝓝[S] (t₀, 1), ∀ z ∈ K,
      ‖z‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (F p) z‖ < ε := fun j hj => by
    refine eventually_forall_mem_of_isCompact
      (P := fun p z => ‖z‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (F p) z‖ < ε) hK fun z hz => ?_
    have hc := ((continuousOn_snd.norm.pow (2 + j)).mul (continuousOn_norm_iteratedFDeriv_slice
      hS (isOpen_shell n _) j hF)) ((t₀, 1), z) ⟨h1S, hKU hz⟩
    rw [ContinuousWithinAt, nhdsWithin_prod_eq, (isOpen_shell n _).nhdsWithin_eq (hKU hz)] at hc
    refine hc.eventually_lt_const ?_
    have e : F (t₀, 1) = fun z => Q • pullback (g t₀) φ z - cylinder z := by
      funext z
      simp [F]
    show ‖z‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j (F (t₀, 1)) z‖ < ε
    rw [e]
    refine (h.close j ?_ z (shell_mono (by linarith) (hKU hz))).trans_lt hε
    exact ((Nat.le_floor_iff (inv_nonneg.2 hε0.le)).1 (Finset.mem_range_succ_iff.1 hj)).trans
      hinv.le
  rw [hl]
  filter_upwards [(eventually_all_finset _).2 key, self_mem_nhdsWithin] with p hp hpS
  have hc : p.2 ≠ 0 := ((Real.exp_pos _).trans hpS.2.1).ne'
  have hmaps : MapsTo (fun z : Space n => p.2 • z) (shell n ε⁻¹) W := fun z hz =>
    hJU _ hpS.2 _ (hKU (hKs hz))
  refine ⟨hε0, h.scale_pos, h.contMDiffOn.comp
    (contMDiff_iff_contDiff.2 (contDiff_const_smul p.2)).contMDiffOn hmaps,
    h.injOn.comp ((smul_right_injective (Space n) hc).injOn) hmaps, fun j hj z hz => ?_⟩
  have e : (fun z => Q • pullback (g p.1) (fun z => φ (p.2 • z)) z - cylinder z) =ᶠ[𝓝 z] F p := by
    filter_upwards [(isOpen_shell n _).mem_nhds hz] with w hw
    rw [pullback_comp_smul (g p.1) ((h.contMDiffOn.contMDiffAt ((isOpen_shell n _).mem_nhds
      (hmaps hw))).mdifferentiableAt (by simp))]
  rw [(e.iteratedFDeriv ℝ j).self_of_nhds]
  exact (hp j (Finset.mem_range_succ_iff.2 (Nat.le_floor hj)) z (hKs hz)).le

section Three

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {I : Set ℝ} {t₀ ε₁ ε C₁ C r₁ r : ℝ} {x₀ : M}

/-- Being on the middle sphere of a neck persists. -/
theorem IsRicciFlowOn.eventually_isNeckCentre (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    (hε : ε₁ < ε) (hε2 : ε ≤ 2) (h : IsNeckCentre (g t₀) ε₁ x₀) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, IsNeckCentre (g p.1) ε p.2 := by
  obtain ⟨Q, φ, hφ, y₀, hy₀, rfl⟩ := h
  obtain ⟨pa, ha, pb, hb, hp⟩ := eventually_prod_iff.1 (hg.eventually_isNeck_dilate ht hφ hε)
  have hy : y₀ ∈ shell 3 ε₁⁻¹ := mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hy₀
  have hn : Tendsto (fun y : Space 3 => ‖y‖) (𝓝 y₀) (𝓝 1) := hy₀ ▸ continuous_norm.tendsto y₀
  have h1 : φ '' {y | pb ‖y‖ ∧ 0 < ‖y‖} ∈ 𝓝 (φ y₀) := by
    rw [← hφ.map_nhds (hε.trans_le hε2) hy]
    exact image_mem_map ((hn.eventually hb).and (hn.eventually (lt_mem_nhds one_pos)))
  refine eventually_prod_iff.2 ⟨pa, ha, _, h1, ?_⟩
  intro t hta x hx
  obtain ⟨y, ⟨hpy, hy0⟩, rfl⟩ := hx
  refine ⟨Q, _, hp hta hpy, ‖y‖⁻¹ • y, norm_smul_inv_norm (norm_pos_iff.1 hy0), ?_⟩
  simp only [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]

variable [CompactSpace M]

/-- Lying in a cap persists. -/
theorem IsRicciFlowOn.eventually_isCapPoint (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    (hε : ε₁ < ε) (hC : C₁ < C) (h : IsCapPoint (g t₀) ε₁ C₁ x₀) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, IsCapPoint (g p.1) ε C p.2 := by
  obtain ⟨K, Q, φ, hφ, hxK, htop, hin, hout, hK⟩ := h
  have hQ := hφ.scale_pos
  have hC₁ : 0 < C₁ := by
    by_contra hneg
    push Not at hneg
    have h1 := (hK x₀ (interior_subset hxK)).2.2
    have h2 : C₁ / √Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)
    simp only [ball, ENNReal.ofReal_of_nonpos h2, not_lt_zero, mem_ofPred_eq] at h1
  have hC0 : 0 < C := hC₁.trans hC
  set δ := min (Q / C₁ - Q / C) ((C - C₁) * Q) with hδ'
  have hδ : 0 < δ := lt_min (sub_pos.2 (div_lt_div_of_pos_left hQ hC₁ hC))
    (mul_pos (sub_pos.2 hC) hQ)
  have hR : ∀ᶠ t in 𝓝[I] t₀, ∀ z ∈ (univ : Set M),
      |Global.scal (g t) z - Global.scal (g t₀) z| < δ := by
    refine eventually_forall_mem_of_isCompact
      (P := fun t z => |Global.scal (g t) z - Global.scal (g t₀) z| < δ) isCompact_univ
      fun z _ => ?_
    have h2 : Tendsto (fun p : ℝ × M => Global.scal (g t₀) p.2) (𝓝[I] t₀ ×ˢ 𝓝 z)
        (𝓝 (Global.scal (g t₀) z)) :=
      ((Global.contMDiff_scal (g t₀)).continuous.tendsto z).comp tendsto_snd
    exact ((tendsto_of_continuousOn_prod hg.continuousOn_scal ht z).sub h2).abs.eventually_lt_const
      (by simpa using hδ)
  have hJ : ∀ᶠ t in 𝓝[I] t₀, IsNeck (g t) ε Q φ := by
    refine (hg.eventually_isNeck_dilate ht hφ hε).curry.mono fun t h => ?_
    simpa using h.self_of_nhds
  have hball := hg.eventually_ball_subset_ball ht x₀ (div_nonneg hC₁.le (Real.sqrt_nonneg Q))
    (div_lt_div_of_pos_right hC (Real.sqrt_pos.2 hQ))
  have hsub : shell 3 ε⁻¹ ⊆ shell 3 ε₁⁻¹ := shell_mono (inv_anti₀ hφ.quality_pos hε.le)
  filter_upwards [(hR.prod_inl _), hJ.prod_inl _, hball,
    tendsto_snd.eventually (isOpen_interior.mem_nhds hxK)] with p hpR hpJ hpb hpK
  refine ⟨K, Q, φ, hpJ, hpK, htop,
    (image_mono (fun _ hy => And.intro (hsub hy.1) hy.2)).trans hin,
    hout.mono_left (image_mono (fun _ hy => And.intro (hsub hy.1) hy.2)), fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK z hz
  obtain ⟨h4, h5⟩ := abs_lt.1 (hpR z (mem_univ z))
  refine ⟨?_, ?_, hpb h3⟩
  · have h6 : Q / C₁ ≤ Global.scal (g t₀) z := (div_le_iff₀' hC₁).2 h1
    have h7 : δ ≤ Q / C₁ - Q / C := min_le_left _ _
    have h8 : Q / C ≤ Global.scal (g p.1) z := by linarith
    rw [div_le_iff₀' hC0] at h8
    exact h8
  · have h7 : δ ≤ (C - C₁) * Q := min_le_right _ _
    nlinarith

/-- A component of positive curvature persists. -/
theorem IsRicciFlowOn.eventually_isPositiveComponentPoint (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    (hC : C₁ < C) (hC₁ : 0 < C₁) (hR₀ : 0 < Global.scal (g t₀) x₀)
    (h : IsPositiveComponentPoint (g t₀) C₁ x₀) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, IsPositiveComponentPoint (g p.1) C p.2 := by
  have _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Space 3) M
  set K := connectedComponent x₀
  have hK : IsCompact K := isClosed_connectedComponent.isCompact
  set R₀ := Global.scal (g t₀) x₀
  have hS := tendsto_of_continuousOn_prod hg.continuousOn_scal ht
  have h1 : ∀ᶠ t in 𝓝[I] t₀, ∀ z ∈ K,
      (∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor (g t) z v v) ∧
        (C₁ + C) / 2 * Global.scal (g t) z > R₀ ∧
        Global.scal (g t) z < (C₁ + C) / 2 * R₀ := by
    refine eventually_forall_mem_of_isCompact (P := fun t z =>
      (∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor (g t) z v v) ∧
        (C₁ + C) / 2 * Global.scal (g t) z > R₀ ∧
        Global.scal (g t) z < (C₁ + C) / 2 * R₀) hK fun z hz => ?_
    obtain ⟨h0, h1, h2, -⟩ := h z hz
    have hz0 : 0 < Global.scal (g t₀) z := by nlinarith
    exact (hg.eventually_ricciTensor_pos ht h0).and
      ((((hS z).const_mul _).eventually_const_lt (by nlinarith)).and
        ((hS z).eventually_lt_const (by nlinarith)))
  obtain ⟨s, hs1, hs2⟩ := exists_between
    (div_lt_div_of_pos_right hC (Real.sqrt_pos.2 hR₀) : C₁ / √R₀ < C / √R₀)
  have hrad : ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, s < C / √(Global.scal (g p.1) p.2) :=
    (tendsto_const_nhds.div (hS x₀).sqrt (Real.sqrt_pos.2 hR₀).ne').eventually_const_lt hs2
  have hup : ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, (C₁ + C) / 2 * Global.scal (g p.1) p.2 < C * R₀ :=
    ((hS x₀).const_mul _).eventually_lt_const (by nlinarith)
  have hlo : ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, (C₁ + C) / 2 * R₀ < C * Global.scal (g p.1) p.2 :=
    ((hS x₀).const_mul _).eventually_const_lt (by nlinarith)
  filter_upwards [h1.prod_inl _, hg.eventually_ball_subset_ball ht x₀
    (div_nonneg hC₁.le (Real.sqrt_nonneg R₀)) hs1, hrad, hup, hlo,
    tendsto_snd.eventually (isOpen_connectedComponent.mem_nhds mem_connectedComponent)]
    with p hp hpb hpr hpu hpl hpK z hz
  rw [← connectedComponent_eq hpK] at hz
  obtain ⟨h2, h3, h4⟩ := hp z hz
  refine ⟨h2, ?_, (h4.trans hpl).le, Surgery.ball_subset_ball hpr.le (hpb (h z hz).2.2.2)⟩
  nlinarith

/-- A canonical neighbourhood persists at nearby times and points. -/
theorem IsRicciFlowOn.eventually_isCanonicalAt (hg : IsRicciFlowOn g I) (ht : t₀ ∈ I)
    (hε : ε₁ < ε) (hε2 : ε ≤ 2) (hC : C₁ < C) (hR : 0 < Global.scal (g t₀) x₀)
    (h : IsCanonicalAt (g t₀) ε₁ C₁ x₀) :
    ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀, IsCanonicalAt (g p.1) ε C p.2 := by
  obtain ⟨hshape, hgrad, htime⟩ := h
  have h1 : ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀,
      IsNeckCentre (g p.1) ε p.2 ∨ IsCapPoint (g p.1) ε C p.2 ∨
        IsPositiveComponentPoint (g p.1) C p.2 := by
    rcases hshape with h | h | h
    · exact (hg.eventually_isNeckCentre ht hε hε2 h).mono fun _ => Or.inl
    · exact (hg.eventually_isCapPoint ht hε hC h).mono fun _ => Or.inr ∘ Or.inl
    · have hC₁ : 0 < C₁ := by
        by_contra hneg
        push Not at hneg
        obtain ⟨-, hxx, -, -⟩ := h x₀ mem_connectedComponent
        nlinarith
      exact (hg.eventually_isPositiveComponentPoint ht hC hC₁ hR h).mono
        fun _ => Or.inr ∘ Or.inr
  have hS := tendsto_of_continuousOn_prod hg.continuousOn_scal ht x₀
  have hg3 : C₁ * Global.scal (g t₀) x₀ ^ 3 < C * Global.scal (g t₀) x₀ ^ 3 :=
    mul_lt_mul_of_pos_right hC (pow_pos hR 3)
  have ht2 : C₁ * Global.scal (g t₀) x₀ ^ 2 < C * Global.scal (g t₀) x₀ ^ 2 :=
    mul_lt_mul_of_pos_right hC (pow_pos hR 2)
  exact h1.and (((tendsto_of_continuousOn_prod hg.continuousOn_gradInner_scal ht x₀).eventually_lt
    ((hS.pow 3).const_mul C) (hgrad.trans_lt hg3)).mono (fun _ h => h.le) |>.and
    (((tendsto_of_continuousOn_prod hg.continuousOn_lap_scal_add ht x₀).abs.eventually_lt
      ((hS.pow 2).const_mul C) (htime.trans_lt ht2)).mono fun _ h => h.le))

/-- **Openness.** On a closed three-manifold, canonical neighbourhoods with better parameters at
one time of a Ricci flow give canonical neighbourhoods at all nearby times. The bound `ε ≤ 2`
makes the parametrisation of a neck an immersion. -/
theorem IsRicciFlowOn.eventually_hasCanonicalNeighbourhoods (hg : IsRicciFlowOn g I)
    (ht : t₀ ∈ I) (hcn : HasCanonicalNeighbourhoods (g t₀) ε₁ C₁ r₁) (hε : ε₁ < ε) (hε2 : ε ≤ 2)
    (hC : C₁ < C) (hr0 : 0 < r) (hr : r < r₁) :
    ∀ᶠ t in 𝓝[I] t₀, HasCanonicalNeighbourhoods (g t) ε C r := by
  have h : ∀ x₀ ∈ (univ : Set M), ∀ᶠ p in 𝓝[I] t₀ ×ˢ 𝓝 x₀,
      (r ^ 2)⁻¹ ≤ Global.scal (g p.1) p.2 → IsCanonicalAt (g p.1) ε C p.2 := fun x₀ _ => by
    have hr₁ : 0 < (r₁ ^ 2)⁻¹ := inv_pos.2 (pow_pos (hr0.trans hr) 2)
    by_cases hx : (r₁ ^ 2)⁻¹ ≤ Global.scal (g t₀) x₀
    · exact (hg.eventually_isCanonicalAt ht hε hε2 hC (hr₁.trans_le hx) (hcn x₀ hx)).mono
        fun _ h _ => h
    · have hlt : Global.scal (g t₀) x₀ < (r ^ 2)⁻¹ :=
        (lt_of_not_ge hx).trans (inv_strictAnti₀ (pow_pos hr0 2)
          (pow_lt_pow_left₀ hr hr0.le two_ne_zero))
      exact ((tendsto_of_continuousOn_prod hg.continuousOn_scal ht x₀).eventually_lt_const
        hlt).mono fun _ h1 h2 => absurd h2 (not_le.2 h1)
  exact (eventually_forall_mem_of_isCompact
    (P := fun t x => (r ^ 2)⁻¹ ≤ Global.scal (g t) x → IsCanonicalAt (g t) ε C x)
    isCompact_univ h).mono fun t h x => h x (mem_univ x)

end Three

end Riemannian
