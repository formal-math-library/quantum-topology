/-
Curvature along a pointed limit.
-/
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.Compactness.CurvatureConvergence
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings

/-!
# Curvature along a pointed limit

Along a pointed limit through embeddings the scalar curvature converges uniformly on compact sets,
`|∇R|²` and `ΔR + 2|Ric|²` converge at every point, and positivity of the Ricci tensor on a
compact set is inherited.

* `Riemannian.Coord.tensorInner_ric_pullback`: `|Ric|²` is natural.
* `Riemannian.IsPointedLimit.eventually_abs_scal_sub_lt`, `tendsto_scal`.
* `Riemannian.IsPointedLimit.tendsto_gradInner_scal`, `tendsto_lap_scal_add`.
* `Riemannian.IsPointedLimit.eventually_ricciTensor_pos`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace Coord

variable {n : ℕ} {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U U' : Set (Space n)}
  {τ : Space n → Space n} {y : Space n}

/-- **The squared norm of the Ricci tensor does not depend on the coordinates.** -/
theorem tensorInner_ric_pullback (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U)
    (hy' : τ y ∈ U') (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) :
    tensorInner m (ric m) (ric m) y = tensorInner m' (ric m') (ric m') (τ y) := by
  let F := Plane.ricciLM hm' hy'
  set D := fderiv ℝ τ y
  have hric : ∀ i j, ric m i j y = F (D (vec i)) (D (vec j)) := fun i j =>
    ((Plane.ricciLM_apply hm' hy' _ _).trans (ricci_pullback hm hm' hy hy' hτ hp _ _)).symm
  have hric' : ∀ i j, ric m' i j (τ y) = F (vec i) (vec j) := fun i j =>
    (Plane.ricciLM_apply hm' hy' (vec i) (vec j)).symm
  let P : Space n → Space n → Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := fun a b =>
    LinearMap.mk₂ ℝ (fun u v => F a u * F b v)
      (fun u u' v => by simp [add_mul]) (fun s u v => by simp [mul_assoc])
      (fun u v v' => by simp [mul_add]) (fun s u v => by simp [mul_left_comm])
  let Q : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => ∑ j, ∑ l, ginv m' j l (τ y) * (F a (vec j) * F b (vec l)))
      (fun a a' b => by simp [add_mul, mul_add, Finset.sum_add_distrib])
      (fun s a b => by simp [Finset.mul_sum, mul_left_comm, mul_assoc])
      (fun a b b' => by simp [mul_add, Finset.sum_add_distrib])
      (fun s a b => by simp [Finset.mul_sum, mul_left_comm])
  have hinner : ∀ a b, ∑ j, ∑ l, ginv m j l y * (F a (D (vec j)) * F b (D (vec l))) = Q a b :=
    fun a b => sum_ginv_mul_pullback hm hy hp (P a b)
  calc tensorInner m (ric m) (ric m) y
      = ∑ i, ∑ k, ginv m i k y * Q (D (vec i)) (D (vec k)) := by
        simp only [tensorInner, hric, ← hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, ∑ k, ginv m' i k (τ y) * Q (vec i) (vec k) := sum_ginv_mul_pullback hm hy hp Q
    _ = tensorInner m' (ric m') (ric m') (τ y) := by
        simp only [tensorInner, hric', Q, LinearMap.mk₂_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => by ring

end Coord

open Coord (Space)

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- A metric is one on every smaller open set. -/
theorem isMetricOn_of_subset {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U W : Set (Space n)}
    (hm : IsMetricOn m U) (hWo : IsOpen W) (hW : W ⊆ U) : IsMetricOn m W :=
  ⟨hWo, hm.contDiffOn.mono hW, hm.symm, fun z hz => hm.pos z (hW hz)⟩

namespace IsPointedLimit

/-- Near a point the forms read in the chart are eventually metrics, through which the curvature
quantities of the targets are computed. -/
theorem exists_nhds_chart (hF : IsPointedLimit l g x h p F) (y : H) :
    ∃ W : Set (Space n), IsOpen W ∧ chartAt (Space n) y y ∈ W ∧
      W ⊆ (chartAt (Space n) y).target ∧ ∀ᶠ i in l,
        IsMetricOn (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y)) W ∧
        ∀ z ∈ W, ∀ c' ∈ atlas (Space n) (M i), F i ((chartAt (Space n) y).symm z) ∈ c'.source →
          ContDiffAt ℝ ∞ (c' ∘ F i ∘ (chartAt (Space n) y).symm) z ∧
          PullsBackNear (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))
            (chartMetric (g i).inner c') (c' ∘ F i ∘ (chartAt (Space n) y).symm) z := by
  obtain ⟨O, hO, hyO, hOc, hev⟩ :=
    hF.eventually_exists_openPartialHomeomorph (isCompact_singleton (x := y))
  obtain ⟨V, hV, hyV, hfV, -, -⟩ := hF.tendstoNear y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hl : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
  set W := c.target ∩ c.symm ⁻¹' O ∩ V
  have hWo : IsOpen W := (c.isOpen_inter_preimage_symm hO).inter hV
  refine ⟨W, hWo,
    ⟨⟨c.map_source (mem_chart_source _ y), by rw [mem_preimage, hl]; exact hyO rfl⟩, hyV⟩,
    fun z hz => hz.1.1, ?_⟩
  filter_upwards [hev, hfV, hF.eventually_bijective_mfderiv hOc] with i ⟨Φ, hΦs, hΦF, hΦ⟩ hfi hbij
  have hsmO : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (F i) O := by rw [← hΦF, ← hΦs]; exact hΦ
  have hpull : ∀ z ∈ W, ∀ c' ∈ atlas (Space n) (M i), F i (c.symm z) ∈ c'.source →
      ContDiffAt ℝ ∞ (c' ∘ F i ∘ c.symm) z ∧
      PullsBackNear (chartMetric (comapForm (F i) (g i)) c) (chartMetric (g i).inner c')
        (c' ∘ F i ∘ c.symm) z := fun z hz c' hc' hz' =>
    pullsBackNear_chartMetric_comap (comapForm (F i) (g i)) (g i).inner hc hc' hz.1.1 hz' hO hz.1.2
      hsmO fun w _ u v => rfl
  refine ⟨⟨hWo, hfi.mono inter_subset_right, fun z u v => (g i).symm (F i (c.symm z)) _ _,
    fun z hz u hu => ?_⟩, hpull⟩
  let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) c.symm z
  let D : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) (F i) (c.symm z)
  have hA : Function.Injective A :=
    ((mdifferentiable_of_mem_atlas (I := 𝓡 n) hc).symm.mfderiv_bijective hz.1.1).1
  have hD : Function.Injective D := (hbij _ (subset_closure hz.1.2)).1
  have h0 : D (A u) ≠ 0 := fun h0 => hu (hA (hD (h0.trans ((congrArg D (map_zero A)).trans
    (map_zero D)).symm)))
  have h1 : 0 < (g i).inner (F i (c.symm z)) (D (A u)) (D (A u)) :=
    (g i).pos (F i (c.symm z)) (D (A u)) h0
  exact h1

/-- **The readings.** Near each point the curvature quantities of the targets are those of the
forms read in the chart. -/
theorem exists_nhds_readings (hF : IsPointedLimit l g x h p F) (y : H) :
    ∃ W : Set (Space n), IsOpen W ∧ chartAt (Space n) y y ∈ W ∧
      W ⊆ (chartAt (Space n) y).target ∧ ∀ᶠ i in l,
        IsMetricOn (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y)) W ∧
        ∀ z ∈ W,
          Global.scal (g i) (F i ((chartAt (Space n) y).symm z)) =
            Coord.scal (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y)) z ∧
          Global.gradInner (g i) (Global.scal (g i)) (Global.scal (g i))
              (F i ((chartAt (Space n) y).symm z)) =
            Coord.gradInner (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))
              (Coord.scal (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y)))
              (Coord.scal (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))) z ∧
          Global.lap (g i) (Global.scal (g i)) (F i ((chartAt (Space n) y).symm z)) =
            Coord.lap (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))
              (Coord.scal (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))) z ∧
          Global.ricNormSq (g i) (F i ((chartAt (Space n) y).symm z)) =
            Coord.tensorInner (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))
              (Coord.ric (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y)))
              (Coord.ric (chartMetric (comapForm (F i) (g i)) (chartAt (Space n) y))) z := by
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_chart y
  refine ⟨W, hWo, hyW, hWt, hev.mono fun i ⟨hm, hpull⟩ => ⟨hm, fun z hz => ?_⟩⟩
  set c := chartAt (Space n) y
  set w := F i (c.symm z)
  set c' := chartAt (Space n) w
  have hc' : c' ∈ atlas (Space n) (M i) := chart_mem_atlas _ w
  have hw : w ∈ c'.source := mem_chart_source _ w
  obtain ⟨hτ, hp⟩ := hpull z hz c' hc' hw
  set τ := c' ∘ F i ∘ c.symm
  have hm' := isMetricOn_chartMetric (g i) hc'
  have hτz : τ z = Global.chartPt w := rfl
  have hz' : τ z ∈ c'.target := c'.map_source hw
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  -- the scalar curvature, near the point
  have hev' : Coord.scal (chartMetric (comapForm (F i) (g i)) c) =ᶠ[𝓝 z]
      (Global.scal (g i) ∘ c'.symm) ∘ τ := by
    have hcont : ContinuousAt τ z := hτ.continuousAt
    filter_upwards [hp.eventually_nhds, (hτ.of_le h3).eventually (by simp), hWo.mem_nhds hz,
      hcont.preimage_mem_nhds (c'.open_target.mem_nhds hz')] with u hu hτu huW hut
    rw [Coord.scal_pullback hm hm' huW hut hτu hu, Function.comp_apply,
      Function.comp_apply, Global.scal_eq (g i) hc' (c'.map_target hut), c'.right_inv hut]
  have hsm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Global.scal (g i)) w := Global.contMDiff_scal _ w
  have hd : ∀ k : ℕ∞ω, k ≤ ∞ → ContDiffAt ℝ k (Global.scal (g i) ∘ c'.symm) (τ z) := fun k hk =>
    Global.contDiffAt_comp_symm hk hc' hw (hsm.of_le hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Coord.scal_pullback hm hm' hz hz' (hτ.of_le h3) hp]
    rfl
  · rw [Coord.gradInner_pullback hm hz (hτ.differentiableAt (by simp)) hp
      ((hd 1 (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero)
      ((hd 1 (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero) hev' hev']
    rfl
  · rw [Coord.lap_pullback hm hm' hz hz' (hτ.of_le h2) hp (hd 2 h2) hev']
    rfl
  · rw [Coord.tensorInner_ric_pullback hm hm' hz hz' (hτ.of_le h3) hp]
    rfl

/-- **The scalar curvature converges uniformly on compact sets.** -/
theorem eventually_abs_scal_sub_lt (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ y ∈ K, |Global.scal (g i) (F i y) - Global.scal h y| < η := by
  refine hK.induction_on
    (p := fun S => ∀ᶠ i in l, ∀ y ∈ S, |Global.scal (g i) (F i y) - Global.scal h y| < η)
    (Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun y hy => ?_
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_readings y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hS := Coord.tendstoNear_scal (hF.tendstoNear y) (hev.mono fun i hi => hi.1)
    (isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt) hyW
  obtain ⟨V, hV, hyV, -, -, hd⟩ := hS
  refine ⟨c.source ∩ c ⁻¹' (W ∩ V), mem_nhdsWithin_of_mem_nhds
    ((c.isOpen_inter_preimage (hWo.inter hV)).mem_nhds ⟨mem_chart_source _ y, hyW, hyV⟩), ?_⟩
  filter_upwards [hev, (hd 0).eventually_norm_sub_lt hη] with i hi hi' u hu
  have h1 := (hi.2 _ hu.2.1).1
  rw [c.left_inv hu.1] at h1
  rw [h1, Global.scal_eq h hc hu.1]
  simpa [Real.norm_eq_abs] using hi' (c u) hu.2.2

/-- The scalar curvature converges at each point. -/
theorem tendsto_scal (hF : IsPointedLimit l g x h p F) (y : H) :
    Tendsto (fun i => Global.scal (g i) (F i y)) l (𝓝 (Global.scal h y)) :=
  Metric.tendsto_nhds.2 fun η hη =>
    (hF.eventually_abs_scal_sub_lt isCompact_singleton hη).mono fun i hi => by
      rw [Real.dist_eq]
      exact hi y rfl

/-- The squared norm of the differential of the scalar curvature converges. -/
theorem tendsto_gradInner_scal (hF : IsPointedLimit l g x h p F) (y : H) :
    Tendsto (fun i => Global.gradInner (g i) (Global.scal (g i)) (Global.scal (g i)) (F i y)) l
      (𝓝 (Global.gradInner h (Global.scal h) (Global.scal h) y)) := by
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_readings y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hm := isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt
  have hl : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
  have hG := hev.mono fun i hi => hi.1
  have hS := Coord.tendstoNear_scal (hF.tendstoNear y) hG hm hyW
  have h0 := Coord.tendsto_gradInner hm hyW (hF.tendstoNear y) hS hS
  have e : Global.gradInner h (Global.scal h) (Global.scal h) y =
      Coord.gradInner (chartMetric h.inner c) (Coord.scal (chartMetric h.inner c))
        (Coord.scal (chartMetric h.inner c)) (c y) := by
    have he : Global.scal h ∘ c.symm =ᶠ[𝓝 (c y)] Coord.scal (chartMetric h.inner c) :=
      eventually_of_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source _ y)))
        fun z hz => by
          rw [Function.comp_apply, Global.scal_eq h hc (c.map_target hz), c.right_inv hz]
    show Coord.gradInner (chartMetric h.inner c) _ _ (c y) = _
    simp only [Coord.gradInner, Coord.pd]
    rw [he.fderiv_eq]
  rw [e]
  refine h0.congr' (hev.mono fun i hi => ?_)
  have h1 := (hi.2 _ hyW).2.1
  rw [hl] at h1
  exact h1.symm

/-- The time derivative `ΔR + 2|Ric|²` of the scalar curvature converges. -/
theorem tendsto_lap_scal_add (hF : IsPointedLimit l g x h p F) (y : H) :
    Tendsto (fun i => Global.lap (g i) (Global.scal (g i)) (F i y) +
        2 * Global.ricNormSq (g i) (F i y)) l
      (𝓝 (Global.lap h (Global.scal h) y + 2 * Global.ricNormSq h y)) := by
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_readings y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hm := isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt
  have hl : c.symm (c y) = y := c.left_inv (mem_chart_source _ y)
  have hG := hev.mono fun i hi => hi.1
  have hS := Coord.tendstoNear_scal (hF.tendstoNear y) hG hm hyW
  have hR := fun j k => (Coord.tendstoNear_ric hG hm hyW (hF.tendstoNear y) j k).tendsto_apply
  have h0 := (Coord.tendsto_lap hG hm hyW (hF.tendstoNear y) hS).add
    ((Coord.tendsto_tensorInner hm hyW (hF.tendstoNear y) hR hR).const_mul 2)
  have e : Global.lap h (Global.scal h) y =
      Coord.lap (chartMetric h.inner c) (Coord.scal (chartMetric h.inner c)) (c y) := by
    have he : Global.scal h ∘ c.symm =ᶠ[𝓝 (c y)] Coord.scal (chartMetric h.inner c) :=
      eventually_of_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source _ y)))
        fun z hz => by
          rw [Function.comp_apply, Global.scal_eq h hc (c.map_target hz), c.right_inv hz]
    show Coord.lap (chartMetric h.inner c) _ (c y) = _
    have e1 : ∀ j, Coord.pd j (Global.scal h ∘ c.symm) =ᶠ[𝓝 (c y)]
        Coord.pd j (Coord.scal (chartMetric h.inner c)) := fun j =>
      he.eventuallyEq_nhds.mono fun z hz => by simp only [Coord.pd, hz.fderiv_eq]
    simp only [Coord.lap, Coord.hess, Coord.cov1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    · exact congrArg (fun L : Space n →L[ℝ] ℝ => L (Coord.vec i)) (e1 j).fderiv_eq
    · exact Finset.sum_congr rfl fun k _ => congrArg _ (e1 k).self_of_nhds
  rw [e]
  refine h0.congr' (hev.mono fun i hi => ?_)
  have h1 := (hi.2 _ hyW).2.2
  rw [hl] at h1
  simp only [h1.1, h1.2]
  rfl

/-- **Positive Ricci curvature on a compact set is inherited.** -/
theorem eventually_ricciTensor_pos (hF : IsPointedLimit l g x h p F) {K : Set H}
    (hK : IsCompact K) (hpos : ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y, v ≠ 0 →
      0 < ricciTensor h y v v) :
    ∀ᶠ i in l, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) (F i y), v ≠ 0 →
      0 < ricciTensor (g i) (F i y) v v := by
  suffices key : ∀ y ∈ K, ∃ t ∈ 𝓝[K] y, ∀ᶠ i in l, ∀ u ∈ t, ∀ v : TangentSpace (𝓡 n) (F i u),
      v ≠ 0 → 0 < ricciTensor (g i) (F i u) v v from
    hK.induction_on
      (p := fun S => ∀ᶠ i in l, ∀ u ∈ S, ∀ v : TangentSpace (𝓡 n) (F i u), v ≠ 0 →
        0 < ricciTensor (g i) (F i u) v v)
      (Eventually.of_forall fun _ u hu => absurd hu (notMem_empty u))
      (fun s t hst ht => ht.mono fun i hi u hu => hi u (hst hu))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with i hi hi' u hu
        exact hu.elim (hi u) (hi' u)) key
  intro y hy
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_chart y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hm := isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt
  have hG := hev.mono fun i hi => hi.1
  choose V hV hyV hfV hgV hd using fun j k =>
    Coord.tendstoNear_ric hG hm hyW (hF.tendstoNear y) j k
  let q : (Fin n → Fin n → ℝ) × Space n → ℝ :=
    fun a => ∑ j, ∑ k, a.2 j * a.2 k * a.1 j k
  have hq : Continuous q := by fun_prop
  -- the quadratic form of the limit is positive on the unit sphere, so nearby ones are
  have hnear : ∀ᶠ a in 𝓝 (fun j k => Coord.ric (chartMetric h.inner c) j k (c y)),
      ∀ u ∈ Metric.sphere (0 : Space n) 1, 0 < q (a, u) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu => ?_
    refine hq.continuousAt.eventually_const_lt (?_ : (0 : ℝ) < q (_, u))
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
    show 0 < ∑ j, ∑ k, u j * u k * Coord.ric (chartMetric h.inner c) j k (c y)
    rw [← Coord.ricci_eq_sum_ric hm hyW]
    obtain ⟨v, hv⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 n) hc).mfderiv_bijective
      (mem_chart_source _ y)).2 u
    rw [← hv, ← ricciTensor_eq_ricci h hc (mem_chart_source _ y)]
    exact hpos y hy v fun h0 => hu0 (by rw [← hv, h0]; exact map_zero _)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnear
  have hcont : ∀ᶠ z in 𝓝 (c y), ∀ j k,
      |Coord.ric (chartMetric h.inner c) j k z - Coord.ric (chartMetric h.inner c) j k (c y)| <
        η / 2 :=
    eventually_all.2 fun j => eventually_all.2 fun k =>
      (Metric.tendsto_nhds.1 (((hgV j k).contDiffAt ((hV j k).mem_nhds
        (hyV j k))).continuousAt) (η / 2) (half_pos hη)).mono fun z hz => by
          rwa [Real.dist_eq] at hz
  obtain ⟨Z, hZ, hZo, hyZ⟩ := eventually_nhds_iff.1 (hcont.and ((hWo.eventually_mem hyW).and
    (eventually_all.2 fun j => eventually_all.2 fun k => (hV j k).eventually_mem (hyV j k))))
  refine ⟨c.source ∩ c ⁻¹' Z, mem_nhdsWithin_of_mem_nhds
    ((c.isOpen_inter_preimage hZo).mem_nhds ⟨mem_chart_source _ y, hyZ⟩), ?_⟩
  filter_upwards [hev, eventually_all.2 fun j => eventually_all.2 fun k =>
    (hd j k 0).eventually_norm_sub_lt (half_pos hη)] with i hi hi' u hu v hv
  obtain ⟨hz1, hzW, hzV⟩ := hZ _ hu.2
  set z := c u
  have hzu : c.symm z = u := c.left_inv hu.1
  set c' := chartAt (Space n) (F i u)
  have hc' : c' ∈ atlas (Space n) (M i) := chart_mem_atlas _ _
  have hw : F i (c.symm z) ∈ c'.source := by rw [hzu]; exact mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := hi.2 z hzW c' hc' hw
  set τ := c' ∘ F i ∘ c.symm
  have hτz : τ z = c' (F i u) := congrArg (fun a => c' (F i a)) hzu
  rw [ricciTensor_eq_ricci (g i) hc' (mem_chart_source _ (F i u))]
  let w : Space n := mfderiv (𝓡 n) (𝓡 n) c' (F i u) v
  change 0 < ricci (chartMetric (g i).inner c') (c' (F i u)) w w
  obtain ⟨a, ha⟩ := surjective_fderiv_of_pullsBack hi.1 hzW hp w
  rw [← hτz, ← ha, ricci_pullback hi.1 (isMetricOn_chartMetric (g i) hc') hzW (c'.map_source hw)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp, Coord.ricci_eq_sum_ric hi.1 hzW]
  have ha0 : a ≠ 0 := fun h0 => hv
    (((mdifferentiable_of_mem_atlas (I := 𝓡 n) hc').mfderiv_bijective
      (mem_chart_source _ (F i u))).1 (((show w = 0 by rw [← ha, h0, map_zero]).trans (map_zero _).symm)))
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h1 := hball (a := fun j k => Coord.ric (chartMetric (comapForm (F i) (g i)) c) j k z) ?_
    (‖a‖⁻¹ • a) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hna.ne'])
  · simp only [q, PiLp.smul_apply, smul_eq_mul] at h1
    have e : ∀ j k, ‖a‖⁻¹ * a j * (‖a‖⁻¹ * a k) *
        Coord.ric (chartMetric (comapForm (F i) (g i)) c) j k z =
      (‖a‖⁻¹) ^ 2 * (a j * a k * Coord.ric (chartMetric (comapForm (F i) (g i)) c) j k z) :=
      fun j k => by ring
    simp only [e, ← Finset.mul_sum] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  · rw [Metric.mem_ball, dist_pi_lt_iff hη]
    refine fun j => (dist_pi_lt_iff hη).2 fun k => ?_
    rw [Real.dist_eq]
    have h2 := hi' j k z (hzV j k)
    rw [Real.norm_eq_abs] at h2
    linarith [abs_sub_le (Coord.ric (chartMetric (comapForm (F i) (g i)) c) j k z)
      (Coord.ric (chartMetric h.inner c) j k z) (Coord.ric (chartMetric h.inner c) j k (c y)),
      hz1 j k]

end IsPointedLimit

end Riemannian
