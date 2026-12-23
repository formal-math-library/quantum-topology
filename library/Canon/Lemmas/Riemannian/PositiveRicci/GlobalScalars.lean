/-
Scalar functions of a flow on a manifold and their spatial extrema.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.PositiveRicci.Setting

/-!
# Scalar functions along a Ricci flow and the maximum principle

* `Riemannian.Coord.IsMetricFamilyOn.contDiffOn_derivSq`, `contDiffOn_tfSq`: `|∇^k Rm|²` and
  `|Ric - (R/n) g|²` are smooth in time and space.
* `Riemannian.IsRicciFlowOn.hasDerivWithinAt_scal`: `∂R/∂t = ΔR + 2 |Ric|²` on a manifold.
* `Riemannian.IsRicciFlowOn.continuousOn_scal`, `continuousOn_tfSq`, `continuousOn_derivSq` and
  `hasDerivWithinAt_tfSq`, `hasDerivWithinAt_derivSq`: the dependence on time.
* `Riemannian.Global.pd_eq_zero_and_lap_nonpos_of_isMax`,
  `pd_eq_zero_and_lap_nonneg_of_isMin`: the conditions at a spatial extremum, read in a chart.
* `Riemannian.Global.le_add_mul_of_chart`: a function whose time derivative is at most `C` at its
  spatial maxima is at most its initial bound plus `C t`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Coord

variable {n m : ℕ} {I : Set ℝ} {U : Set (Space n)}
  {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

namespace IsMetricFamilyOn

/-- The covariant derivative of components smooth in time and space is smooth in time and
space. -/
theorem contDiffOn_cov (hG : IsMetricFamilyOn G I U) {S : ℝ → Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Space n => S p.1 a p.2) (I ×ˢ U))
    (a : Fin (m + 1) → Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => cov (G p.1) (S p.1) a p.2) (I ×ˢ U) :=
  (hG.contDiffOn_pd (F := fun s => S s (Fin.tail a)) (hS _) _).sub <|
    ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ => (hG.contDiffOn_gamma _ _ _).mul (hS _)

/-- The iterated covariant derivatives of such components are smooth in time and space. -/
theorem contDiffOn_covIter (hG : IsMetricFamilyOn G I U) {S : ℝ → Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Space n => S p.1 a p.2) (I ×ˢ U)) :
    ∀ (k : ℕ) (a : Fin (m + k) → Fin n),
      ContDiffOn ℝ ∞ (fun p : ℝ × Space n => covIter (G p.1) k (S p.1) a p.2) (I ×ˢ U)
  | 0, a => hS a
  | k + 1, a => hG.contDiffOn_cov (S := fun s => covIter (G s) k (S s))
      (hG.contDiffOn_covIter hS k) a

/-- The inner product of such components is smooth in time and space. -/
theorem contDiffOn_compInner (hG : IsMetricFamilyOn G I U) {S S' : ℝ → Comp n m}
    (hS : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Space n => S p.1 a p.2) (I ×ˢ U))
    (hS' : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × Space n => S' p.1 a p.2) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => compInner (G p.1) (S p.1) (S' p.1) p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_prod fun _ _ => hG.contDiffOn_ginv _ _).mul ((hS _).mul (hS' _))

/-- The lowered curvature tensor is smooth in time and space. -/
theorem contDiffOn_rmComp (hG : IsMetricFamilyOn G I U) (a : Fin 4 → Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => rmComp (G p.1) a p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun _ _ => (hG.contDiffOn_riem _ _ _ _).mul (hG.contDiffOn_gram _ _)

/-- The traceless Ricci tensor is smooth in time and space. -/
theorem contDiffOn_tfRic (hG : IsMetricFamilyOn G I U) (a : Fin 2 → Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => tfRic (G p.1) a p.2) (I ×ˢ U) :=
  (hG.contDiffOn_ric _ _).sub ((hG.contDiffOn_scal.div_const _).mul (hG.contDiffOn_gram _ _))

/-- The function `|∇^k Rm|²` is smooth in time and space. -/
theorem contDiffOn_derivSq (hG : IsMetricFamilyOn G I U) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => derivSq (G p.1) k p.2) (I ×ˢ U) :=
  hG.contDiffOn_compInner (S := fun s => covIter (G s) k (rmComp (G s)))
    (S' := fun s => covIter (G s) k (rmComp (G s)))
    (hG.contDiffOn_covIter (S := fun s => rmComp (G s)) hG.contDiffOn_rmComp k)
    (hG.contDiffOn_covIter (S := fun s => rmComp (G s)) hG.contDiffOn_rmComp k)

/-- The function `|Ric - (R/n) g|²` is smooth in time and space. -/
theorem contDiffOn_tfSq (hG : IsMetricFamilyOn G I U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => tfSq (G p.1) p.2) (I ×ˢ U) :=
  hG.contDiffOn_compInner (S := fun s => tfRic (G s)) (S' := fun s => tfRic (G s))
    hG.contDiffOn_tfRic hG.contDiffOn_tfRic

end IsMetricFamilyOn

/-- The Laplacian of a negation. -/
theorem lap_neg (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (f : Space n → ℝ) (y : Space n) :
    lap g (fun z => -f z) y = -lap g f y := by
  have e : ∀ j, pd j (fun z => -f z) = fun z => -pd j f z := fun j => funext (pd_neg j f)
  simp only [lap, hess, cov1, e, pd_neg, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    neg_add_eq_sub]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- At a local maximum of a function that is twice continuously differentiable its partial
derivatives vanish and its Laplacian is nonpositive. -/
theorem pd_eq_zero_and_lap_nonpos {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}
    {f : Space n → ℝ} (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffAt ℝ 2 f y)
    (hmax : IsLocalMax f y) : (∀ i, pd i f y = 0) ∧ lap g f y ≤ 0 := by
  refine ⟨fun i => by simp [pd, hmax.fderiv_eq_zero], ?_⟩
  have h := lap_nonneg_of_isLocalMin hg hy hf.neg hmax.neg
  rw [lap_neg] at h
  linarith

end Coord

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ} {x : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- **The evolution of the scalar curvature**: `∂R/∂t = ΔR + 2 |Ric|²`. -/
theorem IsRicciFlowOn.hasDerivWithinAt_scal (hg : IsRicciFlowOn g I) (ht : t ∈ I) (x : M) :
    HasDerivWithinAt (fun s => Global.scal (g s) x)
      (Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) I t := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  refine ((hg.isFlowOn_chart hc).hasDerivWithinAt_scal hg.ordConnected hg.nontrivial ht
    (Global.chartPt_mem x)).congr_deriv ?_
  congr 1
  refine Entropy.lap_congr ?_
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds
    (Global.chartPt_mem x)] with z hz
  rw [Function.comp_apply, Global.scal_eq _ hc ((chartAt _ x).map_target hz),
    (chartAt _ x).right_inv hz]

namespace Global

/-- A spatial maximum, read in a chart: the partial derivatives vanish and the Laplacian is
nonpositive. -/
theorem pd_eq_zero_and_lap_nonpos_of_isMax (h : ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) {v : M → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f e.target)
    (hv : ∀ z ∈ e.source, v z = f (e z)) (hmax : ∀ z, v z ≤ v x) :
    (∀ i, Coord.pd i f (e x) = 0) ∧ Coord.lap (chartMetric h.inner e) f (e x) ≤ 0 := by
  have hy : e x ∈ e.target := e.map_source hx
  refine Coord.pd_eq_zero_and_lap_nonpos (isMetricOn_chartMetric h he) hy
    (hf.contDiffAt (e.open_target.mem_nhds hy)) ?_
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  have h1 := hmax (e.symm z)
  rwa [hv _ (e.map_target hz), hv x hx, e.right_inv hz] at h1

/-- A spatial minimum, read in a chart: the partial derivatives vanish and the Laplacian is
nonnegative. -/
theorem pd_eq_zero_and_lap_nonneg_of_isMin (h : ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) {v : M → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f e.target)
    (hv : ∀ z ∈ e.source, v z = f (e z)) (hmin : ∀ z, v x ≤ v z) :
    (∀ i, Coord.pd i f (e x) = 0) ∧ 0 ≤ Coord.lap (chartMetric h.inner e) f (e x) := by
  obtain ⟨h0, h1⟩ := pd_eq_zero_and_lap_nonpos_of_isMax h he hx (v := fun z => -v z)
    (f := fun z => -f z) hf.neg (fun z hz => by rw [hv z hz]) fun z => neg_le_neg (hmin z)
  refine ⟨fun i => ?_, ?_⟩
  · simpa [Coord.pd_neg] using h0 i
  · rw [Coord.lap_neg] at h1
    linarith

omit [IsManifold (𝓡 n) ∞ M] in
/-- A function on times and points that is continuous in time and coordinates in each chart is
continuous. -/
theorem continuousOn_of_chart {u : ℝ → M → ℝ}
    {F : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F e p.1 p.2) (I ×ˢ e.target))
    (hu : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ I, ∀ z ∈ e.source,
      u s z = F e s (e z)) :
    ContinuousOn (Function.uncurry u) (I ×ˢ univ) := by
  intro p hp
  set c := chartAt (EuclideanSpace ℝ (Fin n)) p.2
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) p.2
  have h1 : ContinuousOn (Function.uncurry u) (I ×ˢ c.source) :=
    ((hF c hc).comp (continuousOn_fst.prodMk (c.continuousOn.comp continuousOn_snd fun q hq => hq.2))
      fun q hq => ⟨hq.1, c.map_source hq.2⟩).congr fun q hq => hu c hc q.1 hq.1 q.2 hq.2
  refine (h1 p ⟨hp.1, mem_chart_source _ p.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((c.open_source.preimage continuous_snd).mem_nhds (mem_chart_source _ p.2))]
    with q hq hq' using ⟨hq.1, hq'⟩

/-- **The maximum principle for a function given by formulas in the charts**: if at spatial maxima,
where the partial derivatives vanish and the Laplacian is nonpositive, the time derivative is at
most `C`, then the function is at most its bound at time `0` plus `C t`. -/
theorem le_add_mul_of_chart [CompactSpace M] {T C A : ℝ} {u : ℝ → M → ℝ}
    (F : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F e p.1 p.2) (Ico 0 T ×ˢ e.target))
    (hu : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ico 0 T, ∀ z ∈ e.source,
      u s z = F e s (e z))
    (hmax : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ioo 0 T, ∀ y ∈ e.target, ∀ d : ℝ,
      HasDerivWithinAt (fun r => F e r y) d (Ico 0 T) s → (∀ i, Coord.pd i (F e s) y = 0) →
      Coord.lap (chartMetric (g s).inner e) (F e s) y ≤ 0 → d ≤ C)
    (h0 : ∀ x, u 0 x ≤ A) (ht : t ∈ Ico 0 T) (x : M) : u t x ≤ A + C * t := by
  set c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
    fun z => chartAt (EuclideanSpace ℝ (Fin n)) z
  set u' : ℝ → M → ℝ := fun s z => derivWithin (fun r => u r z) (Ico 0 T) s
  have hd : ∀ s ∈ Ico 0 T, ∀ z, HasDerivWithinAt (fun r => u r z) (u' s z) (Ico 0 T) s ∧
      HasDerivWithinAt (fun r => F (c z) r (c z z)) (u' s z) (Ico 0 T) s := fun s hs z => by
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
    have hz := mem_chart_source (EuclideanSpace ℝ (Fin n)) z
    have h1 := (Coord.differentiableWithinAt_time (F := F (c z)) (hF _ he) hs
      ((c z).map_source hz)).congr (fun r hr => hu _ he r hr z hz) (hu _ he s hs z hz)
    refine ⟨h1.hasDerivWithinAt, h1.hasDerivWithinAt.congr
      (fun r hr => (hu _ he r hr z hz).symm) (hu _ he s hs z hz).symm⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have key := MaximumPrinciple.le_of_nonneg (u := fun s z => A + C * s - u s z)
    (u' := fun s z => C - u' s z) (a := 0) (b := t) (m := 0) ?_ ?_ ?_ (fun z => by simpa using h0 z)
    (right_mem_Icc.2 ht.1) x
  · linarith
  · have hc := (continuousOn_of_chart (I := Ico 0 T) (fun e he => (hF e he).continuousOn) hu).mono
      (prod_mono hsub subset_rfl)
    exact ((continuous_const.add (continuous_const.mul continuous_fst)).continuousOn).sub hc
  · intro s hs z
    have h1 : HasDerivWithinAt (fun r => A + C * r) C (Icc 0 s) s := by
      simpa using (((hasDerivAt_id s).const_mul C).const_add A).hasDerivWithinAt
    exact h1.sub ((hd s (hsub ⟨hs.1.le, hs.2⟩) z).1.mono
      fun r hr => ⟨hr.1, (hr.2.trans hs.2).trans_lt ht.2⟩)
  · intro s hs z hz
    have hs' : s ∈ Ico 0 T := hsub ⟨hs.1.le, hs.2⟩
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
    have hzs := mem_chart_source (EuclideanSpace ℝ (Fin n)) z
    obtain ⟨h1, h2⟩ := pd_eq_zero_and_lap_nonpos_of_isMax (g s) he hzs (v := u s) (f := F (c z) s)
      ((Coord.contDiffOn_slice (F := F (c z)) (hF _ he) hs').of_le (WithTop.coe_le_coe.2 le_top))
      (hu _ he s hs') (fun w => by linarith [hz w])
    linarith [hmax _ he s ⟨hs.1, hs'.2⟩ _ ((c z).map_source hzs) _ (hd s hs' z).2 h1 h2]

end Global

/-- The scalar curvature of a Ricci flow is continuous in time and point together. -/
theorem IsRicciFlowOn.continuousOn_scal (hg : IsRicciFlowOn g I) :
    ContinuousOn (fun p : ℝ × M => Global.scal (g p.1) p.2) (I ×ˢ univ) :=
  Global.continuousOn_of_chart (u := fun s => Global.scal (g s))
    (F := fun e s => Coord.scal (chartMetric (g s).inner e))
    (fun _ he => (hg.isMetricFamilyOn_chart he).contDiffOn_scal.continuousOn)
    fun _ he _ _ _ hz => Global.scal_eq _ he hz

/-- `|Ric - (R/n) g|²` of a Ricci flow is continuous in time and point together. -/
theorem IsRicciFlowOn.continuousOn_tfSq (hg : IsRicciFlowOn g I) :
    ContinuousOn (fun p : ℝ × M => Global.tfSq (g p.1) p.2) (I ×ˢ univ) :=
  Global.continuousOn_of_chart (u := fun s => Global.tfSq (g s))
    (F := fun e s => Coord.tfSq (chartMetric (g s).inner e))
    (fun _ he => (hg.isMetricFamilyOn_chart he).contDiffOn_tfSq.continuousOn)
    fun _ he _ _ _ hz => Global.tfSq_eq _ he hz

/-- `|∇^k Rm|²` of a Ricci flow is continuous in time and point together. -/
theorem IsRicciFlowOn.continuousOn_derivSq (hg : IsRicciFlowOn g I) (k : ℕ) :
    ContinuousOn (fun p : ℝ × M => Global.derivSq (g p.1) k p.2) (I ×ˢ univ) :=
  Global.continuousOn_of_chart (u := fun s => Global.derivSq (g s) k)
    (F := fun e s => Coord.derivSq (chartMetric (g s).inner e) k)
    (fun _ he => ((hg.isMetricFamilyOn_chart he).contDiffOn_derivSq k).continuousOn)
    fun _ he _ _ _ hz => Global.derivSq_eq _ he hz k

/-- The time derivative of `|Ric - (R/n) g|²` may be computed in any chart of the atlas. -/
theorem IsRicciFlowOn.hasDerivWithinAt_tfSq (ht : t ∈ I)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) {d : ℝ}
    (hd : HasDerivWithinAt (fun s => Coord.tfSq (chartMetric (g s).inner e) (e x)) d I t) :
    HasDerivWithinAt (fun s => Global.tfSq (g s) x) d I t :=
  hd.congr_of_mem (fun s _ => Global.tfSq_eq (g s) he hx) ht

/-- The time derivative of `|∇^k Rm|²` may be computed in any chart of the atlas. -/
theorem IsRicciFlowOn.hasDerivWithinAt_derivSq (ht : t ∈ I)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) {k : ℕ} {d : ℝ}
    (hd : HasDerivWithinAt (fun s => Coord.derivSq (chartMetric (g s).inner e) k (e x)) d I t) :
    HasDerivWithinAt (fun s => Global.derivSq (g s) k x) d I t :=
  hd.congr_of_mem (fun s _ => Global.derivSq_eq (g s) he hx k) ht

end Riemannian
