/-
The exact conditions for components of positive curvature.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.RoundComponent
import Canon.Lemmas.Links3.Proofs.RicciFlow.ThickThin
import Canon.Lemmas.Links3.RicciFlow.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureBounds

/-!
# Components of positive curvature

For a compact component of a three-manifold we say for which metrics it is a `C`-component for some
`C`, and for which it is a component of positive curvature in the sense of the arguments about Ricci
flow. The first holds if the *sectional* curvature is positive and the component is a sphere or a
projective space, the second if the *Ricci* curvature is positive. So the arguments use less than
`Published3.RicciFlow.IsPositiveComponentPoint` asks.

* `Published3.Links.PositiveComponent.eventually_isPositiveComponentPoint`,
  `Published3.Links.PositiveComponent.exists_isPositiveComponentPoint_iff`: `C`-components.
* `Published3.Links.PositiveComponent.exists_surgery_isPositiveComponentPoint_iff`: components of
  positive curvature of the arguments.
-/

open Bundle Filter Set
open Riemannian (IsMetricOn sectionalCurvature metricJet2 jetCurvatureForm ricciTensor
  isContinuousRiemannianBundle)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Published3.RicciFlow (component IsPositiveComponentPoint)
open Published3.Riemannian (SectionalCurvatureIn scalarCurvatureAt diameter distanceIn)
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 5

noncomputable section

namespace Published3.Links.PositiveComponent

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- Where the sectional curvatures at a point are positive, they are bounded below by a positive
number near this point. -/
theorem exists_eventually_lt_sectionalCurvature (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g y u v) :
    ∃ k > 0, ∀ᶠ z in 𝓝 y, ∀ u v, LinearIndependent ℝ ![u, v] → k < sectionalCurvature g z u v := by
  have he : IsMetricOn (fun _ : E => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) univ :=
    { isOpen := isOpen_univ
      contDiffOn := contDiffOn_const
      symm := fun _ u v => real_inner_comm v u
      pos := fun _ _ u hu => real_inner_self_pos.2 hu }
  have hev : ∀ᶠ p : E × ℝ in 𝓝 (y, 0), ∀ q ∈ {q : E × E | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧
      inner ℝ q.1 q.2 = (0 : ℝ)}, 0 < jetCurvatureForm (metricJet2 g p.1) q.1 q.2 -
        p.2 * (g p.1 q.1 q.1 * g p.1 q.2 q.2 - g p.1 q.1 q.2 ^ 2) := by
    refine _root_.Riemannian.isCompact_orthonormalPairs.eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hgy := hg.contDiffOn.continuousOn.continuousAt (hg.isOpen.mem_nhds hy)
    have hJ := (_root_.Riemannian.continuousOn_metricJet2 hg).continuousAt (hg.isOpen.mem_nhds hy)
    have h0 : ContinuousAt (fun p : (E × ℝ) × E × E => p.1.1) ((y, 0), q) := by fun_prop
    have h1 : ContinuousAt (fun p : (E × ℝ) × E × E => g p.1.1) ((y, 0), q) :=
      ContinuousAt.comp (x := ((y, (0 : ℝ)), q)) hgy h0
    have h1' : ContinuousAt (fun p : (E × ℝ) × E × E => metricJet2 g p.1.1) ((y, 0), q) :=
      ContinuousAt.comp (g := metricJet2 g) (x := ((y, (0 : ℝ)), q)) hJ h0
    have h2 : ContinuousAt (fun p : (E × ℝ) × E × E =>
        jetCurvatureForm (metricJet2 g p.1.1) p.2.1 p.2.2) ((y, 0), q) :=
      ContinuousAt.comp (x := ((y, (0 : ℝ)), q)) (f := fun p : (E × ℝ) × E × E =>
          (metricJet2 g p.1.1, p.2))
        (_root_.Riemannian.continuousAt_jetCurvatureForm (hg.isInvertible hy))
        (h1'.prodMk continuousAt_snd)
    have h3 : ContinuousAt (fun p : (E × ℝ) × E × E =>
        jetCurvatureForm (metricJet2 g p.1.1) p.2.1 p.2.2 -
          p.1.2 * (g p.1.1 p.2.1 p.2.1 * g p.1.1 p.2.2 p.2.2 - g p.1.1 p.2.1 p.2.2 ^ 2))
        ((y, 0), q) := by
      fun_prop
    refine h3.eventually (eventually_gt_nhds ?_)
    beta_reduce
    rw [zero_mul, sub_zero, ← hg.apply_curvature_eq_jet hy]
    exact hg.apply_curvature_pos hy hq.1 hq.2.1 hq.2.2 h
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨P, hP, R, hR, H⟩ := hev
  obtain ⟨k, hk, hk0⟩ := ((hR.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨k, hk0, ?_⟩
  filter_upwards [hP, hg.isOpen.mem_nhds hy] with z hz hzU u v huv
  obtain ⟨p, q, hp, hq, hpq, hsame⟩ := he.exists_orthonormal_pair (mem_univ z) huv
  have hnorm {w : E} (hw : inner ℝ w w = (1 : ℝ)) : ‖w‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hw, Real.sqrt_one]
  have hli : LinearIndependent ℝ ![p, q] := Orthonormal.linearIndependent (by
    rw [orthonormal_vecCons_iff, orthonormal_vecCons_iff]
    exact ⟨hnorm hp, fun i => by fin_cases i; exact hpq, hnorm hq, fun i => i.elim0,
      .of_isEmpty _⟩)
  have h1 := H hz hk (p, q) ⟨hnorm hp, hnorm hq, hpq⟩
  rw [← hsame g U hg hzU, sectionalCurvature, hg.apply_curvature_swap hzU, neg_neg,
    lt_div_iff₀ (_root_.Riemannian.gram_pos (g z) (hg.symm z) (hg.pos z hzU) hli),
    hg.apply_curvature_eq_jet hzU]
  exact sub_pos.1 h1

end Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x y z : M} {K : Set M}

/-- The sectional curvatures at a point are the same in all charts. -/
private theorem sectionalCurvature_mem {S : Set ℝ}
    {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin 3)) M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] →
      sectionalCurvature (chartMetric g.inner e) (e x) u v ∈ S) {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric g.inner e') (e' x) u v ∈ S := by
  have hex := e.map_source hx
  have hl : e.symm (e x) = x := e.left_inv hx
  have hp := _root_.Riemannian.pullsBackNear_chartMetric g he he' hex (by rwa [hl])
  have hm := _root_.Riemannian.isMetricOn_chartMetric g he
  have h0 : (e' ∘ e.symm) (e x) = e' x := congrArg e' hl
  obtain ⟨u', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hex hp u
  obtain ⟨v', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hex hp v
  rw [← h0, _root_.Riemannian.sectionalCurvature_pullback hm
    (_root_.Riemannian.isMetricOn_chartMetric g he') hex (h0 ▸ e'.map_source hx')
    ((_root_.Riemannian.contDiffAt_transition he he' hex (by rwa [hl])).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- Positive sectional curvature on a compact set is bounded below by a positive number. -/
theorem exists_sectionalCurvatureIn_Ioi (hK : IsCompact K) (h : SectionalCurvatureIn g K (Ioi 0)) :
    ∃ k > 0, SectionalCurvatureIn g K (Ioi k) := by
  refine hK.induction_on (p := fun s => ∃ k > 0, SectionalCurvatureIn g s (Ioi k))
    ⟨1, one_pos, fun _ h => h.elim⟩
    (fun s t hst ⟨k, hk, ht⟩ => ⟨k, hk, fun x hx => ht x (hst hx)⟩)
    (fun s t ⟨k, hk, hs⟩ ⟨l, hl, ht⟩ => ⟨min k l, lt_min hk hl, fun x hx u v huv => hx.elim
      (fun hx => Ioi_subset_Ioi (min_le_left k l) (hs x hx u v huv))
      fun hx => Ioi_subset_Ioi (min_le_right k l) (ht x hx u v huv)⟩) fun x hx => ?_
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨k, hk, hev⟩ := exists_eventually_lt_sectionalCurvature
    (_root_.Riemannian.isMetricOn_chartMetric g he) ((chartAt _ x).map_source hs) (h x hx)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem ((chartAt _ x).open_source.mem_nhds hs)
    (((chartAt _ x).continuousAt hs).eventually hev)), k, hk, fun z hz u v huv => ?_⟩
  exact sectionalCurvature_mem he (chart_mem_atlas _ z) hz.1 (mem_chart_source _ z) hz.2 huv

/-- Within a component the distances of the component are those of the manifold. -/
theorem distanceIn_component (hy : y ∈ component x) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    distanceIn g (component x) y z = Manifold.riemannianEDist (𝓡 3) y z := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm (le_of_forall_gt fun r hr => ?_) (le_iInf fun γ => le_iInf fun h =>
    le_iInf fun _ => le_iInf fun hγ =>
      Manifold.riemannianEDist_le_pathELength hγ h.1 h.2 zero_le_one)
  obtain ⟨γ, h0, h1, hγ, hr⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  refine (iInf₂_le_of_le γ ⟨h0, h1⟩ (iInf₂_le_of_le (fun t ht => ?_) hγ le_rfl)).trans_lt hr
  have hc := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ.continuousOn
  have := hc.subset_connectedComponent (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem γ ht)
  rwa [h0, ← connectedComponent_eq hy] at this

/-- A compact component has a finite diameter. -/
theorem exists_riemannianEDist_le [T2Space M] (hK : IsCompact (component x : Set M)) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∃ D : ℝ, ∀ y ∈ component x, ∀ z ∈ component x,
      Manifold.riemannianEDist (𝓡 3) y z ≤ ENNReal.ofReal D := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨w, hw, hmax⟩ := (hK.prod hK).exists_isMaxOn ⟨(x, x), mem_connectedComponent,
    mem_connectedComponent⟩ (continuous_fst.edist continuous_snd).continuousOn
  have hne : edist w.1 w.2 ≠ ⊤ :=
    (RoundComponent.riemannianEDist_ne_top_iff g).2 (connectedComponent_eq hw.1 ▸ hw.2)
  refine ⟨(edist w.1 w.2).toReal, fun y hy z hz => ?_⟩
  rw [ENNReal.ofReal_toReal hne]
  exact hmax (a := (y, z)) ⟨hy, hz⟩

/-- A component has a positive diameter. -/
theorem exists_riemannianEDist_pos [T2Space M] (x : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∃ y ∈ component x, 0 < Manifold.riemannianEDist (𝓡 3) x y := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) M
  by_contra! h
  have h1 : (component x : Set M) = {x} := eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent,
    fun y hy => ((EMetric.inseparable_iff.2 (nonpos_iff_eq_zero.1 (h y hy))).eq).symm⟩
  have h2 := (chartAt (EuclideanSpace ℝ (Fin 3)) x).isOpen_image_of_subset_source
    (h1 ▸ (component x).isOpen) (singleton_subset_iff.2 (mem_chart_source _ x))
  rw [image_singleton] at h2
  exact not_isOpen_singleton _ h2

/-- A component of positive sectional curvature that is a sphere or a projective space is a
`C`-component for all large `C`. -/
theorem eventually_isPositiveComponentPoint [T2Space M]
    (ht : Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3))
    (h : SectionalCurvatureIn g (component x) (Ioi 0)) :
    ∀ᶠ C in atTop, IsPositiveComponentPoint g C x := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hx : x ∈ component x := mem_connectedComponent
  have hK : IsCompact (component x : Set M) := isCompact_iff_compactSpace.2 <| ht.elim
    (fun ⟨Φ⟩ => Φ.toHomeomorph.symm.compactSpace) fun ⟨Φ⟩ => Φ.toHomeomorph.symm.compactSpace
  obtain ⟨k, hk, hk'⟩ := exists_sectionalCurvatureIn_Ioi hK h
  obtain ⟨S, hS⟩ := hK.bddAbove_image
    (_root_.Riemannian.Global.contMDiff_scal g).continuous.continuousOn
  obtain ⟨D, hD⟩ := exists_riemannianEDist_le (g := g) hK
  obtain ⟨y₀, hy₀, hp⟩ := exists_riemannianEDist_pos (g := g) x
  have hR {y} (hy : y ∈ component x) : 6 * k < scalarCurvatureAt g y ∧ scalarCurvatureAt g y ≤ S :=
    ⟨RicciFlow.lt_scalarCurvatureAt hk' hy,
      RicciFlow.scal_eq_scalarCurvatureAt g y ▸ hS (mem_image_of_mem _ hy)⟩
  have hS0 : 0 < S := by linarith [hR hx]
  have h1 : ∀ᶠ C : ℝ in atTop, C⁻¹ * S < k := by
    refine (tendsto_inv_atTop_zero.mul_const S).eventually_lt_const ?_
    rwa [zero_mul]
  have h2 : ∀ᶠ C : ℝ in atTop, ENNReal.ofReal (C⁻¹ / √(6 * k)) <
      Manifold.riemannianEDist (𝓡 3) x y₀ := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_inv_atTop_zero.div_const √(6 * k))).eventually_lt_const ?_
    rwa [zero_div, ENNReal.ofReal_zero]
  filter_upwards [h1, h2, eventually_gt_atTop 0, eventually_gt_atTop (|D| * √S)] with C h1 h2 hC h3
  refine ⟨ht, h, fun z hz u v huv => ?_, ?_, ?_⟩
  · exact ((mul_le_mul_of_nonneg_left (csSup_le (Nonempty.image _ ⟨x, hx⟩)
      (forall_mem_image.2 fun y hy => (hR hy).2)) (inv_pos.2 hC).le).trans_lt h1).trans
      (hk' z hz u v huv)
  · refine ((iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_).trans_lt h2).trans_le ?_
    · gcongr
      exact (hR hy).1.le
    · rw [← distanceIn_component hx]
      exact le_iSup₂_of_le x hx (le_iSup₂_of_le (f := fun y _ => distanceIn g _ x y) y₀ hy₀ le_rfl)
  · refine ((iSup₂_le fun z hz => iSup₂_le fun w hw => ?_ : _ ≤ ENNReal.ofReal D).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos hC (Real.sqrt_pos.2 hS0))).2 ?_)).trans_le
      (le_iInf₂ fun y hy => ENNReal.ofReal_le_ofReal ?_)
    · rw [distanceIn_component hz]
      exact hD z hz w hw
    · rw [lt_div_iff₀ (Real.sqrt_pos.2 hS0)]
      refine lt_of_le_of_lt ?_ h3
      gcongr
      exact le_abs_self D
    · gcongr
      · exact Real.sqrt_pos.2 (by linarith [hR hy])
      · exact (hR hy).2

/-- **The exact condition for `C`-components**: a component is a `C`-component for some `C` if it is
a sphere or a projective space and its sectional curvatures are positive. -/
theorem exists_isPositiveComponentPoint_iff [T2Space M] :
    (∃ C, IsPositiveComponentPoint g C x) ↔
      (Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
        Nonempty (component x ≃ₘ⟮𝓡 3, 𝓡 3⟯ FinRealProjectiveSpace 3)) ∧
      SectionalCurvatureIn g (component x) (Ioi 0) :=
  ⟨fun ⟨_, h⟩ => ⟨h.diffeomorphic, h.curvature_pos⟩,
    fun ⟨ht, h⟩ => (eventually_isPositiveComponentPoint ht h).exists⟩

/-- Positive Ricci curvature at a point gives positive scalar curvature. -/
private theorem scal_pos (h : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → 0 < ricciTensor g x v v) :
    0 < _root_.Riemannian.Global.scal g x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hm := _root_.Riemannian.isMetricOn_chartMetric g he
  have hy := (chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source (mem_chart_source _ x)
  obtain ⟨e, hb⟩ := Riemannian.CovariantTensor.exists_orthonormal (hm.symm _) (hm.pos _ hy)
  rw [_root_.Riemannian.Global.scal_eq g he (mem_chart_source _ x), hm.scal_eq_sum hy e
    fun i j hij => by rw [hb, if_neg hij]]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [hb, if_pos rfl, div_one]
  exact h (e i) (e.ne_zero i)

/-- **The exact condition for components of positive curvature of the arguments**, if the component
is compact: the Ricci curvature is positive. -/
theorem exists_surgery_isPositiveComponentPoint_iff [T2Space M]
    (hK : IsCompact (component x : Set M)) :
    (∃ C, _root_.Riemannian.Surgery.IsPositiveComponentPoint g C x) ↔
      ∀ z ∈ component x, ∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor g z v v := by
  refine ⟨fun ⟨C, h⟩ z hz => (h z hz).1, fun h => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hx : x ∈ component x := mem_connectedComponent
  obtain ⟨D, hD⟩ := exists_riemannianEDist_le (g := g) hK
  have hs := (_root_.Riemannian.Global.contMDiff_scal g).continuous
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hs.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hs.continuousOn
  have hR {z} (hz : z ∈ component x) := scal_pos (h z hz)
  have h0 := hR hx
  set R := _root_.Riemannian.Global.scal g
  -- the constant
  have hC : ∀ᶠ C : ℝ in atTop, R b ≤ C * R a ∧ |D| * √(R x) < C ∧ 0 < C := by
    filter_upwards [eventually_ge_atTop (R b / R a), eventually_gt_atTop (|D| * √(R x)),
      eventually_gt_atTop 0] with C h1 h2 h3
    exact ⟨(div_le_iff₀ (hR ha)).1 h1, h2, h3⟩
  obtain ⟨C, h1, h2, h3⟩ := hC.exists
  have hle {y z} (hy : y ∈ component x) (hz : z ∈ component x) : R y ≤ C * R z :=
    (hmax hy).trans (h1.trans (mul_le_mul_of_nonneg_left (hmin hz) h3.le))
  refine ⟨C, fun z hz => ⟨h z hz, hle hx hz, hle hz hx, (hD x hx z hz).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (div_pos h3 (Real.sqrt_pos.2 h0))).2 ?_)⟩⟩
  rw [lt_div_iff₀ (Real.sqrt_pos.2 h0)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.sqrt_nonneg _)).trans_lt h2

end Published3.Links.PositiveComponent
