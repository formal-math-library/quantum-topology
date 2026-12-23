/-
Ricci flow of metrics of constant curvature.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Riemannian.RicciFlow

/-!
# Ricci flow of metrics of constant curvature

* `Riemannian.homotheticFlow g κ`: the family `(1 - 2 (n - 1) κ t) g`, with
  `Riemannian.isRicciFlowOn_homotheticFlow` and `Riemannian.isMaximalRicciFlow_homotheticFlow`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}

/-- The homothetic family `(1 - 2 (n - 1) κ t) g`, at the times where the factor is positive. -/
noncomputable def homotheticFlow
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (κ t : ℝ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) :=
  scaleMetric g (1 - 2 * (n - 1) * κ * t)

/-- The homothetic family of a metric of constant curvature `κ` is a Ricci flow wherever the
factor is positive. -/
theorem isRicciFlowOn_homotheticFlow (h : HasConstantCurvature g κ) {I : Set ℝ}
    (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hpos : ∀ t ∈ I, 0 < 1 - 2 * ((n : ℝ) - 1) * κ * t) :
    IsRicciFlowOn (homotheticFlow g κ) I where
  ordConnected := hI
  nontrivial := hI'
  contDiffOn_chartMetric e he := by
    have hs : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        (1 - 2 * ((n : ℝ) - 1) * κ * p.1) • chartMetric g.inner e p.2) (I ×ˢ e.target) :=
      ContDiffOn.smul
        (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn
        ((contDiffOn_chartMetric g he).comp contDiff_snd.contDiffOn fun p hp => hp.2)
    exact hs.congr fun p hp => chartMetric_scaleMetric (hpos _ hp.1) e p.2
  derivWithin_inner t ht x v w := by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_of_ordConnected hI hI' ht)
    have hd : HasDerivWithinAt (fun s => (1 - 2 * ((n : ℝ) - 1) * κ * s) * g.inner x v w)
        (-(2 * ((n : ℝ) - 1) * κ * 1) * g.inner x v w) I t :=
      ((((hasDerivAt_id t).const_mul (2 * ((n : ℝ) - 1) * κ)).const_sub 1).mul_const
        (g.inner x v w)).hasDerivWithinAt
    refine (hd.congr (fun s hs => scaleMetric_inner (hpos s hs) x v w)
      (scaleMetric_inner (hpos t ht) x v w)).congr_deriv ?_
    rw [homotheticFlow, (h.scaleMetric (hpos t ht)).ricciTensor_eq,
      scaleMetric_inner (hpos t ht)]
    field_simp [(hpos t ht).ne']

/-- A round metric shrinks to a point: its homothetic flow is maximal. -/
theorem isMaximalRicciFlow_homotheticFlow [Nonempty M] (h : HasConstantCurvature g κ) (hn : 2 ≤ n)
    (hκ : 0 < κ) :
    IsMaximalRicciFlow (homotheticFlow g κ) (1 / (2 * (n - 1) * κ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < 2 * ((n : ℝ) - 1) * κ := mul_pos (by linarith) hκ
  set a := 2 * ((n : ℝ) - 1) * κ with ha'
  have hpos : ∀ t ∈ Ico 0 (1 / a), 0 < 1 - a * t := fun t ht => by
    have := (lt_div_iff₀ ha).1 ht.2
    linarith
  refine ⟨isRicciFlowOn_homotheticFlow h ordConnected_Ico ?_ hpos, fun T' hT' g' hg' => ?_⟩
  · exact ⟨0, ⟨le_rfl, one_div_pos.2 ha⟩, 1 / a / 2,
      ⟨by positivity, half_lt_self (one_div_pos.2 ha)⟩, by positivity⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x⟩ := ‹Nonempty M›
  let v : TangentSpace (𝓡 n) x := (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
  have hv : v ≠ 0 := fun hv0 => by
    have h0 : EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) = 0 := hv0
    simpa using congrArg norm h0
  set T := 1 / a with hT
  have hT0 : 0 < T := one_div_pos.2 ha
  have hc : Tendsto (fun s => (g' s).inner x v v) (𝓝[<] T) (𝓝 ((g' T).inner x v v)) := by
    have hTm : T ∈ Ico 0 T' := ⟨hT0.le, hT'⟩
    refine ((hg'.hasDerivWithinAt_inner T hTm x v v).continuousWithinAt).mono_left ?_
    refine le_inf inf_le_left (le_principal_iff.2 ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT hT0) fun s hs => ⟨hs.1.le, hs.2.trans hT'⟩
  have hc' : Tendsto (fun s => (g' s).inner x v v) (𝓝[<] T) (𝓝 0) := by
    have hlim : Tendsto (fun s => (1 - a * s) * g.inner x v v) (𝓝[<] T) (𝓝 0) := by
      have hcont : Continuous fun s => (1 - a * s) * g.inner x v v := by fun_prop
      refine (hcont.tendsto' T 0 ?_).mono_left inf_le_left
      rw [hT, mul_one_div_cancel ha.ne', sub_self, zero_mul]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT0] with s hs
    rw [hcon s ⟨hs.1.le, hs.2⟩, homotheticFlow, scaleMetric_inner (hpos s ⟨hs.1.le, hs.2⟩)]
  exact ((g' T).pos x v hv).ne' (tendsto_nhds_unique hc hc')

end Riemannian
