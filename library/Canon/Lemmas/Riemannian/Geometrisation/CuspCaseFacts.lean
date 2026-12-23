/-
Facts for the case of a cusped limit.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CoreSideMetric
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# Facts for the case of a cusped limit

* `Hyperbolic.scal_eq_neg_six`: a developed hyperbolic metric has scalar curvature `-6`.
* `Hyperbolic.CompleteStructure.CuspChart.mem_of_near_side`: a closed set that is, near the torus
  of height `2`, the side of greater height, contains the band of heights up to `4`.
-/

open Bundle Metric Set Topology MeasureTheory Riemannian Hyperbolic
open scoped Manifold ContDiff ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {S : CompleteStructure X}
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- A metric developed by the projection of a structure has scalar curvature `-6`. -/
theorem scal_eq_neg_six
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (x : X) : Global.scal gH x = -6 := by
  obtain ⟨P, rfl⟩ := S.proj_surj x
  set y := UpperHalfSpace.horo P
  set φ : E3 → X := fun y => S.proj (UpperHalfSpace.horo.symm y) with hφ
  have hy : φ y = S.proj P := by
    show S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo P)) = S.proj P
    rw [Homeomorph.symm_apply_apply]
  set e := chartAt E3 (φ y)
  have he : e ∈ atlas E3 X := chart_mem_atlas E3 (φ y)
  have hed : ∀ p ∈ e.source, ContMDiffAt (𝓡 3) (𝓡 3) ∞ e p := fun p hp' =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hp'
  have hpull : PullsBackNear (warpedMetric Real.exp Real.exp) (chartMetric gH.inner e)
      (e ∘ φ) y := by
    filter_upwards [(hp y).continuousAt (e.open_source.mem_nhds (mem_chart_source E3 (φ y)))]
      with z hz a b
    have hd : fderiv ℝ (e ∘ φ) z =
        (mfderiv (𝓡 3) (𝓡 3) e (φ z)).comp (mfderiv (𝓡 3) (𝓡 3) φ z) := by
      rw [← mfderiv_eq_fderiv,
        mfderiv_comp z ((hed _ hz).mdifferentiableAt (by simp))
          ((hp z).mdifferentiableAt (by simp))]
    rw [hd]
    exact (hg z a b).symm.trans (chartMetric_form_mfderiv gH.inner he hz _ _).symm
  have hm : IsMetricOn (warpedMetric Real.exp Real.exp) univ :=
    ⟨isOpen_univ, contDiff_warpedMetric_exp.contDiffOn,
      fun z v w => warpedMetric_comm Real.exp Real.exp z v w, fun z _ v hv =>
        warpedMetric_self_pos (f := Real.exp) (h := Real.exp) (y := z) (Real.exp_ne_zero _)
          (Real.exp_ne_zero _) hv⟩
  have h := Coord.scal_pullback hm (isMetricOn_chartMetric gH he) (mem_univ y)
    (e.map_source (mem_chart_source E3 (φ y)))
    ((contMDiffAt_iff_contDiffAt.1 ((hed _ (mem_chart_source E3 (φ y))).comp y (hp y))).of_le
      (WithTop.coe_le_coe.2 le_top)) hpull
  rw [← hy, Global.scal_eq gH he (mem_chart_source E3 (φ y))]
  refine h.symm.trans ?_
  simpa only [one_mul] using
    Coord.scal_warpedMetric_of_forall_mul_exp (A := 1) (B := 1) one_ne_zero one_ne_zero y

omit [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X] in
/-- A closed set whose frontier lies in the torus of height `2` and that is the higher side near
it contains the band of heights from `2` to `4`. -/
theorem CompleteStructure.CuspChart.mem_of_near_side (C : S.CuspChart) {M : Type*}
    [TopologicalSpace M] {F : X → M} {W : Set X} (hFc : ContinuousOn F W) (hFi : InjOn F W)
    (hband : C.E '' {q | (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4} ⊆ W)
    {V : Set M} (hfr : frontier V ⊆ F '' C.midTorus) {δ : ℝ} (hδ : 0 < δ)
    (hnear : ∀ q : Circle × Circle × Ici (1 : ℝ), 2 ≤ (q.2.2 : ℝ) → (q.2.2 : ℝ) - 2 < δ →
      F (C.E q) ∈ V)
    (q : Circle × Circle × Ici (1 : ℝ)) (hq : (q.2.2 : ℝ) ∈ Icc (2 : ℝ) 4) :
    F (C.E q) ∈ V := by
  rcases hq.1.eq_or_lt with h2 | h2
  · exact hnear q hq.1 (by linarith)
  let γ : ℝ → Circle × Circle × Ici (1 : ℝ) := fun t =>
    (q.1, q.2.1, ⟨max 1 t, le_max_left 1 t⟩)
  have hγ : ∀ t : ℝ, 1 ≤ t → ((γ t).2.2 : ℝ) = t := fun t ht => by
    show max 1 t = t
    exact max_eq_right ht
  have hγW : ∀ t ∈ Ioc (2 : ℝ) 4, C.E (γ t) ∈ W := fun t ht =>
    hband ⟨γ t, (by rw [mem_ofPred, hγ t (by linarith [ht.1])]; exact ⟨ht.1.le, ht.2⟩), rfl⟩
  let I : Set M := (fun t => F (C.E (γ t))) '' Ioc (2 : ℝ) 4
  have hI : IsPreconnected I := isPreconnected_Ioc.image _
    (hFc.comp (C.isClosedEmbedding.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        ((continuous_const.max continuous_id).subtype_mk _)))).continuousOn hγW)
  have hIfr : ∀ p ∈ I, p ∉ frontier V := by
    rintro _ ⟨t, ht, rfl⟩ hp'
    obtain ⟨_, ⟨q', hq', rfl⟩, he⟩ := hfr hp'
    have hq'2 : (q'.2.2 : ℝ) = 2 := hq'
    have h := C.isClosedEmbedding.injective (hFi (hband ⟨q', (show (q'.2.2 : ℝ) ∈ Icc (2 : ℝ) 4 by
      rw [hq'2]; norm_num), rfl⟩) (hγW t ht) he)
    rw [h, hγ t (by linarith [ht.1])] at hq'2
    exact ht.1.ne' hq'2
  set t₀ := 2 + min (δ / 2) 1 with ht₀def
  have ht₀ : t₀ ∈ Ioc (2 : ℝ) 4 :=
    ⟨by linarith [lt_min (half_pos hδ) one_pos], by linarith [min_le_right (δ / 2) 1]⟩
  have hmem : F (C.E (γ t₀)) ∈ V := hnear _ (by rw [hγ t₀ (by linarith [ht₀.1])]; exact ht₀.1.le)
    (by rw [hγ t₀ (by linarith [ht₀.1])]; linarith [min_le_left (δ / 2) 1])
  have hsub : I ⊆ interior V := hI.subset_of_closure_inter_subset isOpen_interior
    ⟨_, ⟨t₀, ht₀, rfl⟩, by_contra fun h => hIfr _ ⟨t₀, ht₀, rfl⟩ ⟨subset_closure hmem, h⟩⟩
    fun p hp' => by_contra fun h =>
      hIfr p hp'.2 ⟨closure_mono interior_subset hp'.1, h⟩
  have hqγ : γ (q.2.2 : ℝ) = q :=
    Prod.ext rfl (Prod.ext rfl (Subtype.ext (hγ _ (by linarith [hq.1]))))
  exact interior_subset (hsub ⟨q.2.2, ⟨h2, hq.2⟩, congrArg (fun r => F (C.E r)) hqγ⟩)

end Hyperbolic
