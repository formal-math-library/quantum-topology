/-
Balls of a Riemannian metric that lie in one chart.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.ChartMetric

/-!
# Balls in a chart

The length of a path in a chart is at least the variation of a function on the coordinates whose
derivative is at most the norm of the metric. So a function with compact level sets keeps short
paths in the chart.

* `Riemannian.riemannianEDist_symm_le_of_speed`: curves in coordinates bound distances.
* `Riemannian.ofReal_abs_sub_le_pathELength_of_chart`: functions on the coordinates bound lengths.
* `Riemannian.ball_subset_source`: short paths stay in a chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)

include he in
/-- A curve in coordinates with speed at most `b` for unit time bounds the distance of its ends by
`b`. -/
theorem riemannianEDist_symm_le_of_speed {η η' : ℝ → E} {b : ℝ} (hb : 0 ≤ b)
    (hη : ContDiff ℝ 1 η) (hη' : ∀ t, HasDerivAt η (η' t) t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ e.target)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, chartMetric g.inner e (η t) (η' t) (η' t) ≤ b ^ 2) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm (η 0)) (e.symm (η 1)) ≤ ENNReal.ofReal b := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (η t) := fun t ht =>
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (hmem t ht))).of_le (by simp)
  have hηm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η := hη.contMDiff
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ η) (Icc 0 1) := fun t ht =>
    ((hφ t ht).comp t (hηm t)).contMDiffWithinAt
  refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => ENNReal.ofReal b)
    fun t ht => ?_).trans (by simp)
  have hts := Ioo_subset_Icc_self ht
  have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ η) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (η t) (η' t) := by
    rw [mfderiv_comp t ((hφ t hts).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_iff_differentiableAt.2 (hη' t).differentiableAt)]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t (1 : ℝ) = η' t := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv.trans (hη' t).deriv
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (η t)) h1
  rw [enorm_tangentSpace_eq g]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).2 ⟨hb, ?_⟩)
  exact (congrArg (fun v : TangentSpace 𝓘(ℝ, E) (e.symm (η t)) => g.inner _ v v) hm).trans_le
    (hspeed t hts)

include he in
/-- The values of a function on coordinates whose derivative is at most the norm of the metric
differ at the ends of a path by at most its length. -/
theorem ofReal_abs_sub_le_pathELength_of_chart {h : E → ℝ} (hh : ContDiffOn ℝ 1 h e.target)
    (hle : ∀ y ∈ e.target, ∀ v, fderiv ℝ h y v ^ 2 ≤ chartMetric g.inner e y v v) {γ : ℝ → M}
    {T : ℝ} (hT : 0 ≤ T) (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 T))
    (hmem : MapsTo γ (Icc 0 T) e.source) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ENNReal.ofReal |h (e (γ T)) - h (e (γ 0))| ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 T := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rcases hT.eq_or_lt with rfl | hT
  · simp
  set u : ℝ → E := fun t => e (γ t)
  have hu : ContDiffOn ℝ 1 u (Icc 0 T) := contMDiffOn_iff_contDiffOn.1
    (((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp)).comp hγ hmem)
  have hut : MapsTo u (Icc 0 T) e.target := fun t ht => e.map_source (hmem ht)
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc (f := fun t => h (u t))
    (hh.comp hu hut) hT.le).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hU : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  set u' := derivWithin u (Icc 0 T) t with hu'def
  have hd : derivWithin (fun t => h (u t)) (Icc 0 T) t = fderiv ℝ h (u t) u' :=
    (((hh.contDiffAt (e.open_target.mem_nhds (hut ht))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t
        ((hu t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt).derivWithin hU
  have hm : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 T) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (u t) u' := by
    have hc : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 T) t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (u t)).comp
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (Icc 0 T) t) := by
      rw [← mfderiv_comp_mfderivWithin t (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (hut ht))).mdifferentiableAt (by simp))
        ((contMDiffOn_iff_contDiffOn.2 hu t ht).mdifferentiableWithinAt one_ne_zero)
        hU.uniqueMDiffWithinAt]
      exact mfderivWithin_congr (fun w hw => (e.left_inv (hmem hw)).symm)
        (e.left_inv (hmem ht)).symm
    refine (congrArg (fun A : ℝ →L[ℝ] E => A 1) hc).trans
      (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (u t)) ?_)
    rw [mfderivWithin_eq_fderivWithin, hu'def, ← fderivWithin_derivWithin]
    rfl
  rw [enorm_tangentSpace_eq g, Real.enorm_eq_ofReal_abs, hd]
  refine ENNReal.ofReal_le_ofReal (Real.abs_le_sqrt ((hle _ (hut ht) u').trans_eq ?_))
  have hpt : ∀ p q : M, p = q → ∀ w : E, g.inner p w w = g.inner q w w := by
    rintro p _ rfl w
    rfl
  exact (hpt _ _ (e.left_inv (hmem ht)) _).trans
    (congrArg (fun v : TangentSpace 𝓘(ℝ, E) (γ t) => g.inner (γ t) v v) hm).symm

include he in
/-- **Short paths stay in a chart.** Let `h` be a function on the coordinates whose derivative is at
most the norm of the metric, such that the sets `|h| ≤ b` are compact for `b < c`. Then the ball of
radius `c` about a point where `h` vanishes lies in the chart. -/
theorem ball_subset_source [T2Space M] {h : E → ℝ} (hh : ContDiffOn ℝ 1 h e.target)
    (hle : ∀ y ∈ e.target, ∀ v, fderiv ℝ h y v ^ 2 ≤ chartMetric g.inner e y v v) {c : ℝ}
    (hK : ∀ b < c, IsCompact (e.target ∩ {y | |h y| ≤ b})) {x : M} (hx : x ∈ e.source)
    (h0 : h (e x) = 0) : ball g x c ⊆ e.source := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro z hz
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hz
  obtain ⟨b, hb0, hb, hbc⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlen
  have hbc' : b < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0).1 hbc
  by_contra hne
  set V : Set M := e.source ∩ e ⁻¹' (e.target ∩ {y | |h y| < b})
  set S : Set M := e.symm '' (e.target ∩ {y | |h y| ≤ b})
  have hV : IsOpen V := e.isOpen_inter_preimage
    (hh.continuousOn.abs.isOpen_inter_preimage e.open_target isOpen_Iio)
  have hS : IsClosed S :=
    ((hK b hbc').image_of_continuousOn (e.continuousOn_symm.mono inter_subset_left)).isClosed
  have hVS : V ⊆ S := fun p hp => ⟨e p, ⟨hp.2.1, le_of_lt (a := |h (e p)|) hp.2.2⟩, e.left_inv hp.1⟩
  have hSs : S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target hy.1
  -- the first time at which the path leaves the part `|h| < b`
  set bad : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Vᶜ
  have hbadc : IsClosed bad :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
  have hbad1 : (1 : ℝ) ∈ bad := ⟨right_mem_Icc.2 zero_le_one, fun hV => hne (hγ1 ▸ hV.1)⟩
  have hbdd : BddBelow bad := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf bad
  have hT : T ∈ bad := hbadc.csInf_mem ⟨1, hbad1⟩ hbdd
  have hgood : ∀ t ∈ Ico 0 T, γ t ∈ V := fun t ht => by
    by_contra hc
    exact absurd (csInf_le hbdd (show t ∈ bad from ⟨⟨ht.1, ht.2.le.trans hT.1.2⟩, hc⟩))
      (not_le.2 ht.2)
  have hb0' : 0 < b := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hb)
  have hT0 : 0 < T := lt_of_le_of_ne hT.1.1 fun h => hT.2 (by
    rw [← h, hγ0]
    exact ⟨hx, e.map_source hx, by simpa [h0] using hb0'⟩)
  have hTS : γ T ∈ S := by
    have : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ico hT0.ne]; exact right_mem_Icc.2 hT0.le)
    refine hS.mem_of_tendsto (f := γ) (b := 𝓝[Ico 0 T] T) ((hγ.continuousOn T hT.1).mono
      fun t ht => ⟨ht.1, ht.2.le.trans hT.1.2⟩).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hVS (hgood t ht)
  have hmem : MapsTo γ (Icc 0 T) e.source := fun t ht =>
    ht.2.eq_or_lt.elim (fun h => h ▸ hSs hTS) fun h => (hgood t ⟨ht.1, h⟩).1
  have hlt := (ofReal_abs_sub_le_pathELength_of_chart g he hh hle hT0.le
    (hγ.mono (Icc_subset_Icc le_rfl hT.1.2)) hmem).trans_lt
      ((Manifold.pathELength_mono le_rfl hT.1.2).trans_lt hb)
  rw [hγ0, h0, sub_zero, ENNReal.ofReal_lt_ofReal_iff hb0'] at hlt
  exact hT.2 ⟨hSs hTS, e.map_source (hSs hTS), hlt⟩

end Riemannian
