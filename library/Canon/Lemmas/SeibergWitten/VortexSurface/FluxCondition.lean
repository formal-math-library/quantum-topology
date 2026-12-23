/-
Fluxes of the curvature as conditions on monopoles.
-/
import Canon.Lemmas.Manifold.CompactFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.SliceSections
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock

/-!
# Fluxes as conditions

The flux of the curvature of a path of pairs through a moving one-form of compact support in time
does not change under gauge transformations. After integration by parts it is an affine function of
the path, continuous in `L²`. So it is a condition on monopoles, also if the one-forms depend
smoothly on parameters, and it is continuous in the path.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.isCondition_of_contDiff`: functions of the slices.
* `FurtherProofs.MonopoleKnot.DataPath.isCondition_curvatureFlux`: fluxes are conditions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isPathCondition_curvatureFlux`: fluxes are continuous.
-/

open Manifold MeasureTheory MonopoleFloer Set WithLp
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- A number and a one-form as a triple on a slice. -/
private def tripleMap : ℝ × (Fin 3 → ℝ) →L[ℝ] SlicePair :=
  (prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ))
      ℍ[ℝ]).symm.toContinuousLinearMap ∘L .inl ℝ _ _ ∘L
    (prodContinuousLinearEquiv 2 ℝ ℝ (PiLp 2 fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℝ ℝ).prodMap
        ((2 : ℝ) • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap)

private theorem tripleMap_apply (c : ℝ) (v : Fin 3 → ℝ) :
    tripleMap (c, v) = toLp 2 (toLp 2 (c, toLp 2 fun k => 2 * v k), 0) := rfl

/-- The product of this section with a pair is the product of its curvature with the one-form `η`,
up to exterior derivatives. -/
private def fluxSection (η : D.Slice → Fin 3 → ℝ) (y : D.Slice) : SlicePair :=
  tripleMap (η y ⬝ᵥ starCurvature D.isLocalFrameOn D.field 0 y,
    starCurvature D.isLocalFrameOn D.field η y - starCurvature D.isLocalFrameOn D.field 0 y)

private theorem inner_fluxSection (η : D.Slice → Fin 3 → ℝ) (x : MonopoleFloer.Field D.Slice)
    (y : D.Slice) : ⟪D.fluxSection η y, D.toSection (0, x) y + tripleMap (1, 0)⟫ =
      η y ⬝ᵥ starCurvature D.isLocalFrameOn D.field 0 y +
        ∑ k, x.1 y k * frameCurl D.isLocalFrameOn (fun i y => η y i) k y := by
  rw [fluxSection, tripleMap_apply, tripleMap_apply, toSection]
  simp only [prod_inner_apply, PiLp.inner_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
    PiLp.add_apply, starCurvature_eq_frameCurl_sub, Pi.sub_apply]
  have h (k : Fin 3) : frameCurl D.isLocalFrameOn (fun _ _ => 0) k y = 0 := by
    simp [frameCurl, frameDeriv_fun_const]
  simp only [inner_zero_left, add_zero, Pi.zero_apply, zero_add, RCLike.inner_apply,
    conj_trivial, one_mul, mul_zero, h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  ring

private theorem integral_inner_fluxSection {η : D.Slice → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) :
    ∫ y, ⟪D.fluxSection η y, D.toSection (0, x) y + tripleMap (1, 0)⟫ ∂D.metric.volume =
      ∫ y, η y ⬝ᵥ starCurvature D.isLocalFrameOn D.field x.1 y ∂D.metric.volume := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have : IsFiniteMeasure D.metric.volume := SeibergWitten.isFiniteMeasure_frameVolume he
  have hi {f : D.Slice → ℝ} (hf : Continuous f) : Integrable f D.metric.volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : Integrable (fun y => η y ⬝ᵥ starCurvature he D.field 0 y) D.metric.volume :=
    hi (hη.continuous.dotProduct (continuous_pi fun k =>
      ((contMDiff_starCurvature_family (P := ℝ) he hdir (z := fun _ => 0)
        ⟨contMDiff_const, contMDiff_const⟩ k).comp
          (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).continuous))
  have h1 {a b : D.Slice → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
      Integrable (fun y => ∑ k, a y k * frameCurl he (fun i y => b y i) k y) D.metric.volume :=
    hi (ha.continuous.dotProduct (Manifold.FrameHodge.contMDiff_frameCurl_pi he hb).continuous)
  simp only [inner_fluxSection]
  refine (integral_add h0 (h1 hx.1 hη)).trans (((congrArg (_ + ·)
    (Manifold.FrameHodge.integral_sum_mul_frameCurl_comm he hx.1 hη)).trans
      (integral_add h0 (h1 hη hx.1)).symm).trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add, starCurvature_eq_frameCurl_sub]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  simp [frameCurl, frameDeriv_fun_const]
  ring

private theorem isSmoothFunctionFamily_fluxSection {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {α : P → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α) :
    IsSmoothFunctionFamily fun p => D.fluxSection (α p) := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have h0 := contMDiff_starCurvature_family (P := P) he hdir (z := fun _ => 0)
    ⟨contMDiff_const, contMDiff_const⟩
  have h1 := contMDiff_starCurvature_family he hdir (z := fun p => (α p, 0))
    ⟨hα, contMDiff_const⟩
  exact tripleMap.contDiff.contMDiff.comp ((ContMDiff.sum (t := Finset.univ) fun k _ =>
    (contMDiff_pi_space.1 hα k).mul (h0 k)).prodMk_space
      (contMDiff_pi_space.2 fun k => (h1 k).sub (h0 k)))

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The flux** is a function of class `C²` of the parameter and of the path of the slices. -/
private theorem exists_contDiff_curvatureFlux {α : Λ → ℝ → D.Slice → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily fun p : Λ × ℝ => α p.1 p.2) {R : ℝ}
    (hR : ∀ l t, R ≤ |t| → α l t = 0) :
    ∃ c : Λ × C(Icc (-R) R, Lp SlicePair 2 D.metric.volume) → ℝ, ContDiff ℝ 2 c ∧
      ∀ l z a, (∀ t, IsSmoothField (z t)) →
        (∀ t : Icc (-R) R, a t =ᵐ[D.metric.volume] D.toSection (0, z t)) →
          curvatureFlux D.isLocalFrameOn D.field (α l) z = c (l, a) := by
  have he := D.isLocalFrameOn
  have : IsFiniteMeasure D.metric.volume := SeibergWitten.isFiniteMeasure_frameVolume he
  let μ : Measure (Icc (-R) R) := (volume.restrict (Icc (-R) R)).comap Subtype.val
  have h := D.isSmoothFunctionFamily_fluxSection hα
  obtain ⟨b, hb, hbα⟩ := exists_contDiff_toLp (I := 𝓡 3) (f := fun l t => D.fluxSection (α l t)) h
    D.metric.volume (Icc (-R) R)
  let e := ContinuousMap.toLp (E := SlicePair) 2 D.metric.volume ℝ (.const _ (tripleMap (1, 0)))
  refine ⟨_, ContinuousMap.contDiff_integral_inner μ (hb.comp contDiff_fst)
    (contDiff_snd.add (contDiff_const (c := .const _ e))), fun l z a hz ha => ?_⟩
  let F (t : ℝ) := ∫ y, α l t y ⬝ᵥ starCurvature he D.field (z t).1 y ∂D.metric.volume
  have h1 (t : ℝ) (ht : t ∉ Icc (-R) R) : F t = 0 := by
    simp [F, hR l t (le_of_not_ge fun h => ht (abs_le.1 h))]
  have h2 (t : Icc (-R) R) : F t = ⟪b l t, a t + e⟫ := by
    refine (D.integral_inner_fluxSection (hα.contMDiff (l, t.1)) (hz t)).symm.trans
      (Eq.trans (integral_congr_ae ?_) (L2.inner_def (𝕜 := ℝ) (b l t) (a t + e)).symm)
    filter_upwards [hbα l t, Lp.coeFn_add (a t) e, ha t, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
      D.metric.volume (.const D.Slice (tripleMap (1, 0)))] with y h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    rfl
  calc curvatureFlux D.isLocalFrameOn D.field (α l) z = ∫ t in Icc (-R) R, F t :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero h1).symm
    _ = ∫ t : Icc (-R) R, F t ∂μ := by
        rw [integral_subtype_comap measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          inter_self]
    _ = _ := integral_congr_ae (ae_of_all _ h2)

end SliceDatum

section Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Smooth functions of the path of the slices** of a neck and of a parameter are conditions if
gauge transformations do not change them. -/
theorem SpincBundle.Neck.isCondition_of_contDiff (N : S.Neck) {K : Set ℝ} [CompactSpace K]
    (hKN : K ⊆ N.times) {C : Λ → (M → PairSpace) → ℝ}
    {c : Λ × C(K, Lp SlicePair 2 N.datum.metric.volume) → ℝ} (hc : ContDiff ℝ 2 c)
    (hcC : ∀ l v a, S.pairs.IsSmooth v →
      (∀ t : K, a t =ᵐ[N.datum.metric.volume] N.datum.toSection (0, N.slice v t)) →
        C l v = c (l, a))
    (hC : ∀ l v g, S.pairs.IsSmooth v → ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) →
      C l (gauge T g v) = C l v) : S.theory.IsCondition C := by
  obtain ⟨P, hP, hPv⟩ := N.exists_trace hKN
  refine ⟨fun {A B} l hA hAB => ?_, fun {A} hA => ?_, N.map '' (K ×ˢ univ),
    ((isCompact_iff_compactSpace.2 inferInstance).prod isCompact_univ).image_of_continuousOn
      (N.map.continuousOn.mono fun p hp => N.source_map ▸ ⟨hKN hp.1, trivial⟩),
    fun l A hA ε hε => ?_⟩
  · obtain ⟨g, hg, hg1, rfl⟩ := hAB
    exact (hC l A g hA.1 hg hg1).symm
  · obtain ⟨a, ha⟩ := hPv A hA.1
    refine ⟨fun y => c (y.1, a + P y.2), hc.comp (contDiff_fst.prodMk
      (contDiff_const.add (P.contDiff.comp contDiff_snd))), fun l J w hJ =>
        hcC l _ _ (hA.1.add hJ.isSmooth) fun t => ?_⟩
    filter_upwards [Lp.coeFn_add (a t) (P J t), ha t, hP J w hJ t] with y h1 h2 h3
    exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (congrFun (N.toSection_slice_add A w t) y).symm)
  · obtain ⟨a, ha⟩ := hPv A hA.1
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (hc.continuous.continuousAt (x := (l, a))) ε hε
    set r : ℝ := (measureUnivNNReal N.datum.metric.volume : ℝ) ^ ((2 : ENNReal).toReal⁻¹)
    have hr : 0 ≤ r := by positivity
    have hr1 : r * (η / (r + 1)) < η := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one r) hη
    refine ⟨min η (η / (r + 1)), by positivity, fun l' A' hA' hl hx => ?_⟩
    obtain ⟨a', ha'⟩ := hPv A' hA'.1
    rw [hcC l' A' a' hA'.1 ha', hcC l A a hA.1 ha, ← dist_eq_norm]
    refine h (max_lt ((dist_eq_norm l' l).trans_lt (hl.trans_le (min_le_left _ _)))
      (((ContinuousMap.dist_le (by positivity)).2 fun t => ?_).trans_lt hr1))
    rw [dist_eq_norm]
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (a' t) (a t), ha' t, ha t] with y h1 h2 h3
    have h4 := congrFun (N.toSection_slice_add A (A' - A) t) y
    rw [add_sub_cancel] at h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, add_sub_cancel_left]
    exact (N.norm_toSection_slice_le _ _ _).trans ((hx _ ⟨(t, y), ⟨t.2, trivial⟩, rfl⟩).le.trans
      (min_le_right _ _))

end Neck

/-- **Gauge transformations** do not change fluxes. -/
private theorem SliceDatum.curvatureFlux_gaugeField (D : SliceDatum) (α : ℝ → D.Slice → Fin 3 → ℝ)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ t, IsSmoothField (z t)) {g : ℝ → D.Slice → ℂ}
    (hg : ∀ t, g t ∈ gaugeGroup D.Slice) :
    curvatureFlux D.isLocalFrameOn D.field α
      (fun t => gaugeField D.isLocalFrameOn D.field (g t) (z t)) =
        curvatureFlux D.isLocalFrameOn D.field α z := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  simp only [curvatureFlux, SeibergWitten.LargeField.starCurvature_gaugeField hdir (fun y =>
    SeibergWitten.dotProduct_direction_self he D.field (D.field_ne_zero y)) (hg _) (hz _)]

/-- **Fluxes of the curvature** do not see gauge transformations, and they are continuous. -/
theorem SliceDatum.isPathCondition_curvatureFlux {D : SliceDatum} {α : ℝ → D.Slice → Fin 3 → ℝ}
    (hα : IsSmoothFunctionFamily α) {R : ℝ} (hR : ∀ t, R ≤ |t| → α t = 0) :
    D.IsPathCondition (curvatureFlux D.isLocalFrameOn D.field α) := by
  intro y y₀ g hy hy₀ h
  have he := D.isLocalFrameOn
  have hz (n : ℕ) : IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field (g n) (y n t) :=
    isSmoothFamily_gaugeField he D.contMDiff_field D.field_ne_zero (hy n).1 (G := fun _ => g n)
      ((hy n).2.1.comp contMDiff_snd) fun _ => (hy n).2.2
  obtain ⟨c, hc, hcα⟩ := D.exists_contDiff_curvatureFlux (Λ := ℝ) (α := fun _ => α) (R := R)
    (hα.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) fun _ => hR
  obtain ⟨-, -, hP⟩ := D.neck.exists_trace (subset_univ (Icc (-R) R))
  have h1 {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
      ∃ a : C(Icc (-R) R, Lp SlicePair 2 D.metric.volume), ∀ t : Icc (-R) R,
        a t =ᵐ[D.metric.volume] D.toSection (0, z t) := by
    obtain ⟨a, ha⟩ := hP (D.pathEquiv (0, z)) (SliceDatum.isSmooth_pathEquiv.2
      (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)))
    have h2 : D.neck.slice (D.pathEquiv (0, z)) = z :=
      congrArg Prod.snd (D.pathEquiv.symm_apply_apply (0, z))
    exact ⟨a, fun t => h2 ▸ ha t⟩
  choose a ha using fun n => h1 (hz n)
  obtain ⟨a₀, ha₀⟩ := h1 hy₀
  have h2 (n : ℕ) : curvatureFlux D.isLocalFrameOn D.field α (y n) = c (0, a n) :=
    (D.curvatureFlux_gaugeField α (isSmoothField_slice (hy n).1) fun _ => (hy n).2).symm.trans
      (hcα 0 _ (a n) (isSmoothField_slice (hz n)) (ha n))
  simp only [h2, hcα 0 y₀ a₀ (isSmoothField_slice hy₀) ha₀]
  refine (hc.continuous.tendsto (0, a₀)).comp (tendsto_const_nhds.prodMk_nhds
    (Metric.tendsto_nhds.2 fun ε hε => ?_))
  filter_upwards [h.eventually_fieldNorm_le he hz hy₀ (mem_univ (-|R|)) (mem_univ (|R| + 1))
    (by linarith [abs_nonneg R]) 0 (half_pos hε)] with n hn
  refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_).trans_lt (half_lt_self hε)
  have h3 := abs_le.1 ((abs_le.2 t.2).trans (le_abs_self R))
  rw [dist_eq_norm]
  refine (SliceDatum.norm_toSection_le (isSmoothField_sub (isSmoothField_slice (hz n) t)
    (isSmoothField_slice hy₀ t)) ?_).trans (hn t ⟨h3.1, by linarith [h3.2]⟩)
  filter_upwards [Lp.coeFn_sub (a n t) (a₀ t), ha n t, ha₀ t] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_eq_iff_eq_add, ← Pi.add_apply, ← D.toSection_add,
    Prod.mk_add_mk, add_zero, sub_add_cancel]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {L : TimeLine s s'}
include hP

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {α : Λ → ℝ → Y → Fin 3 → ℝ}

/-- **Fluxes of the curvature are conditions**, also if the one-forms depend on parameters. -/
theorem isCondition_curvatureFlux (hα : IsSmoothFunctionFamily fun p : Λ × ℝ => α p.1 p.2) {R : ℝ}
    (hR : ∀ l t, R ≤ |t| → α l t = 0) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    (P.line L).theory.IsCondition fun l v => curvatureFlux (P.datum 0).isLocalFrameOn
      (P.datum 0).field (α l) ((P.datum 0).pathEquiv.symm v).2 := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨c, hc, h⟩ := (P.datum 0).exists_contDiff_curvatureFlux hα hR
  let N := cylinderNeck hP L
  have hs {v : ℝ × Y → PairSpace} (hv : (P.line L).pairs.IsSmooth v) (t : ℝ) :
      IsSmoothField (N.slice v t) :=
    SpincBundle.Neck.isSmoothField_slice hv (mem_univ t)
  refine N.isCondition_of_contDiff (subset_univ _) hc (fun l v a hv ha => h l _ a (hs hv) ha)
    fun l v g hv hg hg1 => ?_
  exact (congrArg (curvatureFlux (P.datum 0).isLocalFrameOn (P.datum 0).field (α l))
    (funext fun t => SpincBundle.Neck.slice_gauge (N := N) hg (mem_univ t))).trans
      ((P.datum 0).curvatureFlux_gaugeField (α l) (hs hv) fun t =>
        N.comp_mem_gaugeGroup hg hg1 (mem_univ t))

end DataPath

end FurtherProofs.MonopoleKnot
