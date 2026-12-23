/-
The times at which two flows carry marked points to the same place of the boundary.
-/
import Canon.Lemmas.Supplements.SkeinClasses.BoundaryDirection
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.MixedLemmas.Manifold.ArcChange
import Canon.Lemmas.MixedLemmas.Skein.BoundaryArcs
import Canon.Lemmas.MixedLemmas.Skein.ForwardFlow

/-!
# Two forward flows on a marked surface

Two flows that move the marked points forward along the boundary carry only the same marked point
to the same place, and the mixtures of the two flows do so at suitable times.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.eq_of_apply_eq`: the two marked points agree.
* `MixedLemmas.Skein.IsForwardFlow.exists_mixed_time`: the times of the mixtures.
-/

open Set Filter Function Manifold Module Supplements
open _root_.Skein _root_.Skein.HalfPlaneBoundary
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

section Speed

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] {γ : ℝ → X}
  (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The coordinates of a smooth curve in the preferred chart at one of its points. -/
theorem hasDerivAt_extChartAt (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun x => extChartAt (𝓡∂ 2) (γ s) (γ x) i)
      ((show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s 1) i) s := by
  have h := (hγ.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt.2
  simp only [mfld_simps] at h
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt s
    h).hasDerivWithinAt.hasDerivAt univ_mem

/-- The velocity of a smooth curve in the boundary, in the preferred chart. -/
theorem mfderiv_apply_zero_of_boundary (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ x)) (s : ℝ) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s 1) 0 = 0 := by
  refine (hasDerivAt_extChartAt hγ s 0).unique
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hγ.continuous.continuousAt.eventually_mem ((chartAt _ _).open_source.mem_nhds
    (mem_chart_source (EuclideanHalfSpace 2) (γ s)))] with x hx
  exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hx).1 (hb x)

/-- A map which preserves the orientation keeps the direction in which a curve runs along the
boundary. -/
theorem exists_pos_sign_mul_edgeSpeed (o : Manifold.Orientation (𝓡∂ 2) X)
    (o' : Manifold.Orientation (𝓡∂ 2) Y) {f : X → Y} (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (ho : o.Preserves o' f) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (γ x)) {s : ℝ} (hb' : (𝓡∂ 2).IsBoundaryPoint (f (γ s))) :
    ∃ c > 0, o'.sign w (f (γ s)) * edgeSpeed (f ∘ γ) s =
      c * (o.sign w (γ s) * edgeSpeed γ s) := by
  have hfd := hf.mdifferentiableAt (x := γ s) (by simp)
  obtain ⟨c, hc, h⟩ := exists_pos_sign_mul_mfderiv hfd (hb s) hb' (ho (γ s)) w
  refine ⟨c, hc, ?_⟩
  have h1 : edgeSpeed γ s = _ := (hasDerivAt_extChartAt hγ s 1).deriv
  have h2 : edgeSpeed (f ∘ γ) s = _ := (hasDerivAt_extChartAt (hf.comp hγ) s 1).deriv
  rw [h1, ← h _ (mfderiv_apply_zero_of_boundary hγ hb s), h2]
  have h3 := mfderiv_comp s hfd (hγ.mdifferentiableAt (x := s) (by simp))
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => o'.sign w (f (γ s)) * v 1)
    (DFunLike.congr_fun h3 (1 : ℝ))

end Speed

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ φ' : ℝ → F → F}
  {b b' : F} {t t' : ℝ}
  (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))

/-- The path of a point along a flow is smooth. -/
theorem IsForwardFlow.contMDiff_apply (h : IsForwardFlow o B φ) (x : F) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => φ t x :=
  h.1.comp (contMDiff_id.prodMk contMDiff_const)

/-- The path of a marked point along a forward flow runs in the boundary. -/
theorem IsForwardFlow.isBoundaryPoint (h : IsForwardFlow o B φ) (hb : b ∈ B) (t : ℝ) :
    (𝓡∂ 2).IsBoundaryPoint (φ t b) :=
  (h.mem_boundary_iff t).2 (h.subset_boundary hb)

/-- The direction of a forward flow, at a place of the path of a marked point, is that at the
marked point. -/
theorem IsForwardFlow.exists_pos_edgeSpeed (h : IsForwardFlow o B φ) (hb : b ∈ B) (t : ℝ) :
    ∃ c > 0, o.sign w (φ t b) * edgeSpeed (fun s => φ s b) t =
      c * (o.sign w b * edgeSpeed (fun s => φ s b) 0) := by
  have ho : o.Preserves o (φ t) :=
    o.preserves_of_diffeomorph_family h.diffeomorph h.1 (Diffeomorph.ext h.2.1) t
  have h0 : φ 0 b = b := h.2.1 b
  obtain ⟨c, hc, he⟩ := exists_pos_sign_mul_edgeSpeed w o o (h.diffeomorph t).contMDiff ho
    (h.contMDiff_apply b) (h.isBoundaryPoint hb) (s := 0) (by
      rw [h0]
      exact h.isBoundaryPoint hb t)
  refine ⟨c, hc, ?_⟩
  have h1 : h.diffeomorph t ∘ (fun s => φ s b) = fun s => φ (t + s) b :=
    funext fun s => (h.2.2.1 t s b).symm
  have h2 : edgeSpeed (fun s => φ (t + s) b) 0 = edgeSpeed (fun s => φ s b) t := by
    unfold edgeSpeed
    rw [deriv_comp_const_add (fun x => extChartAt (𝓡∂ 2) (φ (t + 0) b) (φ x b) 1), add_zero]
  rw [h1, h2, h0] at he
  exact he

/-- A forward flow never stops at a marked point. -/
theorem IsForwardFlow.edgeSpeed_ne_zero (h : IsForwardFlow o B φ) (hb : b ∈ B) (t : ℝ) :
    edgeSpeed (fun s => φ s b) t ≠ 0 := by
  have hγ := h.contMDiff_apply b
  set w := o.toFun b
  intro h0
  obtain ⟨c, hc, he⟩ := h.exists_pos_edgeSpeed w hb t
  rw [h0, mul_zero, eq_comm, mul_eq_zero, or_iff_right hc.ne', mul_eq_zero,
    or_iff_right (left_ne_zero_of_mul_eq_one (orientation_sign_mul_self o w _))] at he
  -- then its path has speed zero everywhere
  have h1 : ∀ r, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => φ s b) r = 0 := fun r => by
    obtain ⟨c', -, he'⟩ := h.exists_pos_edgeSpeed w hb r
    rw [he, mul_zero, mul_zero, mul_eq_zero,
      or_iff_right (left_ne_zero_of_mul_eq_one (orientation_sign_mul_self o w _))] at he'
    refine ContinuousLinearMap.ext_ring ?_
    have h2 : (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => φ s b) r 1) = 0 := by
      ext i
      fin_cases i
      · exact mfderiv_apply_zero_of_boundary hγ (h.isBoundaryPoint hb) r
      · exact (hasDerivAt_extChartAt hγ r 1).deriv.symm.trans he'
    exact h2
  -- and is constant
  set e := extChartAt (𝓡∂ 2) b
  have hU : IsOpen ((fun s => φ s b) ⁻¹' e.source) :=
    (isOpen_extChartAt_source b).preimage hγ.continuous
  have h0U : (0 : ℝ) ∈ (fun s => φ s b) ⁻¹' e.source := by
    rw [mem_preimage, h.2.1]
    exact mem_extChartAt_source b
  have hed : ∀ y ∈ (fun s => φ s b) ⁻¹' e.source, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, _) e (φ y b) :=
    fun y hy => mdifferentiableAt_extChartAt (by simpa [e] using hy)
  have hev := eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ, ℝ)) hU (s := fun s => e (φ s b))
    (fun y hy => (hed y hy).comp y (hγ.mdifferentiableAt (by simp))) (fun y hy => by
      have h2 := mfderiv_comp y (hed y hy) (hγ.mdifferentiableAt (x := y) (by simp))
      rw [h1, ContinuousLinearMap.comp_zero] at h2
      exact h2) h0U
  obtain ⟨y, ⟨hy, hyU⟩, hy0⟩ := (((hev.and (hU.mem_nhds h0U)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact hy0 (h.injective hb (e.injOn hyU h0U hy))

/-- The boundary line of the half-plane is a smooth curve. -/
theorem contMDiff_bpt : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ bpt := by
  refine contMDiff_iff.2 ⟨continuous_bpt, fun x y => ?_⟩
  have h : ContDiff ℝ ∞ fun u : ℝ => ((𝓡∂ 2) (bpt u) : EuclideanSpace ℝ (Fin 2)) := by
    simp only [model_bpt]
    fun_prop
  simp only [extChartAt, mfld_simps]
  exact h.contDiffOn

/-- A forward flow moves the marked points along the boundary in its direction. -/
theorem IsForwardFlow.sign_mul_edgeSpeed_neg (h : IsForwardFlow o B φ) (hb : b ∈ B) (t : ℝ) :
    halfPlaneOrientation.sign w 0 * (o.sign w (φ t b) * edgeSpeed (fun s => φ s b) t) < 0 := by
  obtain ⟨c, hc, he⟩ := h.exists_pos_edgeSpeed w hb t
  rw [he, mul_left_comm]
  refine mul_neg_of_pos_of_neg hc ?_
  obtain ⟨-, ψ, hψ, hψ0, hev⟩ := h.forward hb
  have hbd : ∀ u, (𝓡∂ 2).IsBoundaryPoint (bpt u) := fun u =>
    (Manifold.HalfPlaneCollar.mem_boundary_iff _).2 (bpt_val_zero u)
  have hψb : ∀ u, (𝓡∂ 2).IsBoundaryPoint (ψ (bpt u)) := fun u => (hψ.2.2.2 _).2 (bpt_val_zero u)
  have h0 : bpt 0 = 0 := (eq_bpt (x := 0) rfl).symm
  obtain ⟨c', hc', he'⟩ := exists_pos_sign_mul_edgeSpeed w halfPlaneOrientation o hψ.1 hψ.2.1
    contMDiff_bpt hbd (hψb 0)
  have h1 : edgeSpeed bpt 0 = 1 := by
    have h2 : (fun x => extChartAt (𝓡∂ 2) (bpt 0) (bpt x) 1) = id := funext bpt_val_one
    rw [edgeSpeed, h2, deriv_id]
  rw [h0, hψ0, h1, mul_one] at he'
  have hne : edgeSpeed (ψ ∘ bpt) 0 ≠ 0 := fun h2 => by
    rw [h2, mul_zero, eq_comm, mul_eq_zero, or_iff_right hc'.ne'] at he'
    exact left_ne_zero_of_mul_eq_one (orientation_sign_mul_self _ w _) he'
  obtain ⟨θ, hθ0, hθ, hθe⟩ := exists_reparam_near (hψ.1.comp contMDiff_bpt) (h.contMDiff_apply b)
    hψb (h.isBoundaryPoint hb) (r := 0) (s := 0) (by
      rw [Function.comp_apply, h0, hψ0, h.2.1]) hne
  have hneg : edgeSpeed (fun s => φ s b) 0 / edgeSpeed (ψ ∘ bpt) 0 < 0 := by
    refine (div_ne_zero (h.edgeSpeed_ne_zero hb 0) hne).lt_or_gt.resolve_right fun hpos => ?_
    have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hθ.deriv ▸ hpos) hθ0
    have hdisc := hθ.continuousAt.eventually_mem (hθ0.symm ▸ Icc_mem_nhds (by norm_num) one_pos :
      Icc (-1 : ℝ) 1 ∈ 𝓝 (θ 0))
    obtain ⟨x, hx0, hxs, hxd, hxe⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi 0))
      ((hsign.and (hdisc.and hθe)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨y, hy, hy0, hy1, hyx⟩ := hev x hx0
    rw [sub_zero, sign_pos hx0, sign_eq_one_iff] at hxs
    obtain rfl := hψ.2.2.1 hy (bpt_mem_standardHalfDisc (abs_le.2 ⟨by linarith [hxd.1],
      by linarith [hxd.2]⟩)) (hyx.trans hxe)
    exact hy1.not_gt ((bpt_val_one _).symm ▸ hxs)
  have h2 : halfPlaneOrientation.sign w 0 * (o.sign w b * edgeSpeed (fun s => φ s b) 0) =
        c' * (edgeSpeed (fun s => φ s b) 0 / edgeSpeed (ψ ∘ bpt) 0) := by
    have h3 := orientation_sign_mul_self halfPlaneOrientation w (0 : EuclideanHalfSpace 2)
    field_simp
    linear_combination
      halfPlaneOrientation.sign w 0 * edgeSpeed (fun s => φ s b) 0 * he' +
        c' * edgeSpeed (fun s => φ s b) 0 * h3
  rw [h2]
  exact mul_neg_of_pos_of_neg hc' hneg

/-- The velocity of a forward flow at a marked point, within an interval of time. -/
theorem IsForwardFlow.mfderivWithin_ne_zero (h : IsForwardFlow o B φ) (hb : b ∈ B) (ht : 0 < t)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => φ s b) (Icc 0 t) s ≠ 0 := fun h0 => by
  have hγ := h.contMDiff_apply b
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc ht s hs).uniqueMDiffWithinAt
    (hγ.mdifferentiableAt (by simp))] at h0
  refine h.edgeSpeed_ne_zero hb s ((hasDerivAt_extChartAt hγ s 1).deriv.trans ?_)
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (DFunLike.congr_fun h0 (1 : ℝ))

/-- Two forward flows run in the same direction where they carry marked points to one place. -/
theorem IsForwardFlow.edgeSpeed_mul_pos (h : IsForwardFlow o B φ) (h' : IsForwardFlow o B φ')
    (hb : b ∈ B) (hb' : b' ∈ B) (he : φ t b = φ' t' b') :
    0 < edgeSpeed (fun s => φ s b) t * edgeSpeed (fun s => φ' s b') t' := by
  have h1 := h.sign_mul_edgeSpeed_neg (o.toFun b) hb t
  have h2 := h'.sign_mul_edgeSpeed_neg (o.toFun b) hb' t'
  rw [← he] at h2
  rw [← mul_assoc] at h1 h2
  have h3 := mul_pos_of_neg_of_neg h1 h2
  rw [mul_mul_mul_comm] at h3
  exact (mul_pos_iff_of_pos_left (mul_self_pos.2 fun h4 => by simp [h4] at h1)).1 h3

/-- The path of a marked point along a forward flow contains that of a marked point along another
forward flow up to a common place. -/
theorem IsForwardFlow.image_Icc_subset [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (hb : b ∈ B) (hb' : b' ∈ B) (ht : 0 < t) (ht' : 0 < t')
    (he : φ t b = φ' t' b') :
    (fun s => φ' s b') '' Icc 0 t' ⊆ (fun s => φ s b) '' Icc 0 t := by
  refine image_Icc_subset_of_edgeSpeed_mul_pos (h.contMDiff_apply b) (h'.contMDiff_apply b')
    (h.isBoundaryPoint hb) (h'.isBoundaryPoint hb') ht ht' he (fun r _ => h.edgeSpeed_ne_zero hb r)
    (h.edgeSpeed_mul_pos h' hb hb' he) (fun s hs h0 => ?_) fun s hs h1 => ?_
  · refine (h'.forward hb').1 s hs.1 ?_
    rw [show φ' s b' = φ 0 b from h0, h.2.1]
    exact hb
  · exact hs.2.ne (h'.injective hb' (Eq.trans h1 he))

/-- Two forward flows carry only the same marked point to one place. -/
theorem IsForwardFlow.eq_of_apply_eq [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (hb : b ∈ B) (hb' : b' ∈ B) (ht : 0 < t) (ht' : 0 < t')
    (he : φ t b = φ' t' b') : b = b' := by
  obtain ⟨r, hr, hrb⟩ := h.image_Icc_subset h' hb hb' ht ht' he ⟨0, ⟨le_rfl, ht'.le⟩, rfl⟩
  replace hrb : φ r b = φ' 0 b' := hrb
  rw [h'.2.1] at hrb
  rcases hr.1.eq_or_lt with rfl | h0
  · rwa [h.2.1] at hrb
  · exact ((h.forward hb).1 r h0 (hrb ▸ hb')).elim

/-- The time at which a mixture of two changes of parameter reaches the end. -/
theorem exists_mixed_time_of_reparam {θ : ℝ → ℝ} (ht : 0 < t) (ht' : 0 < t') (hθ : ContDiff ℝ ∞ θ)
    (hθd : ∀ v ∈ Icc 0 t', 0 < deriv θ v) (hθ0 : θ 0 = 0) (hθ1 : θ t' = t) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = t ∧ u 1 = t' ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < u τ ∧ τ * u τ ∈ Icc 0 t' ∧ (1 - τ) * u τ + θ (τ * u τ) = t := by
  have hm : StrictMonoOn θ (Icc 0 t') := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hθ.continuous.continuousOn fun v hv => hθd v (interior_subset hv)
  -- the time as a function of the part `v` of it which belongs to the second flow
  have hU : ∀ v ∈ Icc 0 t', 0 < v + (t - θ v) := fun v hv => by
    rcases hv.1.eq_or_lt with rfl | h0
    · rwa [hθ0, sub_zero, zero_add]
    · have := hm.monotoneOn hv ⟨ht'.le, le_rfl⟩ hv.2
      rw [hθ1] at this
      linarith
  have hd : ∀ v ∈ Icc 0 t', HasDerivAt (fun v => v / (v + (t - θ v)))
      ((t - θ v + v * deriv θ v) / (v + (t - θ v)) ^ 2) v := fun v hv => by
    have h1 := (hθ.differentiable (by simp) v).hasDerivAt
    refine ((hasDerivAt_id' v).div ((hasDerivAt_id' v).add (h1.const_sub t))
      (hU v hv).ne').congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hpos : ∀ v ∈ Icc 0 t', 0 < t - θ v + v * deriv θ v := fun v hv => by
    rcases hv.1.eq_or_lt with rfl | h0
    · rwa [hθ0, sub_zero, zero_mul, add_zero]
    · have h1 := hm.monotoneOn hv ⟨ht'.le, le_rfl⟩ hv.2
      rw [hθ1] at h1
      have h2 := mul_pos h0 (hθd v hv)
      linarith
  have hs : ContDiffOn ℝ ∞ (fun v => v / (v + (t - θ v))) (Icc 0 t') :=
    contDiffOn_id.div (contDiff_id.add (contDiff_const.sub hθ)).contDiffOn fun v hv => (hU v hv).ne'
  obtain ⟨g, hg, hg0, hg1, hge⟩ := exists_contDiff_inverse_Icc ht' one_pos hs (fun v hv => by
    rw [(hd v hv).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht' v hv)]
    exact div_pos (hpos v hv) (pow_pos (hU v hv) 2)) (zero_div _)
      (by rw [hθ1, sub_self, add_zero, div_self ht'.ne'])
  refine ⟨fun τ => g τ + (t - θ (g τ)), hg.add (contDiff_const.sub (hθ.comp hg)), ?_, ?_,
    fun τ hτ => ?_⟩
  · simp [hg0, hθ0]
  · simp [hg1, hθ1]
  · obtain ⟨h1, h2⟩ := hge τ hτ
    have h4 : τ * (g τ + (t - θ (g τ))) = g τ := ((div_eq_iff (hU _ h1).ne').1 h2).symm
    refine ⟨hU _ h1, h4.symm ▸ h1, ?_⟩
    rw [sub_mul, h4]
    ring

/-- **Mixtures of two forward flows.**  Let two forward flows carry a marked point to the same
place, in the times `t` and `t'`.  Then, for `0 ≤ τ ≤ 1`, so do the two flows run one after the
other, for the parts `1 - τ` and `τ` of a time `u τ` which depends smoothly on `τ`. -/
theorem IsForwardFlow.exists_mixed_time [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (hb : b ∈ B) (ht : 0 < t) (ht' : 0 < t') (he : φ t b = φ' t' b) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = t ∧ u 1 = t' ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < u τ ∧ φ ((1 - τ) * u τ) (φ' (τ * u τ) b) = φ t b := by
  have him := (h.image_Icc_subset h' hb hb ht ht' he).antisymm
    (h'.image_Icc_subset h hb hb ht' ht he.symm)
  obtain ⟨θ, hθ, hθd, hθ0, hθ1, hθe⟩ := exists_reparam_of_image_Icc_eq ht' ht
    (h'.contMDiff_apply b).contMDiffOn (fun _ => h'.mfderivWithin_ne_zero hb ht')
    (h'.injective hb).injOn (h.contMDiff_apply b).contMDiffOn
    (fun _ => h.mfderivWithin_ne_zero hb ht) (h.injective hb).injOn him ((h'.2.1 b).trans
      (h.2.1 b).symm)
  obtain ⟨u, hu, hu0, hu1, hue⟩ := exists_mixed_time_of_reparam ht ht' hθ hθd hθ0 hθ1
  refine ⟨u, hu, hu0, hu1, fun τ hτ => ⟨(hue τ hτ).1, ?_⟩⟩
  rw [(hθe _ (hue τ hτ).2.1).2, ← h.2.2.1, (hue τ hτ).2.2]

end MixedLemmas.Skein
