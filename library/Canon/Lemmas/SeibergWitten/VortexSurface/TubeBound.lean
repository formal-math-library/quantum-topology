/-
Functions that are given in a tube about a closed orbit have bounded derivatives.
-/
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Bounded derivatives in a tube

Functions on the product of the line with a three-manifold that are given in the coordinates of a
tube about a closed orbit, and vanish near its boundary, have bounded derivatives if the functions
of the coordinates have. Functions with bounded derivatives may be reversed in time.

## Main results

* `SeibergWitten.VortexSurface.hasBoundedDerivs_extend`: functions in a tube.
* `SeibergWitten.VortexSurface.exists_hasBoundedDerivs_of_hasDecay`: functions of height and angle
  that decay at large heights.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [T2Space Y] (T : LinearTube e)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ} (hr : r < T.radius)
  {F : ℝ × ℝ × ℂ → W} (hp : ∀ s t z, F (s, t + T.period, z) = F (s, t, z))
  (h0 : ∀ x, r < ‖x.2.2‖ → F x = 0)

include hr hp h0

omit [IsManifold (𝓡 3) ∞ Y] [NormedSpace ℝ W] in
/-- Functions in a tube vanish near the other points. -/
theorem eventually_extend_eq_zero (s : ℝ) {y : Y} (hy : y ∉ T.image T.radius) :
    ∀ᶠ q : ℝ × Y in 𝓝 (s, y), T.extend (fun p => F (q.1, p)) q.2 = 0 := by
  filter_upwards [continuousAt_snd.eventually ((T.isClosed_image_le hr).isOpen_compl.mem_nhds
    fun ⟨p, hp, h⟩ => hy ⟨p, lt_of_le_of_lt hp hr, h⟩)] with q hq
  by_cases h : q.2 ∈ T.image T.radius
  · obtain ⟨p, h1, h2⟩ := h
    rw [← h2, T.extend_apply (hp _) h1]
    exact h0 _ (lt_of_not_ge fun h => hq ⟨p, h, h2⟩)
  · exact T.extend_eq_zero h

include he

/-- Functions in a tube are smooth. -/
theorem contMDiff_extend_path (hF : ContDiff ℝ ∞ F) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
    fun q : ℝ × Y => T.extend (fun p => F (q.1, p)) q.2 := by
  rintro ⟨s, y⟩
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, h1, rfl⟩ := hy
    refine contMDiffAt_path_of_tube (he := he) (f := fun s => T.extend fun p => F (s, p)) T
      (q := (s, p)) h1 (hF.contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_snd.eventually (T.eventually_lt h1)] with x hx
      using T.extend_apply (hp _) hx
  · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_extend_eq_zero T hr hp h0 s hy)

/-- **Functions in a tube** have bounded derivatives. -/
theorem hasBoundedDerivs_extend (hF : ContDiff ℝ ∞ F)
    (hb : ∀ N, DerivBoundOn N (fun _ => 1) F univ) :
    HasBoundedDerivs e fun s => T.extend fun p => F (s, p) := by
  refine ⟨contMDiff_extend_path he T hr hp h0 hF, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing F with
  | nil =>
    obtain ⟨C, hC⟩ := (hb 0).exists_norm_le
    refine ⟨|C|, fun s y => ?_⟩
    by_cases hy : y ∈ T.image T.radius
    · obtain ⟨p, h1, rfl⟩ := hy
      rw [pathDerivs, T.extend_apply (hp s) h1]
      exact (hC (s, p) trivial).trans (by simpa using le_abs_self C)
    · rw [pathDerivs, T.extend_eq_zero hy, norm_zero]
      exact abs_nonneg C
  | append_singleton l k ih =>
    set a : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun x => ((unit k).re,
      (unit k).imI • T.field 0 x.2 + (0, ⟨(unit k).imJ, (unit k).imK⟩))
    have ha : ContDiff ℝ ∞ a := contDiff_const.prodMk
      (((((LinearTube.contDiff_field 0).comp contDiff_snd).const_smul _)).add contDiff_const)
    have hap (τ : ℝ) (n : ℤ) (x : ℝ × ℝ × ℂ) : a (x + (τ, n * T.period, 0)) = a x := by
      have h1 : Function.Periodic T.rotation T.period := T.rotation_add
      have h2 : Function.Periodic T.shear T.period := T.shear_add
      simp only [a, LinearTube.field, Prod.snd_add, Prod.fst_add, h1.int_mul n x.2.1,
        h2.int_mul n x.2.1, add_zero]
    have h1 (s t : ℝ) (z : ℂ) : fderiv ℝ F (s, t + T.period, z) (a (s, t + T.period, z)) =
        fderiv ℝ F (s, t, z) (a (s, t, z)) := by
      have h2 (x : ℝ × ℝ × ℂ) : x + (0, T.period, 0) = (x.1, x.2.1 + T.period, x.2.2) := by
        simp [Prod.ext_iff]
      have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (s, t, z)) (0, T.period, 0)
      have h4 := hap 0 1 (s, t, z)
      rw [Int.cast_one, one_mul, h2] at h4
      simp only [h2, hp] at h3
      rw [h4, ← h3]
    have h3 (x : ℝ × ℝ × ℂ) (hx : r < ‖x.2.2‖) : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuousAt_snd.snd.norm.eventually_const_lt hx] with x hx using h0 x hx
    have h2 : (fun s y => pathDeriv e (fun s => T.extend fun p => F (s, p)) s y (unit k)) =
        fun s => T.extend fun p => fderiv ℝ F (s, p) (a (s, p)) := by
      funext s y
      by_cases hy : y ∈ T.image T.radius
      · obtain ⟨p, h5, rfl⟩ := hy
        have h4 : (fun x : ℝ × ℝ × ℂ => T.extend (fun p => F (x.1, p)) (T x.2)) =ᶠ[𝓝 (s, p)] F := by
          filter_upwards [continuousAt_snd.eventually (T.eventually_lt h5)] with x hx
            using T.extend_apply (hp _) hx
        refine (pathDeriv_tube (he := he) T (q := (s, p)) h5 (h4.differentiableAt_iff.2
          (hF.differentiable (by simp) _)) _).trans ?_
        rw [h4.fderiv_eq, T.extend_apply (h1 s) h5]
      · rw [T.extend_eq_zero hy, pathDeriv_congr (g := fun _ _ => 0)
          (eventually_extend_eq_zero T hr hp h0 s hy)]
        simp [pathDeriv, FrameHodge.frameDeriv_constant]
    rw [pathDerivs_append]
    simp only [pathDerivs, h2]
    refine ih h1 (fun x hx => ?_) ((hF.fderiv_right (by simp)).clm_apply ha) fun N => ?_
    · rw [(h3 x hx).fderiv_eq]
      simp
    have h4 : DerivBoundOn N (fun _ => 1) a {x | ‖x.2.2‖ ≤ r} := by
      refine .of_invariant isOpen_univ ha.contDiffOn (K := {0} ×ˢ Icc 0 T.period ×ˢ
        Metric.closedBall 0 r) (isCompact_singleton.prod (isCompact_Icc.prod
          (isCompact_closedBall _ _))) (subset_univ _) fun x hx =>
            ⟨(x.1, toIcoDiv T.period_pos 0 x.2.1 * T.period, 0), ⟨by simp, ?_, by simpa using hx⟩,
              hap _ _⟩
      have h4 := toIcoMod_mem_Ico T.period_pos 0 x.2.1
      rw [zero_add, toIcoMod, zsmul_eq_mul] at h4
      exact Ico_subset_Icc_self h4
    have h5 := DerivBoundOn.bilinear isOpen_univ (subset_univ _) (.id ℝ (ℝ × ℝ × ℂ →L[ℝ] W))
      (hF.fderiv_right (m := ∞) (by simp)).contDiffOn ha.contDiffOn (fun _ _ => zero_le_one)
        (fun _ _ => zero_le_one) ((hb (N + 1)).fderiv.mono_set (subset_univ _)) h4
    refine .of_eventuallyEq_zero (fun _ _ => zero_le_one) (by simpa using h5) fun x _ hx => ?_
    filter_upwards [eventually_eventually_nhds.2 (h3 x (lt_of_not_ge hx))] with x hx
    rw [Filter.EventuallyEq.fderiv_eq hx]
    simp

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] hr hp h0 he in
/-- A periodic function that decays at large heights has bounded derivatives. -/
theorem derivBoundOn_of_hasDecay {c : ℝ × ℝ → W} {δ l b : ℝ} (hδ : 0 ≤ δ)
    (h : EmbeddedContact.Ends.HasDecay δ c) (hc : ContDiff ℝ ∞ c) (hl : 0 < l)
    (hp : ∀ s t, c (s, t + l) = c (s, t)) (h0 : ∀ x, x.1 < b → c x = 0) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) c univ := by
  refine ⟨fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := (h.isBigO k).bound
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_comap.1 hC)
  have h1 : DerivBoundOn k (fun _ => 1) c {x | x.1 < max a 0} := by
    refine .of_eventuallyEq_zero (fun _ _ => zero_le_one) (.of_invariant isOpen_univ hc.contDiffOn
      ((isCompact_Icc (a := b) (b := max a 0)).prod (isCompact_Icc (a := 0) (b := l)))
      (subset_univ _) (S := {x | x.1 ∈ Icc b (max a 0)}) fun x hx =>
        ⟨(0, toIcoDiv hl 0 x.2 * l), ⟨?_, ?_⟩, fun y => ?_⟩) fun x h1 h2 => ?_
    · rw [Prod.fst_sub, sub_zero]
      exact hx
    · have h1 := toIcoMod_mem_Ico hl 0 x.2
      rw [zero_add, toIcoMod, zsmul_eq_mul] at h1
      exact Ico_subset_Icc_self h1
    · have h1 : Function.Periodic (fun t => c (y.1, t)) l := hp y.1
      rw [Prod.add_def, add_zero]
      exact h1.int_mul _ _
    · have h3 : x.1 < b := lt_of_not_ge fun h3 => h2 ⟨h3, le_of_lt h1⟩
      filter_upwards [continuousAt_fst.eventually_lt_const h3] with y hy using h0 y hy
  obtain ⟨D, hD⟩ := h1.exists_bound k le_rfl
  refine ⟨max |C| D, fun x _ => ?_⟩
  rw [mul_one]
  rcases le_or_gt (max a 0) x.1 with h2 | h2
  · refine (ha x.1 ((le_max_left _ _).trans h2) x rfl).trans (.trans ?_ (le_max_left _ _))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_))
    nlinarith [le_max_right a 0]
  · exact (hD x h2).trans (by simp)

include he in
omit hr hp h0 in
/-- **Functions of height and angle** that decay at large heights, in a tube. -/
theorem exists_hasBoundedDerivs_of_hasDecay (hr0 : 0 < r) (hr : r < T.radius) {c : ℝ × ℝ → W}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : EmbeddedContact.Ends.HasDecay δ c)
    (hp : ∀ s t, c (s, t + T.period) = c (s, t)) : ∃ (f : ℝ → Y → W) (s₀ : ℝ),
      HasBoundedDerivs e f ∧ ∀ s (p : ℝ × ℂ), s₀ ≤ s → ‖p.2‖ ≤ r → f s (T p) = c (s, p.1) := by
  obtain ⟨s₀, hs₀⟩ := h.exists_contDiffOn
  obtain ⟨r', hr1, hr2⟩ := exists_between hr
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (s - (s₀ + 1))
  set ψ : ContDiffBump (0 : ℂ) := ⟨r, r', hr0, hr1⟩
  set c' : ℝ × ℝ → W := fun x => χ x.1 • c x
  have h0 (x : ℝ × ℝ) (hx : x.1 < s₀ + 1) : c' x = 0 := by
    simp only [c', χ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have h1 (x : ℝ × ℝ) (hx : s₀ + 2 ≤ x.1) : c' x = c x := by
    simp only [c', χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have hc' : ContDiff ℝ ∞ c' := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : s₀ < x.1
    · exact (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt.smul
        (hs₀.contDiffAt ((EmbeddedContact.Ends.isOpen_lt_fst s₀).mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually_lt_const (show x.1 < s₀ + 1 by linarith)]
        with x hx using h0 x hx
  have h2 (N : ℕ) := derivBoundOn_of_hasDecay hδ (h.congr ((EmbeddedContact.Ends.eventually_lt_fst
    (s₀ + 2)).mono fun x hx => h1 x hx.le)) hc' T.period_pos (fun s t => by simp only [c', hp]) h0 N
  refine ⟨fun s => T.extend fun p => ψ p.2 • c' (s, p.1), s₀ + 2,
    hasBoundedDerivs_extend he T (F := fun x => ψ x.2.2 • c' (x.1, x.2.1)) hr2
      (fun s t z => by simp only [c', hp]) (fun x hx => ?_) ((ψ.contDiff.comp (by fun_prop)).smul
        (hc'.comp (by fun_prop))) fun N => ?_, fun s p hs hp' => ?_⟩
  · rw [ψ.zero_of_le_dist (by simpa using hx.le), zero_smul]
  · have h3 {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
        [NormedSpace ℝ V'] {Φ : V → V'} (hΦ : ContDiff ℝ ∞ Φ)
        (h : DerivBoundOn N (fun _ => 1) Φ univ) (L : ℝ × ℝ × ℂ →L[ℝ] V) :
        DerivBoundOn N (fun _ => 1) (fun x => Φ (L x)) univ :=
      .comp isOpen_univ (subset_univ _) isOpen_univ (subset_univ _) hΦ.contDiffOn
        L.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _) (fun _ _ => zero_le_one) (K := 1)
          (fun _ _ => by simp) h (.fderiv_clm L _)
    simpa using DerivBoundOn.bilinear isOpen_univ (subset_univ _) (.lsmul ℝ ℝ)
      (ψ.contDiff.comp (by fun_prop)).contDiffOn (hc'.comp (by fun_prop)).contDiffOn
        (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
          (h3 ψ.contDiff (.of_hasCompactSupport ψ.contDiff ψ.hasCompactSupport _)
            (.snd ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ)))
          (h3 hc' (h2 N) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
            (.fst ℝ ℝ ℂ ∘L .snd ℝ ℝ (ℝ × ℂ))))
  · have h3 : (ψ : ℂ → ℝ) p.2 = 1 := ψ.one_of_mem_closedBall (by simpa using hp')
    refine (T.extend_apply (fun t z => by simp only [c', hp]) (hp'.trans_lt hr)).trans ?_
    rw [h3, one_smul, h1 (s, p.1) hs]

include he in
omit [T2Space Y] hr hp h0 in
/-- Functions with bounded derivatives, reversed in time. -/
theorem HasBoundedDerivs.comp_neg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : ℝ → Y → W} (hf : HasBoundedDerivs e f) :
    HasBoundedDerivs e fun s => f (-s) := by
  refine ⟨hf.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd), fun l => ?_⟩
  induction l using List.reverseRecOn generalizing f with
  | nil => exact (hf.exists_norm_le []).imp fun C hC t y => hC (-t) y
  | append_singleton l k ih =>
    have h1 : ∃ g : ℝ → Y → W, HasBoundedDerivs e g ∧ (fun s y =>
        VortexSurface.pathDeriv e (fun s => f (-s)) s y (unit k)) = fun s => g (-s) := by
      refine k.cases ⟨_, (hf.pathDeriv he 0).comp he contDiff_neg, ?_⟩ fun i =>
        ⟨_, hf.pathDeriv he i.succ, ?_⟩
      · funext s y
        rw [pathDeriv_unit_zero, pathDeriv_unit_zero]
        exact deriv_comp_neg (fun s => f s y) s
      · funext s y
        rw [pathDeriv_unit_succ, pathDeriv_unit_succ]
    obtain ⟨g, hg, h2⟩ := h1
    rw [pathDerivs_append]
    simp only [pathDerivs, h2]
    exact ih hg

end SeibergWitten.VortexSurface
