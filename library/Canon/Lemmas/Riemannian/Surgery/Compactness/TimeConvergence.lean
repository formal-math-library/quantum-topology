/-
Convergence with all space derivatives of families in time, and the equation of a limit.
-/
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.TimeArzelaAscoli
import Canon.Lemmas.Riemannian.Surgery.Compactness.UniformBootstrap

/-!
# Passing to the limit in an evolution equation

* `SmoothLimit.hasDerivWithinAt_of_interior`: a derivative at the interior points that is
  continuous at a point of the interval is the derivative there.
* `SmoothLimit.tendstoNear_slices`: uniform convergence of all space derivatives on compact pieces
  of space-time is convergence with all derivatives of the slices, jointly in the index and time.
* `SmoothLimit.hasDerivWithinAt_limit`: the time derivatives of the space derivatives of a limit.
-/

open Set Filter Metric Topology
open scoped ContDiff Uniformity
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 3

namespace SmoothLimit

/-- A function continuous on an interval whose derivative at the interior points tends to its
value at a point of the interval has that derivative there. -/
theorem hasDerivWithinAt_of_interior {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f R : ℝ → X} {b T t : ℝ} (hbT : b < T) (hc : ContinuousOn f (Icc b T))
    (hd : ∀ s ∈ Ioo b T, HasDerivAt f (R s) s) (ht : t ∈ Icc b T)
    (hR : ContinuousWithinAt R (Icc b T) t) : HasDerivWithinAt f (R t) (Icc b T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hR'⟩ := Metric.continuousWithinAt_iff.1 hR ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ / 2, half_pos hδ, fun {s} hs hsI => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs
  set b' := max b (t - δ / 2) with hb'
  set T' := min T (t + δ / 2) with hT'
  have hb'T' : b' < T' := max_lt (lt_min hbT (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  have hsub : Icc b' T' ⊆ Icc b T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hd' : ∀ r ∈ Ioo b' T', HasDerivAt (fun r => f r - (r - t) • R t) (R r - R t) r :=
    fun r hr => by
      refine ((hd r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩).sub
        (((hasDerivAt_id r).sub_const t).smul_const (R t))).congr_deriv ?_
      simp
  have h := norm_sub_le_of_hasDerivAt_interior (f := fun r => f r - (r - t) • R t)
    (f' := fun r => R r - R t) (C := ε) hb'T'
    ((hc.mono hsub).sub (((continuous_id.sub continuous_const).smul continuous_const).continuousOn))
    hd' (fun r hr => by
      have hdist : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(le_max_right b (t - δ / 2)).trans_lt hr.1,
          hr.2.trans_le (min_le_right T (t + δ / 2))]
      have := hR' (hsub (Ioo_subset_Icc_self hr)) hdist
      rw [dist_eq_norm] at this
      exact this.le)
    (show t ∈ Icc b' T' from ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩)
    (show s ∈ Icc b' T' from ⟨max_le hsI.1 (by linarith), le_min hsI.2 (by linarith)⟩)
  simpa [Real.norm_eq_abs, sub_right_comm] using h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {I : Set ℝ}
  {f : ℕ → ℝ → E → F} {g : ℝ → E → F}

/-- Where all space derivatives converge uniformly on compact pieces of space-time, the slices
converge with all derivatives, jointly in the index and the time. -/
theorem tendstoNear_slices (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hf : ∀ b T, b < T → Icc b T ⊆ I →
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f k)) (Icc b T ×ˢ U))
    (hg : ∀ t ∈ I, ContDiffOn ℝ ∞ (g t) U)
    (hc : ∀ l, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ l (g p.1) p.2) (I ×ˢ U))
    (hu : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ U, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × E) => iteratedFDeriv ℝ l (f k p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (g p.1) p.2) atTop (Icc b T ×ˢ K))
    {t : ℝ} (ht : t ∈ I) {x : E} (hx : x ∈ U) :
    TendstoNear (atTop ×ˢ 𝓝[I] t) (fun q : ℕ × ℝ => f q.1 q.2) (g t) x ∧
      TendstoNear (𝓝[I] t) g (g t) x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨b, T, hbT, htI, hsub, hnhds⟩ := exists_Icc_mem_nhdsWithin hI hI' ht
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set V := ball x r
  have hVU : V ⊆ U := ball_subset_closedBall.trans hrU
  have hgV : ∀ s ∈ Icc b T, ContDiffOn ℝ ∞ (g s) V := fun s hs => (hg s (hsub hs)).mono hVU
  have hsub' : ∀ {s : ℝ} {h : E → F}, ContDiffOn ℝ ∞ h V → s ∈ Icc b T → ∀ j, ∀ z ∈ V,
      iteratedFDeriv ℝ j (h - g s) z = iteratedFDeriv ℝ j h z - iteratedFDeriv ℝ j (g s) z :=
    fun {s h} hh hs j z hz => iteratedFDeriv_sub_apply
      ((hh.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast le_top))
      (((hgV s hs).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast le_top))
  -- the limit family is uniformly continuous in time on the compact piece
  have huc : ∀ j, ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, s ∈ Icc b T ∧ ∀ z ∈ V,
      ‖iteratedFDeriv ℝ j (g s) z - iteratedFDeriv ℝ j (g t) z‖ < ε := by
    intro j ε hε
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod (isCompact_closedBall x r)).uniformContinuousOn_of_continuous
        ((hc j).mono (prod_mono hsub hrU))) ε hε
    filter_upwards [hnhds, nhdsWithin_le_nhds (ball_mem_nhds t hδ)] with s hs hst
    refine ⟨hs, fun z hz => ?_⟩
    have := hδε (s, z) ⟨hs, ball_subset_closedBall hz⟩ (t, z) ⟨htI, ball_subset_closedBall hz⟩
      (by simpa [Prod.dist_eq, hδ] using hst)
    rwa [dist_eq_norm] at this
  constructor
  · refine ⟨V, isOpen_ball, mem_ball_self hr, ?_, hgV t htI, fun k j _ ε hε => ?_⟩
    · filter_upwards [(hf b T hbT hsub).prod_mk hnhds] with q hq
      exact hq.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hq.2, hVU hz⟩
    · filter_upwards [((hf b T hbT hsub).and (Metric.tendstoUniformlyOn_iff.1
          (hu b T hbT hsub _ hrU (isCompact_closedBall x r) j) (ε / 2) (half_pos hε))).prod_mk
          (huc j (ε / 2) (half_pos hε))] with q hq z hz
      obtain ⟨⟨hsm, hk⟩, hs, hgs⟩ := hq
      have hfs : ContDiffOn ℝ ∞ (f q.1 q.2) V :=
        hsm.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨hs, hVU hz⟩
      have h1 := hk (q.2, z) ⟨hs, ball_subset_closedBall hz⟩
      rw [dist_eq_norm, norm_sub_rev] at h1
      rw [hsub' hfs htI j z hz]
      linarith [hgs z hz, norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ j (f q.1 q.2) z)
        (iteratedFDeriv ℝ j (g q.2) z) (iteratedFDeriv ℝ j (g t) z)]
  · refine ⟨V, isOpen_ball, mem_ball_self hr, hnhds |> fun h => eventually_of_mem h hgV,
      hgV t htI, fun k j _ ε hε => ?_⟩
    filter_upwards [huc j ε hε] with s hs z hz
    rw [hsub' (hgV s hs.1) htI j z hz]
    exact hs.2 z hz

/-- **The equation of the limit.**  If the space derivatives of the approximations have time
derivatives converging, jointly in index and time, to a function continuous in time, that function
gives the time derivatives of the space derivatives of the limit. -/
theorem hasDerivWithinAt_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a r : ℕ → ℝ → X} {A R : ℝ → X} (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hA : ContinuousOn A I) (hR : ContinuousOn R I)
    (ha : ∀ t ∈ I, Tendsto (fun k => a k t) atTop (𝓝 (A t)))
    (hd : ∀ b T, b < T → Icc b T ⊆ I →
      ∀ᶠ k in atTop, ∀ s ∈ Ioo b T, HasDerivAt (a k) (r k s) s)
    (hr : ∀ t ∈ I, Tendsto (fun q : ℕ × ℝ => r q.1 q.2) (atTop ×ˢ 𝓝[I] t) (𝓝 (R t)))
    {t : ℝ} (ht : t ∈ I) : HasDerivWithinAt A (R t) I t := by
  obtain ⟨b, T, hbT, htI, hsub, hnhds⟩ := exists_Icc_mem_nhdsWithin hI hI' ht
  have hIoo : Ioo b T ⊆ I := Ioo_subset_Icc_self.trans hsub
  refine (hasDerivWithinAt_of_interior hbT (hA.mono hsub) (fun s hs => ?_) htI
    ((hR t ht).mono hsub)).mono_of_mem_nhdsWithin hnhds
  refine hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioo
    (fun u hu s' hs' => ?_) (hd b T hbT hsub) (fun s' hs' => ha s' (hIoo hs')) hs
  have hn : 𝓝[Ioo b T] s' ≤ 𝓝[I] s' := nhdsWithin_mono _ hIoo
  have h1 : Tendsto (fun q : ℕ × ℝ => (R q.2, r q.1 q.2)) (atTop ×ˢ 𝓝[Ioo b T] s')
      (𝓤 X) :=
    (((hR s' (hIoo hs')).tendsto.comp ((tendsto_snd (f := atTop (α := ℕ))).mono_right hn)).prodMk_nhds
      ((hr s' (hIoo hs')).mono_left (prod_mono le_rfl hn))).mono_right (nhds_le_uniformity _)
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h1.eventually hu)
  exact ⟨{y | q y}, hq, hp.mono fun k hk y hy => hpq hk hy⟩

end SmoothLimit
