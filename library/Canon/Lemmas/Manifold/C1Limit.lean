/-
Chart derivatives of maps converging with their tangent maps.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Limits of tangent maps, read in charts

If maps `h a` tend to `u` with their tangent maps at the vectors over a point `q₀`, then in the
charts at `q₀` and `u q₀` they tend to `u` with their derivatives.

## Main definitions

* `Manifold.TendstoC1At`: convergence with tangent maps at a point.

## Main results

* `Manifold.tendsto_of_tendsto_tangentMap`: the values converge.
* `Manifold.TendstoC1At.tendsto_fderivWithin`: the chart derivatives converge.
* `Manifold.tendsto_tangentMap_slice`: the slices of a `C^n` family are such maps.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Bundle

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {Λ : Type*} {l : Filter Λ} {h : Λ → A → N} {u : A → N} {q₀ : A}

omit [IsManifold IA 1 A] [IsManifold IN 1 N] in
/-- A map differentiable at a point has, in charts, the derivative composed of the three
differentials. -/
theorem hasFDerivWithinAt_extChartAt_comp [IsManifold IA 1 A] [IsManifold IN 1 N] {g : A → N}
    {a₀ : A} {y₀ : N} {z : EA} (hz : z ∈ (extChartAt IA a₀).target)
    (hg : MDifferentiableAt IA IN g ((extChartAt IA a₀).symm z))
    (hy : g ((extChartAt IA a₀).symm z) ∈ (chartAt HN y₀).source) :
    HasFDerivWithinAt (extChartAt IN y₀ ∘ g ∘ (extChartAt IA a₀).symm)
      ((show EN →L[ℝ] EN from
          mfderiv IN 𝓘(ℝ, EN) (extChartAt IN y₀) (g ((extChartAt IA a₀).symm z))).comp
        ((show EA →L[ℝ] EN from mfderiv IA IN g ((extChartAt IA a₀).symm z)).comp
          (show EA →L[ℝ] EA from
            mfderivWithin 𝓘(ℝ, EA) IA (extChartAt IA a₀).symm (range IA) z)))
      (range IA) z :=
  hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((mdifferentiableAt_extChartAt hy).hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hg.hasMFDerivAt.comp_hasMFDerivWithinAt z
        (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt))

omit [IsManifold IA 1 A] in
/-- Maps converging with their tangent maps over a point converge there. -/
theorem tendsto_of_tendsto_tangentMap [IsManifold IA 1 A] {s : Set A} {v : TangentBundle IA A}
    (hlim : Tendsto (fun p : Λ × TangentBundle IA A => tangentMap IA IN (h p.1) p.2)
      (l ×ˢ 𝓝[TotalSpace.proj ⁻¹' s] v) (𝓝 (tangentMap IA IN u v))) (hv : v.2 = 0) :
    Tendsto (fun p : Λ × A => h p.1 p.2) (l ×ˢ 𝓝[s] v.proj) (𝓝 (u v.proj)) := by
  set σ : A → TangentBundle IA A := zeroSection EA (TangentSpace IA)
  have hσ : ContinuousAt σ v.proj := (Bundle.Trivialization.continuous_zeroSection ℝ).continuousAt
  have hσv : σ v.proj = v := by
    obtain ⟨q, w⟩ := v
    exact congrArg (TotalSpace.mk q) hv.symm
  have h1 : Tendsto σ (𝓝[s] v.proj) (𝓝[TotalSpace.proj ⁻¹' s] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hσv ▸ hσ.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun q hq => hq
  exact ((FiberBundle.continuous_proj EN (TangentSpace IN)).tendsto _).comp
    (hlim.comp (tendsto_id.prodMap h1))

variable (IA IN) in
/-- The maps `h a` tend to `u` at `q₀` along `l` with their tangent maps: near `q₀` they are
differentiable, and the images of nearby vectors tend to those of the vectors over `q₀`. -/
def TendstoC1At (l : Filter Λ) (h : Λ → A → N) (u : A → N) (q₀ : A) : Prop :=
  (∃ R ∈ 𝓝 q₀, ∀ᶠ a in l, ∀ q ∈ R, MDifferentiableAt IA IN (h a) q) ∧
    ∀ v : TangentBundle IA A, v.proj = q₀ →
      Tendsto (fun p : Λ × TangentBundle IA A => tangentMap IA IN (h p.1) p.2) (l ×ˢ 𝓝 v)
        (𝓝 (tangentMap IA IN u v))

omit [IsManifold IA 1 A] in
/-- The values converge. -/
theorem TendstoC1At.tendsto [IsManifold IA 1 A] (H : TendstoC1At IA IN l h u q₀) :
    Tendsto (fun p : Λ × A => h p.1 p.2) (l ×ˢ 𝓝 q₀) (𝓝 (u q₀)) := by
  have := tendsto_of_tendsto_tangentMap (s := univ) (v := (⟨q₀, 0⟩ : TangentBundle IA A))
    (by simpa using H.2 ⟨q₀, 0⟩ rfl) rfl
  simpa using this

omit [IsManifold IA 1 A] in
/-- The values converge, read in the chart of the domain. -/
theorem TendstoC1At.tendsto_comp_symm [IsManifold IA 1 A] (H : TendstoC1At IA IN l h u q₀) :
    Tendsto (fun p : Λ × EA => h p.1 ((extChartAt IA q₀).symm p.2))
      (l ×ˢ 𝓝[range IA] (extChartAt IA q₀ q₀)) (𝓝 (u q₀)) := by
  refine H.tendsto.comp (tendsto_id.prodMap ?_)
  have := (continuousAt_extChartAt_symm (I := IA) q₀).tendsto
  rw [(extChartAt IA q₀).left_inv (mem_extChartAt_source q₀)] at this
  exact this.mono_left nhdsWithin_le_nhds

variable [FiniteDimensional ℝ EA]

/-- Maps converging with their tangent maps over `q₀` converge there with their derivatives in
charts. -/
theorem TendstoC1At.tendsto_fderivWithin (H : TendstoC1At IA IN l h u q₀) :
    (∀ᶠ p : Λ × EA in l ×ˢ 𝓝[range IA] (extChartAt IA q₀ q₀),
      HasFDerivWithinAt (extChartAt IN (u q₀) ∘ h p.1 ∘ (extChartAt IA q₀).symm)
        (fderivWithin ℝ (extChartAt IN (u q₀) ∘ h p.1 ∘ (extChartAt IA q₀).symm) (range IA) p.2)
        (range IA) p.2) ∧
    Tendsto (fun p : Λ × EA =>
        fderivWithin ℝ (extChartAt IN (u q₀) ∘ h p.1 ∘ (extChartAt IA q₀).symm) (range IA) p.2)
      (l ×ˢ 𝓝[range IA] (extChartAt IA q₀ q₀))
      (𝓝 (show EA →L[ℝ] EN from mfderiv IA IN u q₀)) := by
  obtain ⟨⟨R, hR, hd⟩, hlim⟩ := H
  set z₀ := extChartAt IA q₀ q₀ with hz₀
  set α := extChartAt IA q₀ with hα
  set T := trivializationAt EA (TangentSpace IA) q₀ with hT
  set T' := trivializationAt EN (TangentSpace IN) (u q₀) with hT'
  have hα0 : α.symm z₀ = q₀ := α.left_inv (mem_extChartAt_source q₀)
  have hsymm : Tendsto α.symm (𝓝[range IA] z₀) (𝓝 q₀) := by
    have := (continuousAt_extChartAt_symm (I := IA) q₀).tendsto
    rw [hα0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have htgt : α.target ∈ 𝓝[range IA] z₀ := extChartAt_target_mem_nhdsWithin q₀
  -- the vector with coordinates `e` over a nearby point
  have hvec : ∀ e : EA, Tendsto (fun z => T.toOpenPartialHomeomorph.symm (α.symm z, e))
      (𝓝[range IA] z₀) (𝓝 (T.toOpenPartialHomeomorph.symm (q₀, e))) := fun e => by
    refine (T.toOpenPartialHomeomorph.continuousAt_symm ?_).tendsto.comp
      (hsymm.prodMk_nhds tendsto_const_nhds)
    exact T.mem_target.2 (mem_baseSet_trivializationAt EA _ q₀)
  have hproj : ∀ e : EA, (T.toOpenPartialHomeomorph.symm (q₀, e)).proj = q₀ := fun e =>
    T.proj_symm_apply' (mem_baseSet_trivializationAt EA _ q₀)
  have hpush : ∀ e : EA, Tendsto
      (fun p : Λ × EA => tangentMap IA IN (h p.1) (T.toOpenPartialHomeomorph.symm (α.symm p.2, e)))
      (l ×ˢ 𝓝[range IA] z₀) (𝓝 (tangentMap IA IN u (T.toOpenPartialHomeomorph.symm (q₀, e)))) :=
    fun e => (hlim _ (hproj e)).comp (tendsto_id.prodMap (hvec e))
  have hbase : T'.source ∈ 𝓝 (tangentMap IA IN u (T.toOpenPartialHomeomorph.symm (q₀, 0))) := by
    refine T'.open_source.mem_nhds (T'.mem_source.2 ?_)
    show u (T.toOpenPartialHomeomorph.symm (q₀, 0)).proj ∈ _
    rw [hproj]
    exact mem_baseSet_trivializationAt EN _ (u q₀)
  have hgood : ∀ᶠ p : Λ × EA in l ×ˢ 𝓝[range IA] z₀,
      MDifferentiableAt IA IN (h p.1) (α.symm p.2) ∧ p.2 ∈ α.target ∧
        h p.1 (α.symm p.2) ∈ (chartAt HN (u q₀)).source := by
    filter_upwards [(hd.prod_mk (hsymm.eventually hR)).mono fun p hp => hp.1 _ hp.2,
      (eventually_of_mem (univ_mem : univ ∈ l) fun _ _ => trivial).prod_mk htgt,
      (hpush 0).eventually hbase] with p hp hp' hp''
    refine ⟨hp, hp'.2, ?_⟩
    have := T'.mem_source.1 hp''
    rwa [show (tangentMap IA IN (h p.1) (T.toOpenPartialHomeomorph.symm (α.symm p.2, 0))).proj =
      h p.1 (α.symm p.2) from congrArg (h p.1) (T.proj_symm_apply' (by
        rw [hT, TangentBundle.trivializationAt_baseSet, ← extChartAt_source IA]
        exact α.map_target hp'.2))] at this
  have hdiff : ∀ᶠ p : Λ × EA in l ×ˢ 𝓝[range IA] z₀,
      DifferentiableWithinAt ℝ (extChartAt IN (u q₀) ∘ h p.1 ∘ α.symm) (range IA) p.2 :=
    hgood.mono fun p hp =>
      (hasFDerivWithinAt_extChartAt_comp hp.2.1 hp.1 hp.2.2).differentiableWithinAt
  refine ⟨hdiff.mono fun p hp => hp.hasFDerivWithinAt, ?_⟩
  have happ : ∀ e : EA, Tendsto (fun p : Λ × EA =>
      fderivWithin ℝ (extChartAt IN (u q₀) ∘ h p.1 ∘ α.symm) (range IA) p.2 e)
      (l ×ˢ 𝓝[range IA] z₀) (𝓝 ((show EA →L[ℝ] EN from mfderiv IA IN u q₀) e)) := fun e => by
    have hsrc : tangentMap IA IN u (T.toOpenPartialHomeomorph.symm (q₀, e)) ∈ T'.source := by
      refine T'.mem_source.2 ?_
      show u (T.toOpenPartialHomeomorph.symm (q₀, e)).proj ∈ _
      rw [hproj]
      exact mem_baseSet_trivializationAt EN _ (u q₀)
    have h1 := ((continuous_snd.continuousAt.comp (T'.continuousAt hsrc)).tendsto).comp (hpush e)
    -- the coordinate of the pushed vector
    have hmem : q₀ ∈ (chartAt HA q₀).source := mem_chart_source HA q₀
    have hsymmL : ∀ q ∈ (chartAt HA q₀).source,
        T.toOpenPartialHomeomorph.symm (q, e) = ⟨q, T.symmL ℝ q e⟩ := fun q hq => by
      rw [T.symmL_apply hq, ← T.mk_symm hq]
    have hcoord : ∀ y ∈ (chartAt HN (u q₀)).source, ∀ w : TangentSpace IN y,
        (T' ⟨y, w⟩).2 = mfderiv IN 𝓘(ℝ, EN) (extChartAt IN (u q₀)) y w := fun y hy w => by
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
      exact (congrFun (T'.coe_linearMapAt_of_mem (R := ℝ) hy) w).symm
    have hval : (T' (tangentMap IA IN u (T.toOpenPartialHomeomorph.symm (q₀, e)))).2 =
        (show EA →L[ℝ] EN from mfderiv IA IN u q₀) e := by
      rw [hsymmL q₀ hmem, TangentBundle.symmL_trivializationAt hmem]
      exact (hcoord _ (mem_chart_source HN (u q₀)) _).trans
        ((DFunLike.congr_fun (mfderiv_extChartAt_self (I := IN) (x := u q₀)) _).trans
          (congrArg (mfderiv IA IN u q₀)
            (DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := IA) (x := q₀)) e)))
    have hval' : ∀ᶠ p : Λ × EA in l ×ˢ 𝓝[range IA] z₀,
        (T' (tangentMap IA IN (h p.1) (T.toOpenPartialHomeomorph.symm (α.symm p.2, e)))).2 =
          fderivWithin ℝ (extChartAt IN (u q₀) ∘ h p.1 ∘ α.symm) (range IA) p.2 e := by
      filter_upwards [hgood] with p hp
      have hq : α.symm p.2 ∈ (chartAt HA q₀).source := by
        rw [← extChartAt_source IA]; exact α.map_target hp.2.1
      rw [hsymmL _ hq, TangentBundle.symmL_trivializationAt hq, α.right_inv hp.2.1,
        (hasFDerivWithinAt_extChartAt_comp hp.2.1 hp.1 hp.2.2).fderivWithin
          (IA.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range q₀ hp.2.1))]
      exact hcoord _ hp.2.2 _
    rw [← hval]
    exact h1.congr' hval'
  let e : (EA →L[ℝ] EN) ≃L[ℝ] Fin (Module.finrank ℝ EA) → EN :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : EN ≃L[ℝ] EN)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.2 fun i => happ _

omit [IsManifold IA 1 A] [FiniteDimensional ℝ EA] in
/-- Uniform form: on a small piece of the model about the centre the chart derivatives are
within `ε` of the limit. -/
theorem TendstoC1At.eventually_norm_fderivWithin_sub_le [IsManifold IA 1 A]
    [FiniteDimensional ℝ EA] (H : TendstoC1At IA IN l h u q₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ a in l,
      ∀ z ∈ Metric.closedBall (extChartAt IA q₀ q₀) r ∩ range IA,
        HasFDerivWithinAt (extChartAt IN (u q₀) ∘ h a ∘ (extChartAt IA q₀).symm)
          (fderivWithin ℝ (extChartAt IN (u q₀) ∘ h a ∘ (extChartAt IA q₀).symm) (range IA) z)
          (range IA) z ∧
        ‖fderivWithin ℝ (extChartAt IN (u q₀) ∘ h a ∘ (extChartAt IA q₀).symm) (range IA) z -
          (show EA →L[ℝ] EN from mfderiv IA IN u q₀)‖ ≤ ε := by
  obtain ⟨h1, h2⟩ := H.tendsto_fderivWithin
  obtain ⟨pa, hpa, pz, hpz, hp⟩ :=
    eventually_prod_iff.1 (h1.and (Metric.tendsto_nhds.1 h2 ε hε))
  obtain ⟨δ, hδ, hδz⟩ := Metric.mem_nhdsWithin_iff.1 hpz
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  filter_upwards [hpa] with a ha z hz
  obtain ⟨hz1, hz2⟩ := hp ha (hδz ⟨Metric.closedBall_subset_ball hr.2 hz.1, hz.2⟩)
  rw [dist_eq_norm] at hz2
  exact ⟨hz1, hz2.le⟩

omit [IsManifold IA 1 A] [FiniteDimensional ℝ EA] in
/-- The slices of a `C^n` family tend to one of them with their tangent maps. -/
theorem tendsto_tangentMap_slice [IsManifold IA 1 A] {EP : Type*} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] {G : EP → A → N} {n : ℕ∞ω}
    (hG : ContMDiff (𝓘(ℝ, EP).prod IA) IN n (uncurry G)) (hn : 1 ≤ n) (p₀ : EP)
    (v : TangentBundle IA A) :
    Tendsto (fun p : EP × TangentBundle IA A => tangentMap IA IN (G p.1) p.2)
      (𝓝 p₀ ×ˢ 𝓝 v) (𝓝 (tangentMap IA IN (G p₀) v)) := by
  let κ : EP × TangentBundle IA A → TangentBundle (𝓘(ℝ, EP).prod IA) (EP × A) := fun p =>
    (equivTangentBundleProd 𝓘(ℝ, EP) EP IA A).symm (⟨p.1, 0⟩, p.2)
  have hκ : Continuous κ :=
    contMDiff_equivTangentBundleProd_symm (n := 0).continuous.comp
      (((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_fst).prodMk continuous_snd)
  have heq : ∀ p : EP × TangentBundle IA A,
      tangentMap IA IN (G p.1) p.2 =
        tangentMap (𝓘(ℝ, EP).prod IA) IN (uncurry G) (κ p) := fun p => by
    have hG1 : MDifferentiable (𝓘(ℝ, EP).prod IA) IN (uncurry G) :=
      hG.mdifferentiable (fun hc => by simp [hc] at hn)
    have h1 := tangentMap_comp_at (f := fun y : A => (p.1, y)) (g := uncurry G) (I := IA)
      (I' := 𝓘(ℝ, EP).prod IA) (I'' := IN) p.2 (hG1 _)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    refine h1.trans (congrArg _ ?_)
    rw [tangentMap_prod_right]
    rfl
  simp only [heq]
  rw [← nhds_prod_eq, heq (p₀, v)]
  exact ((hG.continuous_tangentMap hn).comp hκ).tendsto (p₀, v)

omit [IsManifold IA 1 A] [FiniteDimensional ℝ EA] in
/-- Reindexing keeps the convergence. -/
theorem TendstoC1At.comp_tendsto [IsManifold IA 1 A] {Λ' : Type*} {l' : Filter Λ'} {φ : Λ' → Λ}
    (H : TendstoC1At IA IN l h u q₀) (hφ : Tendsto φ l' l) :
    TendstoC1At IA IN l' (h ∘ φ) u q₀ :=
  ⟨H.1.imp fun _ hR => ⟨hR.1, hφ.eventually hR.2⟩,
    fun v hv => (H.2 v hv).comp (hφ.prodMap tendsto_id)⟩

omit [IsManifold IA 1 A] [FiniteDimensional ℝ EA] in
/-- The slices of a `C^n` family converge at every point. -/
theorem tendstoC1At_slice [IsManifold IA 1 A] {EP : Type*} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] {G : EP → A → N} {n : ℕ∞ω}
    (hG : ContMDiff (𝓘(ℝ, EP).prod IA) IN n (uncurry G)) (hn : 1 ≤ n) (p₀ : EP) (q₀ : A) :
    TendstoC1At IA IN (𝓝 p₀) G (G p₀) q₀ := by
  refine ⟨⟨univ, univ_mem, Eventually.of_forall fun a q _ => ?_⟩,
    fun v _ => tendsto_tangentMap_slice hG hn p₀ v⟩
  exact ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
    (fun hc => by simp [hc] at hn)) q

end Manifold
