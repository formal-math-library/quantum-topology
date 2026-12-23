import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Expanded
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Sheets
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Shift
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window

/-!
# Properties of a cobordism that shifts tending to zero keep

Along shifts tending to zero, tangent vectors of the moved surface tend to tangent vectors; hence
being regular, and being immersed by a linear map or carried injectively by one, are properties
that hold near a point as soon as they hold at it.

## Main definitions

* `heightTimeCLM`, `radialTime`: the linear maps in the conditions of a window.

## Main statements

* `LinkCobordism.eventually_forall_eq_zero`, `LinkCobordism.eventually_not_horizontal`,
  `LinkCobordism.eventually_injOn`, `LinkCobordism.eventually_forall_eq`;
* `LinkCobordism.exists_size_forall`: properties that hold in the limit hold for small shifts.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

namespace Canon

/-- The linear map to the height and the time. -/
def heightTimeCLM : SpaceTime →L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
    (ContinuousLinearMap.snd ℝ _ ℝ)

/-- At a point, half the differential of the squared distance of the shadow from `c`, with the
time. -/
def radialTime (c : ℝ × ℝ) (p : SpaceTime) : SpaceTime →L[ℝ] ℝ × ℝ :=
  (((p.1 0 - c.1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
    (p.1 1 - c.2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)

@[simp] lemma heightTimeCLM_apply (v : SpaceTime) : heightTimeCLM v = (v.1 2, v.2) := rfl

@[simp] lemma radialTime_apply (c : ℝ × ℝ) (p v : SpaceTime) :
    radialTime c p v = ((p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1, v.2) := by
  simp [radialTime]

/-- The radial map depends continuously on the point. -/
lemma continuous_radialTime (c : ℝ × ℝ) : Continuous (radialTime c) := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [radialTime_apply]
  fun_prop

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- No vertical tangent: the shadow and the time immerse the plane. -/
theorem hasNoVerticalTangent_iff {p : SpaceTime} :
    T.HasNoVerticalTangent p ↔ ∀ v ∈ tangentSpan T.carrier p, shadowTime v = 0 → v = 0 := by
  simp [HasNoVerticalTangent, and_comm (a := shadowPoint _ = 0)]

/-- No level tangent: the height and the time immerse the plane. -/
theorem hasNoLevelTangent_iff {p : SpaceTime} :
    T.HasNoLevelTangent p ↔ ∀ v ∈ tangentSpan T.carrier p, heightTimeCLM v = 0 → v = 0 := by
  simp [HasNoLevelTangent, and_comm (a := (_ : SpaceTime).1 2 = 0)]

variable {w : ℕ → SpaceTime → SpaceTime} {δ : ℕ → ℝ} {x : ℕ → SpaceTime} {p : SpaceTime}

/-- Moved points of a convergent sequence converge to the same point. -/
theorem tendsto_add_shift (hw : ∀ m, IsSmallShift (δ m) (w m)) (hδ : Tendsto δ atTop (𝓝 0))
    (hxp : Tendsto x atTop (𝓝 p)) : Tendsto (fun m => x m + w m (x m)) atTop (𝓝 p) := by
  simpa using hxp.add (squeeze_zero_norm (fun m => (hw m).norm_le (x m)) hδ)

/-- A limit of tangent vectors of moved surfaces is tangent. -/
theorem mem_tangentSpan_of_tendsto_shift (hw : ∀ m, IsSmallShift (δ m) (w m))
    (hδ : Tendsto δ atTop (𝓝 0)) (hx : ∀ m, x m ∈ T.carrier) (hxp : Tendsto x atTop (𝓝 p))
    {v : ℕ → SpaceTime} {u : SpaceTime}
    (hv : ∀ᶠ m in atTop,
      v m ∈ tangentSpan ((fun q => q + w m q) '' T.carrier) (x m + w m (x m)))
    (hvu : Tendsto v atTop (𝓝 u)) : u ∈ tangentSpan T.carrier p := by
  classical
  have hhalf : ∀ᶠ m in atTop, δ m ≤ 1 / 2 :=
    hδ.eventually (eventually_le_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.and hhalf)
  have : ∀ m, ∃ z ∈ tangentSpan T.carrier (x (m + N)),
      z + fderiv ℝ (w (m + N)) (x (m + N)) z = v (m + N) := fun m => by
    obtain ⟨h1, h2⟩ := hN (m + N) (by omega)
    exact ((hw _).mem_tangentSpan_image_iff h2).1 h1
  choose z hz hzv using this
  have hshift := tendsto_add_atTop_nat N
  refine T.mem_tangentSpan_of_tendsto (fun m => hx (m + N)) (hxp.comp hshift) hz ?_
  have hle : ∀ m, ‖z m‖ ≤ 2 * ‖v (m + N)‖ := fun m => by
    have h2 := (hN (m + N) (by omega)).2
    have h3 := ((fderiv ℝ (w (m + N)) (x (m + N))).le_of_opNorm_le
      (((hw _).norm_fderiv_le _).trans h2) (z m))
    have h4 := norm_sub_le (v (m + N)) (fderiv ℝ (w (m + N)) (x (m + N)) (z m))
    rw [← eq_sub_of_add_eq (hzv m)] at h4
    linarith
  have h0 : Tendsto (fun m => fderiv ℝ (w (m + N)) (x (m + N)) (z m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ((fderiv ℝ (w (m + N)) (x (m + N))).le_opNorm _).trans
      (mul_le_mul ((hw _).norm_fderiv_le _) (hle m) (norm_nonneg _) (hw _).nonneg)) ?_
    simpa using (hδ.comp hshift).mul ((hvu.comp hshift).norm.const_mul 2)
  have := (hvu.comp hshift).sub h0
  rw [sub_zero] at this
  exact this.congr fun m => (eq_sub_of_add_eq (hzv m)).symm

/-- A family of linear maps that immerses the plane at the limit immerses the moved planes. -/
theorem eventually_forall_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : SpaceTime → SpaceTime →L[ℝ] G} (hf : Continuous f)
    (hw : ∀ m, IsSmallShift (δ m) (w m)) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : ∀ m, x m ∈ T.carrier) (hxp : Tendsto x atTop (𝓝 p))
    (hinj : ∀ v ∈ tangentSpan T.carrier p, f p v = 0 → v = 0) :
    ∀ᶠ m in atTop, ∀ v ∈ tangentSpan ((fun q => q + w m q) '' T.carrier) (x m + w m (x m)),
      f (x m + w m (x m)) v = 0 → v = 0 := by
  by_contra hne
  simp only [not_eventually, not_forall, exists_prop] at hne
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne
  choose v hv hfv hv0 using hφ'
  set u := fun m => ‖v m‖⁻¹ • v m
  obtain ⟨u₀, hu₀, ψ, hψ, hlim⟩ := (isCompact_sphere (0 : SpaceTime) 1).tendsto_subseq
    (x := u) fun m => by simp [u, norm_smul, norm_ne_zero_iff.2 (hv0 m)]
  have hφψ := hφ.comp hψ
  have hmoved := tendsto_add_shift (fun m => hw (φ (ψ m))) (hδ.comp hφψ.tendsto_atTop)
    (hxp.comp hφψ.tendsto_atTop)
  have hmem := T.mem_tangentSpan_of_tendsto_shift (fun m => hw (φ (ψ m)))
    (hδ.comp hφψ.tendsto_atTop) (fun m => hx (φ (ψ m))) (hxp.comp hφψ.tendsto_atTop)
    (Eventually.of_forall fun m => Submodule.smul_mem _ ‖v (ψ m)‖⁻¹ (hv (ψ m))) hlim
  have hzero : f p u₀ = 0 := by
    refine tendsto_nhds_unique ((isBoundedBilinearMap_apply.continuous.tendsto (f p, u₀)).comp
      (((hf.tendsto p).comp hmoved).prodMk_nhds hlim)) ?_
    refine tendsto_const_nhds.congr fun m => ?_
    simp [u, hfv (ψ m)]
  simp [hinj u₀ hmem hzero] at hu₀

/-- Near a point that is not critical the moved surfaces have no critical points. -/
theorem eventually_not_horizontal (hw : ∀ m, IsSmallShift (δ m) (w m))
    (hδ : Tendsto δ atTop (𝓝 0)) (hx : ∀ m, x m ∈ T.carrier) (hxp : Tendsto x atTop (𝓝 p))
    (hp : ¬ T.IsCriticalPoint p) :
    ∀ᶠ m in atTop, ∃ v ∈ tangentSpan ((fun q => q + w m q) '' T.carrier) (x m + w m (x m)),
      v.2 ≠ 0 := by
  have hpS : p ∈ T.carrier := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
  simp only [IsCriticalPoint, not_and, not_forall, exists_prop] at hp
  obtain ⟨v, hv, hv2⟩ := hp hpS
  obtain ⟨u, hu, hlim⟩ := T.exists_tendsto_tangentSpan hpS hx hxp hv
  have h0 : Tendsto (fun m => fderiv ℝ (w m) (x m) (u m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => (fderiv ℝ (w m) (x m)).le_of_opNorm_le
      ((hw m).norm_fderiv_le _) _) ?_
    simpa using hδ.mul hlim.norm
  have hsum : Tendsto (fun m => (u m + fderiv ℝ (w m) (x m) (u m)).2) atTop (𝓝 v.2) := by
    simpa [Function.comp_def] using (continuous_snd.tendsto _).comp (hlim.add h0)
  filter_upwards [hδ.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hsum.eventually_ne hv2] with m hm hm2
  exact ⟨_, ((hw m).mem_tangentSpan_image_iff hm).2 ⟨u m, hu m, rfl⟩, hm2⟩

/-- A linear map that immerses the plane at a point carries the moved surfaces injectively near
it. -/
theorem eventually_injOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SpaceTime →L[ℝ] G) (hw : ∀ m, IsSmallShift (δ m) (w m)) (hδ : Tendsto δ atTop (𝓝 0))
    (hp : p ∈ T.carrier) (hinj : ∀ v ∈ tangentSpan T.carrier p, g v = 0 → v = 0) :
    ∃ r > 0, ∀ᶠ m in atTop, InjOn (fun q => g (q + w m q)) (T.carrier ∩ ball p r) := by
  obtain ⟨r, hr, κ, ε, hε, hκ⟩ := (T.isExpandedNear_of_tangentSpan hp g.contDiff
    (by simpa using hinj)).exists_displaced g.contDiff
  refine ⟨r, hr, ?_⟩
  filter_upwards [hδ.eventually (eventually_le_nhds (show (0 : ℝ) < min ε (1 / 2) by positivity))]
    with m hm
  intro q hq q' hq' heq
  refine (hw m).injective (hm.trans (min_le_right _ _)) (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
  simpa [show g (q + w m q) = g (q' + w m q') from heq] using
    hκ (w m) (fun y => ((hw m).norm_le y).trans (hm.trans (min_le_left _ _)))
      (fun y y' => ((hw m).norm_sub_le y y').trans
        (mul_le_mul_of_nonneg_right (hm.trans (min_le_left _ _)) (norm_nonneg _))) q hq q' hq'

/-- A linear map that immerses the plane at a point, and takes its value at no other point of the
surface, takes the value at a moved point near it at no other moved point. -/
theorem eventually_forall_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SpaceTime →L[ℝ] G) (hw : ∀ m, IsSmallShift (δ m) (w m)) (hδ : Tendsto δ atTop (𝓝 0))
    (hx : ∀ m, x m ∈ T.carrier) (hxp : Tendsto x atTop (𝓝 p))
    (hinj : ∀ v ∈ tangentSpan T.carrier p, g v = 0 → v = 0)
    (honly : ∀ q ∈ T.carrier, g q = g p → q = p) :
    ∀ᶠ m in atTop, ∀ y ∈ T.carrier, g (x m + w m (x m)) = g (y + w m y) → x m = y := by
  by_contra hne
  simp only [not_eventually, not_forall, exists_prop] at hne
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hne
  choose y hy heq hxy using hφ'
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := T.isCompact.tendsto_subseq hy
  have hφψ := hφ.comp hψ
  have hwψ : ∀ m, IsSmallShift (δ (φ (ψ m))) (w (φ (ψ m))) := fun m => hw _
  have hx' := hxp.comp hφψ.tendsto_atTop
  have hqp : g q = g p := tendsto_nhds_unique
    ((g.continuous.tendsto q).comp (tendsto_add_shift hwψ (hδ.comp hφψ.tendsto_atTop) hlim))
    (((g.continuous.tendsto p).comp (tendsto_add_shift hwψ (hδ.comp hφψ.tendsto_atTop) hx')).congr
      fun m => heq (ψ m))
  obtain rfl := honly q hq hqp
  obtain ⟨r, hr, hev⟩ := T.eventually_injOn g hwψ (hδ.comp hφψ.tendsto_atTop) hq hinj
  obtain ⟨m, hm, h1, h2⟩ := (hev.and ((hx'.eventually (ball_mem_nhds q hr)).and
    (hlim.eventually (ball_mem_nhds q hr)))).exists
  exact hxy (ψ m) (hm ⟨hx _, h1⟩ ⟨hy _, h2⟩ (heq (ψ m)))

/-- What holds in every limit over a closed set holds near the set for all small shifts. -/
theorem exists_size_forall {A : Set SpaceTime} (hA : IsClosed A)
    {P : (SpaceTime → SpaceTime) → SpaceTime → Prop}
    (hP : ∀ (δ : ℕ → ℝ) (w : ℕ → SpaceTime → SpaceTime) (x : ℕ → SpaceTime) (p : SpaceTime),
      (∀ m, IsSmallShift (δ m) (w m)) → Tendsto δ atTop (𝓝 0) → (∀ m, x m ∈ T.carrier) →
      Tendsto x atTop (𝓝 p) → p ∈ A → ∀ᶠ m in atTop, P (w m) (x m)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ x ∈ T.carrier,
      (∃ a ∈ A, ‖x + w x - a‖ ≤ ε) → P w x := by
  by_contra hne
  push Not at hne
  choose w hw x hx a ha hax hPx using fun m : ℕ =>
    let ⟨w, h1, x, h2, ⟨a, h3, h4⟩, h5⟩ := hne ((m : ℝ) + 1)⁻¹ (by positivity)
    (⟨w, h1, x, h2, a, h3, h4, h5⟩ : ∃ w, IsSmallShift _ w ∧ ∃ x ∈ T.carrier,
      ∃ a ∈ A, ‖x + w x - a‖ ≤ ((m : ℝ) + 1)⁻¹ ∧ ¬P w x)
  obtain ⟨p, -, φ, hφ, hlim⟩ := T.isCompact.tendsto_subseq hx
  have hε : Tendsto (fun m : ℕ => ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hpA : p ∈ A := by
    refine hA.mem_of_tendsto (f := fun m => a (φ m)) (b := atTop) ?_
      (Eventually.of_forall fun m => ha (φ m))
    have h := (tendsto_add_shift (fun m => hw (φ m)) hε hlim).sub
      (squeeze_zero_norm (fun m => hax (φ m)) hε)
    simpa [Function.comp_def] using h
  obtain ⟨m, hm⟩ := (hP _ _ _ p (fun m => hw (φ m)) hε (fun m => hx (φ m)) hlim hpA).exists
  exact hPx (φ m) hm

end LinkCobordism

end Canon
