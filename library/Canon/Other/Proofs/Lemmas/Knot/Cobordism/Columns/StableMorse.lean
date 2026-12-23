import Canon.Other.Proofs.Lemmas.Analysis.StableCritical
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableKinds
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart

/-!
# Morse windows stay Morse windows

After a small shift the surface has exactly one critical point over the disc of a Morse window
during the interval, non-degenerate and of the same type.

## Main statements

* `SurfaceChart.map_nhds_toFun`;
* `LinkCobordism.IsMorseWindow.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

/-- A parametrisation carries the neighbourhoods of a parameter to those of the point in the
surface. -/
theorem SurfaceChart.map_nhds_toFun {A : Set SpaceTime} (θ : SurfaceChart A) {u : ℝ × ℝ}
    (hu : u ∈ θ.dom) : Filter.map θ.toFun (𝓝 u) = 𝓝[A] θ.toFun u := by
  refine le_antisymm ?_ fun s hs => ?_
  · refine tendsto_nhdsWithin_iff.2 ⟨(θ.contDiffAt_toFun hu).continuousAt.tendsto, ?_⟩
    filter_upwards [θ.isOpen_dom.mem_nhds hu] with y hy using (θ.mapsTo y hy).2.1
  · have hin : Tendsto θ.inv (𝓝[A] θ.toFun u) (𝓝 u) := by
      have := ((θ.contDiffAt_inv (θ.mapsTo u hu).1).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := A))
      rwa [θ.left_inv u hu] at this
    filter_upwards [hin hs, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (θ.isOpen_source.mem_nhds (θ.mapsTo u hu).1)] with q hq hqA hqs
    rw [← (θ.right_inv q hqs hqA).2]
    exact hq

/-- The part of the time that a shift adds along a parametrisation is small with two
derivatives. -/
private lemma norm_fderiv_shift_le {θ : ℝ × ℝ → SpaceTime} {y : ℝ × ℝ}
    (hθ : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 θ z) {ε C : ℝ} {w : SpaceTime → SpaceTime}
    (hw : IsSmallShift ε w) (h1 : ‖fderiv ℝ θ y‖ ≤ C) (h2 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ C) :
    ‖fderiv ℝ (fun z => (θ z + w (θ z)).2) y - fderiv ℝ (fun z => (θ z).2) y‖ ≤ ε * C ∧
      ‖fderiv ℝ (fderiv ℝ fun z => (θ z + w (θ z)).2) y -
        fderiv ℝ (fderiv ℝ fun z => (θ z).2) y‖ ≤ ε * (C * C + C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  have hθy := hθ.self_of_nhds
  have hw2 : ContDiff ℝ 2 fun q => (w q).2 :=
    (hw.contDiff.snd).of_le (WithTop.coe_le_coe.2 le_top)
  have hk : ∀ z, ContDiffAt ℝ 2 θ z → ContDiffAt ℝ 2 (fun z => (w (θ z)).2) z := fun z hz =>
    hw2.contDiffAt.comp z hz
  -- the derivatives of the added part
  have hk1 : (fderiv ℝ fun z => (w (θ z)).2) =ᶠ[𝓝 y]
      fun z => ((ContinuousLinearMap.snd ℝ _ ℝ).comp (fderiv ℝ w (θ z))).comp (fderiv ℝ θ z) := by
    filter_upwards [hθ] with z hz
    exact ((ContinuousLinearMap.snd ℝ _ ℝ).hasFDerivAt.comp z
      ((hw.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
        (hz.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hw1 : ContDiff ℝ 1 (fderiv ℝ w) :=
    hw.contDiff.fderiv_right (WithTop.coe_le_coe.2 le_top)
  have hA : HasFDerivAt (fun z => (ContinuousLinearMap.snd ℝ _ ℝ).comp (fderiv ℝ w (θ z)))
      ((ContinuousLinearMap.compL ℝ SpaceTime SpaceTime ℝ (ContinuousLinearMap.snd ℝ _ ℝ)).comp
        ((fderiv ℝ (fderiv ℝ w) (θ y)).comp (fderiv ℝ θ y))) y :=
    (ContinuousLinearMap.compL ℝ SpaceTime SpaceTime ℝ (ContinuousLinearMap.snd ℝ _ ℝ)
      ).hasFDerivAt.comp y (((hw1.differentiable one_ne_zero) _).hasFDerivAt.comp y
        (hθy.differentiableAt (by simp)).hasFDerivAt)
  have hk2 := hA.clm_comp ((hθy.fderiv_right (m := 1) le_rfl).differentiableAt
    (by simp)).hasFDerivAt
  have hsnd : ∀ v : SpaceTime, |v.2| ≤ ‖v‖ := fun v => norm_snd_le v
  have b1 : ∀ v, ‖fderiv ℝ θ y v‖ ≤ C * ‖v‖ := fun v => (fderiv ℝ θ y).le_of_opNorm_le h1 v
  have bw : ∀ v, ‖fderiv ℝ w (θ y) v‖ ≤ ε * ‖v‖ := fun v =>
    (fderiv ℝ w (θ y)).le_of_opNorm_le (hw.norm_fderiv_le _) v
  have hε := hw.nonneg
  have e : ∀ z, (θ z + w (θ z)).2 = (θ z).2 + (w (θ z)).2 := fun z => rfl
  have hadd : (fderiv ℝ fun z => (θ z + w (θ z)).2) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (fun z => (θ z).2) z + fderiv ℝ (fun z => (w (θ z)).2) z := by
    filter_upwards [hθ] with z hz
    simp only [e]
    exact fderiv_fun_add (hz.snd.differentiableAt (by simp))
      ((hk z hz).differentiableAt (by simp))
  constructor
  · rw [hadd.eq_of_nhds, add_sub_cancel_left, hk1.eq_of_nhds]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε hC) fun v => ?_
    refine (hsnd _).trans ((bw _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b1 v) hε
  · have hsub : ∀ (X Y : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ), X + Y - X = Y := fun X Y => by abel
    rw [hadd.fderiv_eq, fderiv_fun_add
      ((hθy.snd.fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
      (((hk y hθy).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)),
      hsub, hk1.fderiv_eq, hk2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have t1 : |(fderiv ℝ w (θ y) (fderiv ℝ (fderiv ℝ θ) y u v)).2| ≤ ε * (C * ‖u‖ * ‖v‖) :=
      (hsnd _).trans ((bw _).trans (mul_le_mul_of_nonneg_left
        ((fderiv ℝ (fderiv ℝ θ) y u).le_of_opNorm_le
          ((fderiv ℝ (fderiv ℝ θ) y).le_of_opNorm_le h2 u) v) hε))
    have t2 : |(fderiv ℝ (fderiv ℝ w) (θ y) (fderiv ℝ θ y u) (fderiv ℝ θ y v)).2| ≤
        ε * (C * ‖u‖) * (C * ‖v‖) := by
      refine (hsnd _).trans ((ContinuousLinearMap.le_of_opNorm_le _
        ((fderiv ℝ (fderiv ℝ w) (θ y)).le_of_opNorm_le (hw.norm_fderiv_fderiv_le _) _) _).trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (b1 u) hε) (b1 v) (norm_nonneg _) (by positivity)
    linarith

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- A parametrisation of a surface with the same points. -/
private lemma exists_chart_copy (S : LinkCobordism L₀ L₁) {A : Set SpaceTime} (hA : S.carrier = A)
    (θ : SurfaceChart A) : ∃ θ' : SurfaceChart S.carrier, θ'.toFun = θ.toFun ∧ θ'.dom = θ.dom := by
  subst hA
  exact ⟨θ, rfl, rfl⟩

variable {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}

/-- A critical point over the disc of a window is inside it. -/
theorem IsWindow.mem_inner (h : T.IsWindow centre radius a b) {p : SpaceTime}
    (hp : p ∈ T.columnPiece centre radius a b) (hc : T.IsCriticalPoint p) :
    shadowPoint p ∈ openRoundDisc centre radius ∧ p.2 ∈ Ioo a b := by
  refine ⟨(lt_of_le_of_ne hp.2.1 fun e => ?_ :
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 < radius ^ 2),
    lt_of_le_of_ne hp.2.2.1 fun e => h.regular_start p hp.1 e.symm hp.2.1 hc,
    lt_of_le_of_ne hp.2.2.2 fun e => h.regular_end p hp.1 e hp.2.1 hc⟩
  obtain ⟨v, hv, hvc⟩ := T.exists_mem_tangentSpan_eq hp.1
    (fun v hv => h.radialTime_eq_zero hp.1 hp.2.2 e hv) ((0 : ℝ), (1 : ℝ))
  rw [radialTime_apply, Prod.mk.injEq, hc.2 v hv] at hvc
  exact zero_ne_one hvc.2

/-- A Morse window stays one under small shifts and small changes of its times, and its critical
point stays a minimum, a maximum or neither. -/
theorem IsMorseWindow.exists_stable_kind (h : T.IsMorseWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsMorseWindow centre radius a' b' ∧
          ∀ p ∈ T.columnPiece centre radius a b, T.IsCriticalPoint p →
            ∀ q ∈ S.columnPiece centre radius a' b', S.IsCriticalPoint q →
              (IsLocalMinOn (fun q : SpaceTime => q.2) S.carrier q ↔
                IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p) ∧
              (IsLocalMaxOn (fun q : SpaceTime => q.2) S.carrier q ↔
                IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) := by
  obtain ⟨p, hp, hnd, honly, hkind⟩ := h.exists_critical
  obtain ⟨hpd, hpt⟩ := h.toIsWindow.mem_inner hp hnd.1
  obtain ⟨n, θs, hθs⟩ := T.exists_surfaceCharts
  obtain ⟨i, hs⟩ := hθs p hp.1 hnd.2.1
  set θ := θs i
  obtain ⟨hu, he⟩ := θ.right_inv p hs hp.1
  set u := θ.inv p
  have hc0 := (isCriticalPoint_toFun_iff θ hu).1 (he.symm ▸ hnd.1)
  have hinj := (isNondegenerateCriticalPoint_iff θ hu (he.symm ▸ hnd.1)).1 (he.symm ▸ hnd)
  -- a box inside the window
  obtain ⟨μ, hμ, hμp⟩ : ∃ μ > 0, p.2 ∈ Ioo (a + μ) (b - μ) := by
    refine ⟨min (p.2 - a) (b - p.2) / 2, by
      have := lt_min (sub_pos.2 hpt.1) (sub_pos.2 hpt.2); linarith, ?_⟩
    constructor <;> linarith [hpt.1, hpt.2, min_le_left (p.2 - a) (b - p.2),
      min_le_right (p.2 - a) (b - p.2)]
  set O : Set SpaceTime :=
    {q | shadowPoint q ∈ openRoundDisc centre radius ∧ q.2 ∈ Ioo (a + μ) (b - μ)}
  have hO : IsOpen O := (isOpen_lt (by fun_prop [shadowPoint]) continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hU : θ.dom ∩ θ.toFun ⁻¹' O ∈ 𝓝 u := inter_mem (θ.isOpen_dom.mem_nhds hu)
    ((θ.contDiffAt_toFun hu).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [he]; exact ⟨hpd, hμp⟩)))
  have hθ2 : ∀ y ∈ θ.dom, ContDiffAt ℝ 2 θ.toFun y := fun y hy =>
    (θ.contDiffAt_toFun hy).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨r, hr, hrU, εc, hεc, hstab⟩ := exists_stable_critical (hθ2 u hu).snd hc0 hinj hU
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ closedBall u r,
      ‖fderiv ℝ θ.toFun y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ θ.toFun) y‖ ≤ C := by
    have hd : ContinuousOn (fderiv ℝ θ.toFun) (closedBall u r) := fun y hy =>
      ((hθ2 y (hrU hy).1).fderiv_right (m := 1) le_rfl).continuousAt.continuousWithinAt
    have hdd : ContinuousOn (fun y => ‖fderiv ℝ (fderiv ℝ θ.toFun) y‖) (closedBall u r) :=
      fun y hy => ((((hθ2 y (hrU hy).1).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl
        ).continuousAt.norm).continuousWithinAt
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall u r).exists_bound_of_continuousOn hd
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall u r).exists_bound_of_continuousOn
      hdd
    exact ⟨max C₁ C₂, fun y hy =>
      ⟨(hC₁ y hy).trans (le_max_left _ _),
        ((le_abs_self _).trans (hC₂ y hy)).trans (le_max_right _ _)⟩⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC u (mem_closedBall_self hr.le)).1
  -- the image of the ball keeps inside the box
  obtain ⟨ν, hν, hνO⟩ := ((isCompact_closedBall u r).image_of_continuousOn
    (θ.contDiffOn_toFun.continuousOn.mono fun y hy => (hrU hy).1)).exists_cthickening_subset_open hO
    (image_subset_iff.2 fun y hy => (hrU hy).2)
  -- away from the ball nothing is critical
  set N : Set SpaceTime := θ.source ∩ θ.inv ⁻¹' ball u r
  have hN : IsOpen N :=
    θ.contDiffOn_inv.continuousOn.isOpen_inter_preimage θ.isOpen_source isOpen_ball
  set A : Set SpaceTime := {q | shadowPoint q ∈ roundDisc centre radius ∧ q.2 ∈ Icc a b}
  have hA : IsClosed A := (isClosed_le (by fun_prop [shadowPoint]) continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)
  obtain ⟨εa, hεa, haway⟩ := T.exists_size_forall hA (P := fun w x => x ∈ N ∨
    ∃ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x), v.2 ≠ 0)
    fun δ w x q hw hδ hx hxq hq => by
      have hqS := T.isCompact.isClosed.mem_of_tendsto hxq (Eventually.of_forall hx)
      by_cases hcq : T.IsCriticalPoint q
      · obtain rfl := honly q ⟨hqS, hq⟩ hcq
        exact (hxq.eventually (hN.mem_nhds ⟨hs, mem_ball_self hr⟩)).mono fun _ => Or.inl
      · exact (T.eventually_not_horizontal hw hδ hx hxq hcq).mono fun _ => Or.inr
  obtain ⟨εw, hεw, hwin⟩ := h.toIsWindow.exists_stable
  obtain ⟨εs, hεs, hdesc⟩ : ∃ εs > 0, ∀ w, IsSmallShift εs w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ (n : ℕ),
        (T.IsSteadilyDescendingOver a centre radius n → n ≤ 1 → ∀ a', |a' - a| ≤ εs →
          (a ∈ ({0, 1} : Set ℝ) → a' = a) → S.IsSteadilyDescendingOver a' centre radius n) ∧
        (T.IsSteadilyDescendingOver b centre radius n → n ≤ 1 → ∀ b', |b' - b| ≤ εs →
          (b ∈ ({0, 1} : Set ℝ) → b' = b) → S.IsSteadilyDescendingOver b' centre radius n) := by
    classical
    have hε : ∀ t, (t = a ∨ t = b) → ∀ n, ∃ ε > 0, T.IsSteadilyDescendingOver t centre radius n →
        ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
          S.carrier = (fun q => q + w q) '' T.carrier → ∀ t', |t' - t| ≤ ε →
            (t ∈ ({0, 1} : Set ℝ) → t' = t) → S.IsSteadilyDescendingOver t' centre radius n :=
      fun t ht n => by
      by_cases hd : T.IsSteadilyDescendingOver t centre radius n
      · obtain ⟨ε, hε, hε'⟩ := h.toIsWindow.exists_stable_descending ht hd
        exact ⟨ε, hε, fun _ => hε'⟩
      · exact ⟨1, one_pos, fun h' => absurd h' hd⟩
    choose εA hεA hA' using hε a (Or.inl rfl)
    choose εB hεB hB' using hε b (Or.inr rfl)
    refine ⟨min (min (εA 0) (εA 1)) (min (εB 0) (εB 1)),
      lt_min (lt_min (hεA 0) (hεA 1)) (lt_min (hεB 0) (hεB 1)), fun w hw S hS n =>
        ⟨fun hd hn a' ha' => ?_, fun hd hn b' hb' => ?_⟩⟩
    · have : min (min (εA 0) (εA 1)) (min (εB 0) (εB 1)) ≤ εA n := by
        interval_cases n <;> simp
      exact hA' n hd w (hw.mono this) S hS a' (ha'.trans this)
    · have : min (min (εA 0) (εA 1)) (min (εB 0) (εB 1)) ≤ εB n := by
        interval_cases n <;> simp
      exact hB' n hd w (hw.mono this) S hS b' (hb'.trans this)
  set ε := min (min (min εw εs) (min εa (εc / (C * C + 2 * C + 1)))) (min (min μ ν) (1 / 2))
  have hε : 0 < ε := lt_min (lt_min (lt_min hεw hεs) (lt_min hεa (by positivity)))
    (lt_min (lt_min hμ hν) (by norm_num))
  refine ⟨ε, hε, fun w hw S hS a' b' hsub ha hb ha0 hb1 => ?_⟩
  simp only [ε, le_min_iff] at ha hb
  have hw' := fun {e : ℝ} (h' : ε ≤ e) => hw.mono h'
  have hhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, hee, hes, hes'⟩ := hw.exists_equiv hhalf
  have hS' : S.carrier = e '' T.carrier := by rw [hS, hee]
  -- the shift keeps the open slab
  have hint : ∀ q, (e q).2 ∈ Ioo (0 : ℝ) 1 ↔ q.2 ∈ Ioo (0 : ℝ) 1 := fun q => by
    obtain ⟨F, U, hF, -, hUF, -, hF0, hF1, hmul⟩ := exists_displacement_isotopy hw.contDiff
      fun x => NNReal.coe_le_coe.1 ((hw.norm_fderiv_le x).trans (hhalf.trans_eq (by simp)))
    have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x => by
      obtain ⟨c, hc⟩ := hmul s
      exact ⟨by simp [hc, hw.apply_zero], by simp [hc, hw.apply_one]⟩
    have h1 := mem_slab_iff_of_ends_fixed hF.continuous
      (fun s => Function.LeftInverse.injective (hUF s))
      hF0 hends 1 q
    rw [hF1, ← congrFun hee q] at h1
    have h2 : (e q).2 ∈ ({0, 1} : Set ℝ) ↔ q.2 ∈ ({0, 1} : Set ℝ) := by
      rw [congrFun hee q]
      refine ⟨fun h' => ?_, fun h' => by rwa [hw.apply_eq_zero h', add_zero]⟩
      have h3 := hw.eq_of_add_mem hhalf h'
      rwa [h3] at h'
    rw [← Icc_sdiff_both]
    exact and_congr h1 (not_congr h2)
  obtain ⟨θ', hθ', hdom⟩ := S.exists_chart_copy hS' (θ.map e hes hes' hint)
  rw [SurfaceChart.map_toFun] at hθ'
  rw [SurfaceChart.map_dom] at hdom
  have htime : (fun y => (θ'.toFun y).2) = fun y => (θ.toFun y + w (θ.toFun y)).2 := by
    rw [hθ', hee]; rfl
  -- its critical point
  obtain ⟨z, hz, hz0, huniq, hzinj, hmin, hmax⟩ := hstab (fun y => (θ'.toFun y).2) fun y hy => by
    have hyd := (hrU hy).1
    obtain ⟨b1, b2⟩ := norm_fderiv_shift_le
      (eventually_of_mem (θ.isOpen_dom.mem_nhds hyd) hθ2) hw (hC y hy).1 (hC y hy).2
    refine ⟨((θ'.contDiffAt_toFun (hdom.symm ▸ hyd)).of_le
      (WithTop.coe_le_coe.2 le_top)).snd, ?_⟩
    have hle : ε ≤ εc / (C * C + 2 * C + 1) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at hle
    simp only [htime]
    constructor
    · exact b1.trans (le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hε.le) hle)
    · exact b2.trans (le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hε.le) hle)
  have hzc := ball_subset_closedBall hz
  have hzd : z ∈ θ'.dom := hdom.symm ▸ (hrU hzc).1
  have hcrit : S.IsCriticalPoint (θ'.toFun z) := (isCriticalPoint_toFun_iff θ' hzd).2 hz0
  have hnd' : S.IsNondegenerateCriticalPoint (θ'.toFun z) :=
    (isNondegenerateCriticalPoint_iff θ' hzd hcrit).2 hzinj
  have hzO : θ'.toFun z ∈ O := hνO (mem_cthickening_of_dist_le _ (θ.toFun z) ν _
    (mem_image_of_mem _ hzc) (by
      rw [hθ', comp_apply, hee, dist_eq_norm, add_sub_cancel_left]
      exact (hw.norm_le _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hzp : θ'.toFun z ∈ S.columnPiece centre radius a' b' := by
    refine ⟨hcrit.1, show _ ≤ radius ^ 2 from le_of_lt hzO.1, ?_, ?_⟩
    · linarith [hzO.2.1, (abs_le.1 ha.2.1.1).2]
    · linarith [hzO.2.2, (abs_le.1 hb.2.1.1).1]
  have hmm : (IsLocalMinOn (fun q : SpaceTime => q.2) S.carrier (θ'.toFun z) ↔
        IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p) ∧
      (IsLocalMaxOn (fun q : SpaceTime => q.2) S.carrier (θ'.toFun z) ↔
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) := by
    have hloc : ∀ {R : LinkCobordism L₀ L₁} (η : SurfaceChart R.carrier) {y}, y ∈ η.dom →
        (IsLocalMinOn (fun q : SpaceTime => q.2) R.carrier (η.toFun y) ↔
          IsLocalMin (fun y => (η.toFun y).2) y) ∧
        (IsLocalMaxOn (fun q : SpaceTime => q.2) R.carrier (η.toFun y) ↔
          IsLocalMax (fun y => (η.toFun y).2) y) := by
      intro R η y hy
      simp only [IsLocalMinOn, IsLocalMaxOn, IsMinFilter, IsMaxFilter, IsLocalMin, IsLocalMax,
        ← η.map_nhds_toFun hy, eventually_map, and_self]
    obtain ⟨hm', hM'⟩ := hloc θ' hzd
    obtain ⟨hm, hM⟩ := hloc θ hu
    rw [he] at hm hM
    exact ⟨hm'.trans (hmin.trans hm.symm), hM'.trans (hmax.trans hM.symm)⟩
  have honly' : ∀ q ∈ S.columnPiece centre radius a' b', S.IsCriticalPoint q →
      q = θ'.toFun z := fun q hq hqc => by
    have hq1 := hq.1
    rw [hS] at hq1
    obtain ⟨x, hx, rfl⟩ := hq1
    obtain ⟨t, ht, hdist⟩ := exists_time h.lt.le ha.1.2.1 hb.1.2.1 hq.2.2
    rcases haway w (hw' (by simp [ε])) x hx ⟨((x + w x).1, t), ⟨hq.2.1, ht⟩, hdist⟩ with
      ⟨hxs, hxb⟩ | ⟨v, hv, hv2⟩
    · obtain ⟨hyd, hye⟩ := θ.right_inv x hxs hx
      have hy' : θ'.toFun (θ.inv x) = x + w x := by rw [hθ', comp_apply, hye, hee]
      dsimp only at hqc ⊢
      rw [← hy'] at hqc ⊢
      rw [huniq _ (ball_subset_closedBall hxb)
        ((isCriticalPoint_toFun_iff θ' (hdom.symm ▸ hyd)).1 hqc)]
    · exact absurd (hqc.2 v (hS ▸ hv)) hv2
  refine ⟨⟨hwin w (hw' (by simp [ε])) S hS a' b' hsub ha.1.1.1 hb.1.1.1, θ'.toFun z, hzp, hnd',
    honly', ?_⟩, fun p' hp' hp'c q hq hqc => ?_⟩
  · rw [hmm.1, hmm.2]
    have hst := hdesc w (hw' (by simp [ε])) S hS
    have hta : a ∈ ({0, 1} : Set ℝ) → a' = a := by
      rintro (h' | h')
      · rw [h', ha0 h']
      · rw [mem_singleton_iff] at h'
        linarith [(h.subset (right_mem_Icc.2 h.lt.le)).2, h.lt]
    have htb : b ∈ ({0, 1} : Set ℝ) → b' = b := by
      rintro (h' | h')
      · linarith [(h.subset (left_mem_Icc.2 h.lt.le)).1, h.lt]
      · rw [mem_singleton_iff.1 h', hb1 h']
    have hga := fun n hn hd => (hst n).1 hd hn a' ha.1.1.2 hta
    have hgb := fun n hn hd => (hst n).2 hd hn b' hb.1.1.2 htb
    rcases hkind with ⟨k, d1, d2⟩ | ⟨k, d1, d2⟩ | ⟨k, k', d1, d2⟩
    · exact Or.inl ⟨k, hga 0 zero_le_one d1, hgb 1 le_rfl d2⟩
    · exact Or.inr (Or.inl ⟨k, hga 1 le_rfl d1, hgb 0 zero_le_one d2⟩)
    · exact Or.inr (Or.inr ⟨k, k', hga 0 zero_le_one d1, hgb 0 zero_le_one d2⟩)
  · rw [honly p' hp' hp'c, honly' q hq hqc]
    exact hmm

/-- A Morse window stays one under small shifts and small changes of its times. -/
theorem IsMorseWindow.exists_stable (h : T.IsMorseWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → (a = 0 → a' = 0) → (b = 1 → b' = 1) →
          S.IsMorseWindow centre radius a' b' :=
  let ⟨ε, hε, h'⟩ := h.exists_stable_kind
  ⟨ε, hε, fun w hw S hS a' b' hs ha hb ha0 hb1 => (h' w hw S hS a' b' hs ha hb ha0 hb1).1⟩

end LinkCobordism

end Canon
