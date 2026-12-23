import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Component
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.General
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Thinning
import Canon.Other.Proofs.Lemmas.FiniteType.LinkLinking
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A moving bar in general position

Between two times at which no component meets the bar away from the slots, a moving bar may be
changed so that finitely many meetings are left, at different times, each transverse and inside
the bar. The charts are composed with a small displacement that fixes the slots; nothing else
changes.

## Main results

* `Canon.SlabTangle.BarFamily.exists_generalPosition`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function MeasureTheory Module

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A smooth map whose derivative at a point is injective is injective near the point. -/
theorem exists_nhds_injOn_of_fderiv_injective {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : X → Y} {a : X} (hf : ContDiff ℝ ∞ f)
    (hinj : Injective (fderiv ℝ f a)) : ∃ U ∈ 𝓝 a, InjOn f U := by
  obtain ⟨π, hπ⟩ := (fderiv ℝ f a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have h : HasStrictFDerivAt (fun x => π.toContinuousLinearMap (f x))
      ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X) a := by
    have h' := π.toContinuousLinearMap.hasStrictFDerivAt.comp a
      (hf.contDiffAt.hasStrictFDerivAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    refine h'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simpa using LinearMap.congr_fun hπ v
  refine ⟨_, h.eventually_left_inverse, fun x hx y hy e => ?_⟩
  rw [mem_ofPred_eq] at hx hy
  rw [← hx, ← hy, e]

/-- The identity changed by a linear map of norm below one preserves orientation. -/
theorem det_id_add_pos {A : V →L[ℝ] V} (hA : ‖A‖ < 1) :
    0 < LinearMap.det (ContinuousLinearMap.id ℝ V + A).toLinearMap := by
  set f : ℝ → ℝ := fun t => ContinuousLinearMap.det (ContinuousLinearMap.id ℝ V + t • A)
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hv' : v = -(t • A v) := eq_neg_of_add_eq_zero_left (by simpa using hv)
    have : ‖v‖ ≤ ‖A‖ * ‖v‖ :=
      calc ‖v‖ = |t| * ‖A v‖ := by rw [congrArg norm hv', norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖A v‖ := by
            gcongr
            exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
        _ ≤ ‖A‖ * ‖v‖ := by rw [one_mul]; exact A.le_opNorm v
    nlinarith [norm_pos_iff.2 hv0]
  by_contra h
  have h0 : f 0 = 1 := by simp [f, ContinuousLinearMap.det]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from
      ⟨by simpa [f, ContinuousLinearMap.det] using not_lt.1 h, by simp [h0]⟩)
  exact hne t ht hft

/-- A positive embedding of space composed with a small displacement is one. -/
theorem isPositiveEmbedding_comp_displacement {e X : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ fun x => x + X x) := by
  have hP : ContDiff ℝ ∞ fun x => x + X x := contDiff_id.add hX
  obtain ⟨T, U, -, -, hUT, -, -, hT1, -⟩ := exists_isotopy_of_small hX hsmall
  have hPi : Injective fun x => x + X x :=
    (funext hT1 : T 1 = fun x => x + X x) ▸ LeftInverse.injective (hUT 1)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving (he.2.1.comp hP.contMDiff)
    (he.1.injective.comp hPi)
    (he.isOrientationPreserving.comp (fun x => ?_) (he.2.1.mdifferentiable (by simp))
      (hP.contMDiff.mdifferentiable (by simp)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    fderiv_fun_add (by fun_prop) (hX.differentiable (by simp) x), fderiv_fun_id]
  refine det_id_add_pos (lt_of_le_of_lt (?_ : ‖fderiv ℝ X x‖ ≤ 1 / 2) (by norm_num))
  exact_mod_cast hsmall x

namespace SlabTangle

variable {n h N : ℕ}

/-- A vertical line over the axis of the bar, as an affine map of the height. -/
private theorem axisLine_eq (a z : ℝ) :
    (!₂[a, 0, z] : V) = a • EuclideanSpace.single 0 1 + z • EuclideanSpace.single 2 1 := by
  ext l
  fin_cases l <;> simp

private theorem hasDerivAt_barPoint (x : ℝ) :
    HasDerivAt barPoint (EuclideanSpace.single 0 1) x := by
  have e : barPoint = fun y : ℝ => y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (1 / 2 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1 := funext fun y => axisLine_eq y _
  simpa [e] using ((hasDerivAt_id x).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
      ((1 / 2 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

theorem contDiff_barPoint : ContDiff ℝ ∞ (barPoint : ℝ → V) := by
  refine contDiff_euclidean.2 fun l => ?_
  fin_cases l <;> simp [barPoint] <;> fun_prop

/-- At the middle of a slot the velocity of the bar is not parallel to the component. -/
theorem eq_zero_of_bar_velocity {p : Fin (N + 2)} {s α β : ℝ}
    (h : α • fderiv ℝ (F.chart s) (barPoint ((p : ℕ) + 1)) (EuclideanSpace.single 0 1) =
      β • deriv ((F.tangle s).component (d.colour p)) (F.root p s)) : α = 0 ∧ β = 0 := by
  obtain ⟨ε, hε, hline⟩ := F.straight
  set γ := F.tangle s
  set k := d.colour p
  set r := F.root p s
  have hr : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (F.root_mem p s)
  set e := F.chart s
  have he : ContDiff ℝ ∞ e := F.smooth_chart.comp (contDiff_prodMk_right s)
  have hl : HasDerivAt (fun z : ℝ => (!₂[((p : ℕ) : ℝ) + 1, 0, z] : V))
      (EuclideanSpace.single 2 1) (1 / 2) := by
    simp only [axisLine_eq]
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
        ((((p : ℕ) : ℝ) + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hg := (he.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hl
  -- parameters of the component over points tending to the middle
  have hu : ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) 1,
      γ.component k t = e !₂[((p : ℕ) : ℝ) + 1, 0, 1 / 2 + ε / (n + 2)] := fun n => by
    refine hline p s _ ?_
    rw [add_sub_cancel_left, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  choose t ht hte using hu
  have hz : Tendsto (fun n : ℕ => 1 / 2 + ε / ((n : ℝ) + 2)) atTop (𝓝[≠] (1 / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Tendsto.div_atTop (tendsto_const_nhds (x := ε))
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_add (1 / 2)
      rwa [add_zero] at this
    · have : (0 : ℝ) < ε / ((n : ℝ) + 2) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
  have hmid : e !₂[((p : ℕ) : ℝ) + 1, 0, 1 / 2] = γ.component k r := (F.root_eq p s).symm
  have htr : Tendsto t atTop (𝓝 r) :=
    isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => Ioo_subset_Icc_self (ht n)) fun x hx hcl => by
      refine (γ.component_injective hx hr (k := k) (l := k) ?_).2
      have h1 : MapClusterPt (γ.component k x) atTop (γ.component k ∘ t) :=
        hcl.continuousAt_comp (γ.contDiff_component k).continuous.continuousAt
      have h2 : Tendsto (γ.component k ∘ t) atTop (𝓝 (γ.component k r)) := by
        simpa [comp_def, hte, ← hmid] using
          (hg.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds))
      exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
  have htne : ∀ n, t n ≠ r := fun n e' => by
    have := (F.isPositiveEmbedding s).1.injective ((hte n).symm.trans (e' ▸ hmid.symm))
    have h2 := congrArg (fun v : V => v 2) this
    simp [hε.ne'] at h2
    linarith [(show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  set c' := deriv (γ.component k) r
  set w := fderiv ℝ e (barPoint ((p : ℕ) + 1)) (EuclideanSpace.single 2 1)
  have hw : ∃ ρ : ℝ, w = ρ • c' := by
    obtain ⟨l, hl'⟩ : ∃ l, c' l ≠ 0 := by
      by_contra hc
      exact γ.deriv_component_ne_zero k hr (PiLp.ext fun l => not_not.1 fun h' => hc ⟨l, h'⟩)
    refine ⟨w l / c' l, ?_⟩
    set q : ℕ → V := fun n =>
      slope (fun z => e !₂[((p : ℕ) : ℝ) + 1, 0, z]) (1 / 2) (1 / 2 + ε / (n + 2))
    set a : ℕ → V := fun n => slope (γ.component k) r (t n)
    have hq : Tendsto q atTop (𝓝 w) := (hasDerivAt_iff_tendsto_slope.1 hg).comp hz
    have ha : Tendsto a atTop (𝓝 c') :=
      (hasDerivAt_iff_tendsto_slope.1
        ((γ.contDiff_component k).differentiable (by simp) r).hasDerivAt).comp
      (tendsto_nhdsWithin_iff.2 ⟨htr, Eventually.of_forall htne⟩)
    have hpr : Continuous fun v : V => v l := (EuclideanSpace.proj l).continuous
    have hqa : ∀ᶠ n in atTop, q n = (q n l / a n l) • a n := by
      filter_upwards [((hpr.tendsto _).comp ha).eventually_ne hl'] with n hn
      have : q n = ((t n - r) / (ε / (n + 2))) • a n := by
        simp only [q, a, slope_def_module, ← hte, hmid, smul_smul, add_sub_cancel_left]
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ (sub_ne_zero.2 (htne n)), one_div]
      conv_rhs => rw [this]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [mul_div_assoc, div_self (show a n l ≠ 0 from hn), mul_one]
      exact this
    exact tendsto_nhds_unique (hq.congr' hqa)
      ((((hpr.tendsto _).comp hq).div ((hpr.tendsto _).comp ha) hl').smul ha)
  obtain ⟨ρ, hρ⟩ := hw
  set D := fderiv ℝ e (barPoint ((p : ℕ) + 1))
  have hD := PureBraidClosure.fderiv_injective_of_isPositiveEmbedding (F.isPositiveEmbedding s)
    (barPoint ((p : ℕ) + 1))
  have hρ0 : ρ ≠ 0 := fun h0 => by
    have := congrArg (fun v : V => v 2)
      (hD (show D (EuclideanSpace.single 2 1) = D 0 by simpa [h0, w] using hρ))
    simp at this
  have : α • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      (β / ρ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := hD <| by
    rw [map_smul, map_smul, h, show D (EuclideanSpace.single 2 1) = ρ • c' from hρ, smul_smul,
      div_mul_cancel₀ _ hρ0]
  have h0 := congrArg (fun v : V => v 0) this
  have h2 := congrArg (fun v : V => v 2) this
  simp at h0 h2
  exact ⟨h0, by simpa [hρ0] using h2.symm⟩

/-- Near the middle of a slot the bar meets the components at the middle only. -/
theorem eventually_eq_middle (p : Fin (N + 2)) (s : ℝ) (k : Fin n ⊕ Fin h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (he : F.chart s (barPoint ((p : ℕ) + 1)) = (F.tangle s).component k t) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (s, ((p : ℕ) : ℝ) + 1, t),
      F.chart q.1 (barPoint q.2.1) = (F.tangle q.1).component k q.2.2 → q.2.1 = (p : ℕ) + 1 := by
  obtain ⟨rfl, rfl⟩ := (F.tangle s).component_injective (Ioo_subset_Icc_self (F.root_mem p s)) ht
    ((F.root_eq p s).trans he)
  set H : ℝ × ℝ × ℝ → ℝ × V := fun q =>
    (q.1, F.chart q.1 (barPoint q.2.1) - (F.tangle q.1).component (d.colour p) q.2.2)
  set a : ℝ × ℝ × ℝ := (s, ((p : ℕ) : ℝ) + 1, F.root p s)
  have hch : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F.chart q.1 (barPoint q.2.1) :=
    F.smooth_chart.comp (contDiff_fst.prodMk (contDiff_barPoint.comp contDiff_snd.fst))
  have hco : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (F.tangle q.1).component (d.colour p) q.2.2 :=
    (F.contDiff_component_uncurry _).comp (contDiff_fst.prodMk contDiff_snd.snd)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (hch.sub hco)
  have hinj : Injective (fderiv ℝ H a) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : HasFDerivAt H _ a := hasFDerivAt_fst.prodMk
      ((hch.differentiable (by simp) a).hasFDerivAt.sub
        (hco.differentiable (by simp) a).hasFDerivAt)
    rw [hd.fderiv] at hv
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    obtain ⟨v1, v2, v3⟩ := v
    replace h1 : v1 = 0 := h1
    subst h1
    have e1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => F.chart q.1 (barPoint q.2.1)) a (0, v2, v3) =
        v2 • fderiv ℝ (F.chart s) (barPoint ((p : ℕ) + 1)) (EuclideanSpace.single 0 1) := by
      have hb := hasDerivAt_barPoint (((p : ℕ) : ℝ) + 1)
      have hl : HasDerivAt (fun τ : ℝ => a + τ • ((0 : ℝ), v2, v3)) ((0 : ℝ), v2, v3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), v2, v3)).const_add a
      have h' := (hch.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      have hs : ContDiff ℝ ∞ (F.chart s) := F.smooth_chart.comp (contDiff_prodMk_right s)
      have hf := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (((p : ℕ) : ℝ) + 1) hb
      have h'' := hf.scomp_of_eq 0 (((hasDerivAt_id (0 : ℝ)).mul_const v2).const_add
        (((p : ℕ) : ℝ) + 1)) (by simp)
      refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).unique
        (by simpa using h'')
      simp [a]
    have e2 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => (F.tangle q.1).component (d.colour p) q.2.2) a
        (0, v2, v3) = v3 • deriv ((F.tangle s).component (d.colour p)) (F.root p s) := by
      have hl : HasDerivAt (fun τ : ℝ => a + τ • ((0 : ℝ), v2, v3)) ((0 : ℝ), v2, v3) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), v2, v3)).const_add a
      have h' := (hco.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      have h'' := (((F.tangle s).contDiff_component (d.colour p)).differentiable (by simp)
        (F.root p s)).hasDerivAt.scomp_of_eq 0
          (((hasDerivAt_id (0 : ℝ)).mul_const v3).const_add (F.root p s))
        (by simp)
      refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).unique
        (by simpa using h'')
      simp [a]
    replace h2 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => F.chart q.1 (barPoint q.2.1)) a (0, v2, v3) -
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => (F.tangle q.1).component (d.colour p) q.2.2) a (0, v2, v3) =
        0 := h2
    rw [e1, e2, sub_eq_zero] at h2
    obtain ⟨rfl, rfl⟩ := F.eq_zero_of_bar_velocity h2
    rfl
  obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_of_fderiv_injective hH hinj
  have hc : Continuous fun q : ℝ × ℝ × ℝ =>
      ((q.1, ((p : ℕ) : ℝ) + 1, F.root p q.1) : ℝ × ℝ × ℝ) :=
    continuous_fst.prodMk (continuous_const.prodMk
      ((F.smooth_root p).continuous.comp continuous_fst))
  filter_upwards [hU, hc.continuousAt.tendsto.eventually (show ∀ᶠ x in 𝓝 a, x ∈ U from hU)]
    with q hq hq' he'
  exact congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hUinj hq hq'
    (show H q = H (q.1, ((p : ℕ) : ℝ) + 1, F.root p q.1) by
      simp [H, he', F.root_eq p q.1]))

/-! ### The change -/

variable (N) in
/-- A cut-off on space that vanishes on the vertical lines of the slots and nowhere else near the
bar. -/
private def slotCutOff (x : V) : ℝ :=
  (⟨N + 5, N + 6, by positivity, by linarith⟩ : ContDiffBump (0 : V)) x *
    ∏ p : Fin (N + 2), (x 0 - ((p : ℕ) + 1))

/-- A cut-off in time, positive between `a` and `b` alone. -/
private def timeCutOff (a b s : ℝ) : ℝ := expNegInvGlue (s - a) * expNegInvGlue (b - s)

variable (N) in
/-- The displacement with the two vectors `θ`. -/
private def displacement (a b : ℝ) (θ : V × V) (s : ℝ) (x : V) : V :=
  (timeCutOff a b s * slotCutOff N x) • (θ.1 + x 0 • θ.2)

private theorem timeCutOff_ne_zero {a b s : ℝ} (hs : s ∈ Ioo a b) : timeCutOff a b s ≠ 0 :=
  (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 hs.1))
    (expNegInvGlue.pos_of_pos (sub_pos.2 hs.2))).ne'

private theorem displacement_outside {a b s : ℝ} (hs : s ∉ Ioo a b) (θ : V × V) (x : V) :
    displacement N a b θ s x = 0 := by
  rcases not_and_or.1 hs with h | h
  · simp [displacement, timeCutOff, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
  · simp [displacement, timeCutOff, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]

private theorem displacement_slot (a b : ℝ) (θ : V × V) (s : ℝ) (p : Fin (N + 2)) (z : ℝ) :
    displacement N a b θ s !₂[((p : ℕ) : ℝ) + 1, 0, z] = 0 := by
  simp [displacement, slotCutOff, Finset.prod_eq_zero (Finset.mem_univ p)]

private theorem contDiff_displacement (a b : ℝ) :
    ContDiff ℝ ∞ fun q : (V × V) × ℝ × V => displacement N a b q.1 q.2.1 q.2.2 := by
  have h0 : ContDiff ℝ ∞ fun x : V => x 0 := (EuclideanSpace.proj (0 : Fin 3) (𝕜 := ℝ)).contDiff
  have hs : ContDiff ℝ ∞ (slotCutOff N) :=
    (ContDiffBump.contDiff _).mul (contDiff_prod fun p _ => h0.sub contDiff_const)
  have ht : ContDiff ℝ ∞ (timeCutOff a b) :=
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact ((ht.comp contDiff_snd.fst).mul (hs.comp contDiff_snd.snd)).smul
    (contDiff_fst.fst.add ((h0.comp contDiff_snd.snd).smul contDiff_fst.snd))

private theorem slotCutOff_ne_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (N + 2 + 1))
    (hne : ∀ p : Fin (N + 2), x ≠ (p : ℕ) + 1) : slotCutOff N (barPoint x) ≠ 0 := by
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun p _ => by
    simpa [barPoint, sub_eq_zero] using hne p)
  have hn : ‖barPoint x‖ ≤ (N : ℝ) + 5 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp [barPoint, Fin.sum_univ_three]
    nlinarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) N]
  exact (ContDiffBump.one_of_mem_closedBall _ (by simpa using hn)).trans_ne one_ne_zero

/-- The displacement and its derivative in space are small for small vectors. -/
private theorem eventually_displacement_small {a b ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 (0 : V × V), ∀ s x, ‖fderiv ℝ (displacement N a b θ s) x‖ < ε := by
  set g : (V × V) × ℝ × V → V →L[ℝ] V := fun q => fderiv ℝ (displacement N a b q.1 q.2.1) q.2.2
  have hg : Continuous g := by
    have hu : ContDiff ℝ ∞ (uncurry fun q : (V × V) × ℝ × V => displacement N a b q.1 q.2.1) :=
      (contDiff_displacement a b).comp
        (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
    exact (ContDiff.fderiv (n := 0) (g := fun q : (V × V) × ℝ × V => q.2.2) hu contDiff_snd.snd
      (by simp)).continuous
  have hK : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : V) (N + 6)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hev : ∀ᶠ θ in 𝓝 (0 : V × V), ∀ q ∈ Icc a b ×ˢ Metric.closedBall (0 : V) (N + 6),
      ‖g (θ, q)‖ < ε :=
    hK.eventually_forall_of_forall_eventually (P := fun θ q => ‖g (θ, q)‖ < ε) fun q _ => by
      refine (hg.norm.continuousAt (x := (0, q))).eventually_lt continuousAt_const ?_
      have : displacement N a b 0 q.1 = 0 := funext fun x => by simp [displacement]
      simpa [g, this] using hε
  filter_upwards [hev] with θ hθ s x
  by_cases hq : (s, x) ∈ Icc a b ×ˢ Metric.closedBall (0 : V) (N + 6)
  · exact hθ (s, x) hq
  · have : displacement N a b θ s =ᶠ[𝓝 x] 0 := by
      by_cases hs : s ∈ Ioo a b
      · have hx : x ∉ Metric.closedBall (0 : V) (N + 6) := fun hx =>
          hq ⟨Ioo_subset_Icc_self hs, hx⟩
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hy0 : (⟨N + 5, N + 6, by positivity, by linarith⟩ : ContDiffBump (0 : V)) y = 0 :=
          ContDiffBump.zero_of_le_dist _ (le_of_lt (not_le.1 hy))
        simp [displacement, slotCutOff, hy0]
      · exact Eventually.of_forall (displacement_outside hs θ)
    simpa [this.fderiv_eq] using hε

/-- A moving bar may be put in general position between two times without meetings, keeping
tangles, roots and the charts outside these times. -/
theorem exists_generalPosition {a b : ℝ} (ha : ∀ q ∈ F.meetings, q.1 ≠ a)
    (hb : ∀ q ∈ F.meetings, q.1 ≠ b) :
    ∃ F' : BarFamily d, F'.tangle = F.tangle ∧ F'.root = F.root ∧
      (∀ s ∉ Ioo a b, F'.chart s = F.chart s) ∧ {q ∈ F'.meetings | q.1 ∈ Icc a b}.Finite ∧
      ∀ q ∈ F'.meetings, q.1 ∈ Icc a b → F'.IsTransverse q ∧
        q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1) ∧ q.2.2.2 ∈ Ioo (0 : ℝ) 1 ∧
        ∀ q' ∈ F'.meetings, q'.1 = q.1 → q' = q := by
  classical
  borelize (V × V)
  let μ : Measure (V × V) := Measure.addHaar
  set M : V × V → ℝ → V → V := fun θ s x => F.chart s (x + displacement N a b θ s x)
  have hM : ContDiff ℝ ∞ fun q : (V × V) × ℝ × V => M q.1 q.2.1 q.2.2 :=
    F.smooth_chart.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_displacement a b)))
  -- the derivative along the vectors
  let lin : ℝ → ℝ → (V × V) →L[ℝ] V := fun s x =>
    (timeCutOff a b s * slotCutOff N (barPoint x)) •
      (ContinuousLinearMap.fst ℝ V V + x • ContinuousLinearMap.snd ℝ V V)
  have hlin : ∀ θ s x, barPoint x + displacement N a b θ s (barPoint x) =
      barPoint x + lin s x θ := fun θ s x => by simp [lin, displacement, barPoint]
  have hdθ : ∀ θ s x, HasFDerivAt (fun η => M η s (barPoint x))
      ((fderiv ℝ (F.chart s) (barPoint x + lin s x θ)).comp (lin s x)) θ := fun θ s x => by
    simp only [M, hlin]
    exact ((F.smooth_chart.comp (contDiff_prodMk_right s)).differentiable (by simp)
      _).hasFDerivAt.comp θ ((lin s x).hasFDerivAt.const_add (barPoint x))
  have hchart : ∀ s y, Surjective (fderiv ℝ (F.chart s) y) := fun s y =>
    LinearMap.surjective_of_injective (f := (fderiv ℝ (F.chart s) y).toLinearMap)
      (PureBraidClosure.fderiv_injective_of_isPositiveEmbedding (F.isPositiveEmbedding s) y)
  have hco : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (F.tangle q.1).component k q.2 :=
    F.contDiff_component_uncurry
  set S : Set (ℝ × ℝ × ℝ) :=
    {z | z.1 ∈ Ioo a b ∧ z.2.1 ∈ Icc (0 : ℝ) (N + 2 + 1) ∧ ∀ p : Fin (N + 2), z.2.1 ≠ (p : ℕ) + 1}
  have hcoef : ∀ z ∈ S, timeCutOff a b z.1 * slotCutOff N (barPoint z.2.1) ≠ 0 := fun z hz =>
    mul_ne_zero (timeCutOff_ne_zero hz.1) (slotCutOff_ne_zero hz.2.1 hz.2.2)
  have hone : ∀ z ∈ S, ∀ y, ∃ η, lin z.1 z.2.1 η = y := fun z hz y =>
    ⟨((timeCutOff a b z.1 * slotCutOff N (barPoint z.2.1))⁻¹ • y, 0), by
      show (timeCutOff a b z.1 * slotCutOff N (barPoint z.2.1)) •
        ((timeCutOff a b z.1 * slotCutOff N (barPoint z.2.1))⁻¹ • y + z.2.1 • (0 : V)) = y
      rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ (hcoef z hz), one_smul]⟩
  -- meetings are transverse
  have h1 : ∀ k, μ {θ | ∃ z ∈ S, M θ z.1 (barPoint z.2.1) - (F.tangle z.1).component k z.2.2 = 0 ∧
      ¬Surjective (fderiv ℝ (fun z : ℝ × ℝ × ℝ =>
        M θ z.1 (barPoint z.2.1) - (F.tangle z.1).component k z.2.2) z)} = 0 := fun k => by
    set Φ : (V × V) × (ℝ × ℝ × ℝ) → V := fun w =>
      M w.1 w.2.1 (barPoint w.2.2.1) - (F.tangle w.2.1).component k w.2.2.2
    have hΦ : ContDiff ℝ ∞ Φ :=
      (hM.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_barPoint.comp contDiff_snd.snd.fst)))).sub
      ((hco k).comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd))
    have hd : ∀ w, HasFDerivAt Φ (fderiv ℝ Φ w) w := fun w =>
      (hΦ.differentiable (by simp) w).hasFDerivAt
    refine measure_mono_null ?_ (Skein.null_setOf_exists_not_surjective μ (by simp) (Φ := Φ)
      (s := univ ×ˢ S) (fun w _ _ => (hΦ.of_le (by simp)).contDiffAt) fun w hw _ y => ?_)
    · rintro θ ⟨z, hz, h0, hns⟩
      refine ⟨z, ⟨mem_univ _, hz⟩, h0, ?_⟩
      rwa [← ((hd (θ, z)).comp z (hasFDerivAt_prodMk_right θ z)).fderiv]
    · have hh : HasFDerivAt (fun η => Φ (η, w.2)) _ w.1 :=
        HasFDerivAt.comp (f := fun η => (η, w.2)) (g := Φ) w.1 (hd (w.1, w.2))
          (hasFDerivAt_prodMk_left w.1 w.2)
      rw [hh.unique (show HasFDerivAt (fun η => Φ (η, w.2)) _ w.1 from
        (hdθ w.1 w.2.1 w.2.2.1).sub_const ((F.tangle w.2.1).component k w.2.2.2))]
      obtain ⟨v, rfl⟩ := hchart w.2.1 (barPoint w.2.2.1 + lin w.2.1 w.2.2.1 w.1) y
      obtain ⟨η, rfl⟩ := hone w.2 hw.2 v
      exact ⟨η, rfl⟩
  -- nothing meets the ends of the bar
  have h2 : ∀ (k : Fin n ⊕ Fin h) (x : ℝ), μ {θ | ∃ z ∈ {z : ℝ × ℝ | (z.1, x, z.2) ∈ S},
      M θ z.1 (barPoint x) - (F.tangle z.1).component k z.2 = 0} = 0 := fun k x => by
    set Φ : (V × V) × (ℝ × ℝ) → V := fun w =>
      M w.1 w.2.1 (barPoint x) - (F.tangle w.2.1).component k w.2.2
    have hΦ : ContDiff ℝ ∞ Φ :=
      (hM.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const))).sub
      ((hco k).comp contDiff_snd)
    refine measure_mono_null ?_ (Skein.null_setOf_exists_not_surjective μ (by simp) (Φ := Φ)
      (s := univ ×ˢ {z : ℝ × ℝ | (z.1, x, z.2) ∈ S}) (fun w _ _ => (hΦ.of_le (by simp)).contDiffAt)
      fun w hw _ y => ?_)
    · rintro θ ⟨z, hz, h0⟩
      refine ⟨z, ⟨mem_univ _, hz⟩, h0, fun hs => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := ((fderiv ℝ Φ (θ, z)).comp (ContinuousLinearMap.inr ℝ (V × V) (ℝ × ℝ))).toLinearMap) hs
      simp at this
    · have hh : HasFDerivAt (fun η => Φ (η, w.2)) _ w.1 :=
        HasFDerivAt.comp (f := fun η => (η, w.2)) (g := Φ) w.1
          (hΦ.differentiable (by simp) (w.1, w.2)).hasFDerivAt
          (hasFDerivAt_prodMk_left w.1 w.2)
      rw [hh.unique (show HasFDerivAt (fun η => Φ (η, w.2)) _ w.1 from
        (hdθ w.1 w.2.1 x).sub_const ((F.tangle w.2.1).component k w.2.2))]
      obtain ⟨v, rfl⟩ := hchart w.2.1 (barPoint x + lin w.2.1 x w.1) y
      obtain ⟨η, rfl⟩ := hone (w.2.1, x, w.2.2) hw.2 v
      exact ⟨η, rfl⟩
  -- no two meetings at one time
  have h3 : ∀ k l, μ {θ | ∃ z ∈ {z : ℝ × ℝ × ℝ × ℝ × ℝ | (z.1, z.2.1, z.2.2.1) ∈ S ∧
      (z.1, z.2.2.2.1, z.2.2.2.2) ∈ S ∧ z.2.1 ≠ z.2.2.2.1},
      (M θ z.1 (barPoint z.2.1) - (F.tangle z.1).component k z.2.2.1,
        M θ z.1 (barPoint z.2.2.2.1) - (F.tangle z.1).component l z.2.2.2.2) = 0} = 0 :=
      fun k l => by
    set Φ : (V × V) × (ℝ × ℝ × ℝ × ℝ × ℝ) → V × V := fun w =>
      (M w.1 w.2.1 (barPoint w.2.2.1) - (F.tangle w.2.1).component k w.2.2.2.1,
        M w.1 w.2.1 (barPoint w.2.2.2.2.1) - (F.tangle w.2.1).component l w.2.2.2.2.2)
    have hΦ : ContDiff ℝ ∞ Φ :=
      ((hM.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_barPoint.comp contDiff_snd.snd.fst)))).sub
      ((hco k).comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd.fst))).prodMk
      ((hM.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_barPoint.comp contDiff_snd.snd.snd.snd.fst)))).sub
      ((hco l).comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd.snd.snd)))
    refine measure_mono_null ?_ (Skein.null_setOf_exists_not_surjective μ (by simp) (Φ := Φ)
      (s := univ ×ˢ {z | (z.1, z.2.1, z.2.2.1) ∈ S ∧
        (z.1, z.2.2.2.1, z.2.2.2.2) ∈ S ∧ z.2.1 ≠ z.2.2.2.1})
      (fun w _ _ => (hΦ.of_le (by simp)).contDiffAt) fun w hw _ y => ?_)
    · rintro θ ⟨z, hz, h0⟩
      refine ⟨z, ⟨mem_univ _, hz⟩, h0, fun hs => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := ((fderiv ℝ Φ (θ, z)).comp
          (ContinuousLinearMap.inr ℝ (V × V) (ℝ × ℝ × ℝ × ℝ × ℝ))).toLinearMap) hs
      simp at this
    · obtain ⟨θ, s, x, t, x', t'⟩ := w
      obtain ⟨-, hz, hz', hne⟩ := hw
      rw [((hΦ.differentiable (by simp) _).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_left θ (s, x, t, x', t'))).unique
        (((hdθ θ s x).sub_const ((F.tangle s).component k t)).prodMk
          ((hdθ θ s x').sub_const ((F.tangle s).component l t')))]
      obtain ⟨v, hv⟩ := hchart s (barPoint x + lin s x θ) y.1
      obtain ⟨v', hv'⟩ := hchart s (barPoint x' + lin s x' θ) y.2
      set c := timeCutOff a b s * slotCutOff N (barPoint x)
      set c' := timeCutOff a b s * slotCutOff N (barPoint x')
      have hc : c ≠ 0 := hcoef _ hz
      have hc' : c' ≠ 0 := hcoef _ hz'
      have hne' : x - x' ≠ 0 := sub_ne_zero.2 hne
      set η₂ := (x - x')⁻¹ • (c⁻¹ • v - c'⁻¹ • v')
      have l1 : lin s x (c⁻¹ • v - x • η₂, η₂) = v := by
        show c • (c⁻¹ • v - x • η₂ + x • η₂) = v
        rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ hc, one_smul]
      have l2 : lin s x' (c⁻¹ • v - x • η₂, η₂) = v' := by
        show c' • (c⁻¹ • v - x • η₂ + x' • η₂) = v'
        simp only [η₂]
        match_scalars <;> field_simp <;> ring
      refine ⟨(c⁻¹ • v - x • η₂, η₂), Prod.ext ?_ ?_⟩
      · show fderiv ℝ (F.chart s) (barPoint x + lin s x θ) (lin s x _) = y.1
        rw [l1, hv]
      · show fderiv ℝ (F.chart s) (barPoint x' + lin s x' θ) (lin s x' _) = y.2
        rw [l2, hv']
  -- a small good pair of vectors
  have hslab : ∀ᶠ θ in 𝓝 (0 : V × V), ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) (N + 2 + 1),
      M θ z.1 (barPoint z.2) 2 ∈ Ioo (0 : ℝ) 1 :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => by
      refine ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).continuous.comp
        (hM.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
          (contDiff_barPoint.continuous.comp continuous_snd.snd))))).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ?_)
      simpa [M, displacement] using F.mem_slab z.1 z.2 hz.2
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1
    (((eventually_displacement_small (N := N) (a := a) (b := b) one_half_pos).and hslab :
      ∀ᶠ θ in 𝓝 (0 : V × V), _))
  obtain ⟨θ, hθ, hgood⟩ := not_subset.1 fun hsub =>
    (Metric.measure_ball_pos μ (0 : V × V) hr).ne' <| measure_mono_null hsub <|
      measure_union_null (measure_iUnion_null h1) <| measure_union_null
        (measure_union_null (measure_iUnion_null fun k => h2 k 0)
          (measure_iUnion_null fun k => h2 k ((N : ℝ) + 2 + 1)))
        (measure_iUnion_null fun k => measure_iUnion_null fun l => h3 k l)
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hgood
  obtain ⟨g1, ⟨g20, g21⟩, g3⟩ := hgood
  obtain ⟨hsmall, hin⟩ := hrsub hθ
  let F' : BarFamily d :=
    { F with
      chart := M θ
      smooth_chart := hM.comp (f := fun q : ℝ × V => (θ, q)) (by fun_prop)
      isPositiveEmbedding := fun s => isPositiveEmbedding_comp_displacement
        (F.isPositiveEmbedding s)
        ((contDiff_displacement a b).comp (f := fun x : V => (θ, s, x)) (by fun_prop))
        fun x => by exact_mod_cast (hsmall s x).le
      mem_slab := fun s x hx => by
        by_cases hs : s ∈ Ioo a b
        · exact hin (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩
        · simpa [M, displacement_outside hs] using F.mem_slab s x hx
      root_eq := fun p s => by
        simpa [M, barPoint, displacement_slot] using F.root_eq p s
      straight := by
        obtain ⟨ε, hε, hline⟩ := F.straight
        exact ⟨ε, hε, fun p s z hz => by simpa [M, displacement_slot] using hline p s z hz⟩ }
  have hS : ∀ q ∈ F'.meetings, q.1 ∈ Icc a b → (q.1, q.2.1, q.2.2.2) ∈ S := by
    rintro ⟨s, x, k, t⟩ ⟨hx, ht, hne, he⟩ hs
    refine ⟨?_, hx, hne⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact absurd rfl (ha (a, x, k, t) ⟨hx, ht, hne, by
        simpa [F', M, displacement_outside] using he⟩)
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · exact absurd rfl (hb (s, x, k, t) ⟨hx, ht, hne, by
        simpa [F', M, displacement_outside] using he⟩)
    exact ⟨h1, h2⟩
  have hzero : ∀ q ∈ F'.meetings,
      M θ q.1 (barPoint q.2.1) - (F.tangle q.1).component q.2.2.1 q.2.2.2 = 0 := fun q hq =>
    sub_eq_zero.2 hq.2.2.2
  refine ⟨F', rfl, rfl, fun s hs => funext fun x => by simp [F', M, displacement_outside hs], ?_,
    fun q hq hs => ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun q' hq' e => ?_⟩⟩
  · -- finitely many
    by_contra hinf
    obtain ⟨k, hk⟩ : ∃ k, {z : ℝ × ℝ × ℝ |
        (z.1, z.2.1, k, z.2.2) ∈ F'.meetings ∧ z.1 ∈ Icc a b}.Infinite := by
      by_contra! hfin
      refine hinf ((finite_iUnion fun k =>
        (hfin k).image fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, k, z.2.2)).subset ?_)
      rintro ⟨s, x, k, t⟩ hq
      exact mem_iUnion.2 ⟨k, (s, x, t), hq, rfl⟩
    obtain ⟨z, ⟨hs, hx, ht⟩, hz⟩ := hk.exists_accPt_of_subset_isCompact
      (isCompact_Icc.prod ((isCompact_Icc (a := (0 : ℝ)) (b := (N : ℝ) + 2 + 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))))
      fun z hz => ⟨hz.2, hz.1.1, hz.1.2.1⟩
    have hcont : Continuous fun z : ℝ × ℝ × ℝ =>
        F'.chart z.1 (barPoint z.2.1) - (F'.tangle z.1).component k z.2.2 :=
      ((F'.smooth_chart.comp (contDiff_fst.prodMk (contDiff_barPoint.comp contDiff_snd.fst))).sub
        ((hco k).comp (contDiff_fst.prodMk contDiff_snd.snd))).continuous
    have h0 : F'.chart z.1 (barPoint z.2.1) - (F'.tangle z.1).component k z.2.2 = 0 :=
      closure_minimal (fun w hw => sub_eq_zero.2 hw.1.2.2.2)
        (isClosed_eq hcont continuous_const) (mem_closure_iff_clusterPt.2 hz.clusterPt)
    have hfreq := accPt_iff_frequently_nhdsNE.1 hz
    by_cases hmid : ∃ p : Fin (N + 2), z.2.1 = (p : ℕ) + 1
    · obtain ⟨p, hp⟩ := hmid
      have hev := F'.eventually_eq_middle p z.1 k ht (hp ▸ sub_eq_zero.1 h0)
      rw [← hp] at hev
      obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually (hev.filter_mono nhdsWithin_le_nhds)).exists
      exact hw.1.2.2.1 p (hw' hw.1.2.2.2 ▸ hp)
    · push Not at hmid
      have hev := eventually_ne_of_surjective
        (g := fun z : ℝ × ℝ × ℝ => M θ z.1 (barPoint z.2.1) - (F.tangle z.1).component k z.2.2)
        (((hM.comp (contDiff_const.prodMk (contDiff_fst.prodMk
          (contDiff_barPoint.comp contDiff_snd.fst)))).sub
          ((hco k).comp (contDiff_fst.prodMk contDiff_snd.snd))).differentiable (by simp) z)
        (g1 k z (hS (z.1, z.2.1, k, z.2.2) ⟨hx, ht, hmid, sub_eq_zero.1 h0⟩ hs) h0)
      obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually hev).exists
      exact hw' ((sub_eq_zero.2 hw.1.2.2.2).trans h0.symm)
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ (fun r : ℝ × ℝ × ℝ => F'.chart r.1 (barPoint r.2.1) -
        (F'.tangle r.1).component q.2.2.1 r.2.2) (q.1, q.2.1, q.2.2.2)).toLinearMap)).2
      (g1 q.2.2.1 _ (hS q hq hs) (hzero q hq))
  · refine hq.1.1.lt_of_ne fun e => g20 q.2.2.1 (q.1, q.2.2.2) ?_ ?_
    · rw [e]; exact hS q hq hs
    · rw [e]; exact hzero q hq
  · refine hq.1.2.lt_of_ne fun e => g21 q.2.2.1 (q.1, q.2.2.2) ?_ ?_
    · rw [← e]; exact hS q hq hs
    · rw [← e]; exact hzero q hq
  · refine hq.2.1.1.lt_of_ne fun e => ?_
    have := (F'.mem_slab q.1 q.2.1 hq.1).1
    rw [hq.2.2.2, ← e, (component_two_zero _ _).1] at this
    exact lt_irrefl _ this
  · refine hq.2.1.2.lt_of_ne fun e => ?_
    have := (F'.mem_slab q.1 q.2.1 hq.1).2
    rw [hq.2.2.2, e, (component_two_zero _ _).2] at this
    exact lt_irrefl _ this
  · obtain ⟨s, x, k, t⟩ := q
    obtain ⟨s', x', k', t'⟩ := q'
    obtain rfl : s' = s := e
    rcases eq_or_ne x x' with rfl | hne
    · obtain ⟨rfl, rfl⟩ := (F.tangle s').component_injective hq'.2.1 hq.2.1
        (hq'.2.2.2.symm.trans hq.2.2.2)
      rfl
    · exact absurd (Prod.mk_eq_zero.2 ⟨hzero _ hq, hzero _ hq'⟩)
        (g3 k k' (s', x, t, x', t') ⟨hS _ hq hs, hS _ hq' hs, hne⟩)

end BarFamily

end SlabTangle

end Canon
