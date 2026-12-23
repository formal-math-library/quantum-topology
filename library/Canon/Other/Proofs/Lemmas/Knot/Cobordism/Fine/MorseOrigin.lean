import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseWindow

/-!
# The special point of a normal form

Over the disc of a surface in normal form the time has one critical point, over the origin. It is
non-degenerate, and at a saddle no extremum.

## Main results

* `LinkCobordism.HasMorseForm.isNondegenerateCriticalPoint`;
* `LinkCobordism.HasMorseForm.eq_origin_of_isCriticalPoint`;
* `LinkCobordism.HasMorseForm.not_isLocalExtrOn`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism.HasMorseForm

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t σ σ' r δ : ℝ} {h : ℝ × ℝ → ℝ}

/-- The point of a normal form over a point of the plane. -/
private def lift (t σ σ' : ℝ) (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : SpaceTime :=
  (!₂[v.1, v.2, h v], t + σ * v.1 ^ 2 + σ' * v.2 ^ 2)

private theorem contDiff_lift (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (lift t σ σ' h) := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (by fun_prop)
  fin_cases i <;> simp <;> fun_prop

/-- Near a parameter over the open disc and within the window the lift is on the surface. -/
private theorem eventually_lift_mem (hf : T.HasMorseForm t σ σ' r δ h) {v₀ : ℝ × ℝ}
    (hv : v₀.1 ^ 2 + v₀.2 ^ 2 < r ^ 2) (hq : |σ * v₀.1 ^ 2 + σ' * v₀.2 ^ 2| < δ) :
    ∀ᶠ v in 𝓝 v₀, lift t σ σ' h v ∈ T.carrier := by
  have h1 : ∀ᶠ v in 𝓝 v₀, v.1 ^ 2 + v.2 ^ 2 < r ^ 2 :=
    (by fun_prop : Continuous fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2).continuousAt
      |>.eventually_lt continuousAt_const hv
  have h2 : ∀ᶠ v in 𝓝 v₀, |σ * v.1 ^ 2 + σ' * v.2 ^ 2| < δ :=
    (by fun_prop : Continuous fun v : ℝ × ℝ => |σ * v.1 ^ 2 + σ' * v.2 ^ 2|).continuousAt
      |>.eventually_lt continuousAt_const hq
  filter_upwards [h1, h2] with v hv hv'
  exact (hf _ _ (by simpa [lift, add_assoc] using hv'.le) (by simpa [lift] using hv.le)).2
    ⟨by simp, by simp⟩

/-- A point of the surface over the disc within the window is the lift of its shadow. -/
private theorem lift_shadowPoint (hf : T.HasMorseForm t σ σ' r δ h) {p : SpaceTime}
    (hp : p ∈ T.carrier) (hτ : |p.2 - t| ≤ δ) (hd : p.1 0 ^ 2 + p.1 1 ^ 2 ≤ r ^ 2) :
    lift t σ σ' h (shadowPoint p) = p := by
  obtain ⟨h2, hu⟩ := (hf p.1 p.2 hτ hd).1 hp
  refine Prod.ext (PiLp.ext fun i => ?_) hu.symm
  fin_cases i <;> simp [lift, shadowPoint, h2]

/-- Over the origin the time has a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint (hf : T.HasMorseForm t σ σ' r δ h) (hh : ContDiff ℝ ∞ h)
    (hr : 0 < r) (hδ : 0 < δ) (ht : t ∈ Ioo (0 : ℝ) 1) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    T.IsNondegenerateCriticalPoint (!₂[0, 0, h 0], t) := by
  set p : SpaceTime := (!₂[0, 0, h 0], t)
  have hp0 : lift t σ σ' h 0 = p := by simp [lift, p]
  have hev := eventually_lift_mem hf (v₀ := 0) (by simp [sq_pos_of_pos hr]) (by simpa using hδ)
  -- the squares have no first derivative at the origin
  let F : SpaceTime → ℝ := fun q => q.2 - (t + σ * q.1 0 ^ 2 + σ' * q.1 1 ^ 2)
  have hx : ∀ i : Fin 3, HasFDerivAt (fun q : SpaceTime => q.1 i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) p := fun i =>
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
  have hF : HasFDerivAt F (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) p := by
    refine (hasFDerivAt_snd.sub ((((hx 0).pow 2).const_mul σ).const_add t |>.add
      (((hx 1).pow 2).const_mul σ'))).congr_fderiv ?_
    ext v <;> simp [p]
  have hker : ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 := fun v hv => by
    refine tangentSpan_le_ker (S := T.carrier) hF ?_ hv
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((by fun_prop : Continuous fun q : SpaceTime => q.1 0 ^ 2 + q.1 1 ^ 2).continuousAt
        |>.eventually_lt continuousAt_const (by simp [p, sq_pos_of_pos hr] :
          p.1 0 ^ 2 + p.1 1 ^ 2 < r ^ 2)).and
      ((by fun_prop : Continuous fun q : SpaceTime => |q.2 - t|).continuousAt
        |>.eventually_lt continuousAt_const (by simpa [p] using hδ : |p.2 - t| < δ)))] with q hq hq'
    simp [F, p, ((hf q.1 q.2 hq'.2.le hq'.1.le).1 hq).2]
  refine ⟨⟨hp0 ▸ hev.self_of_nhds, hker⟩, ht, lift t σ σ' h, (contDiff_lift hh).contDiffAt, hp0,
    ?_, hev, ?_⟩
  · intro u u' e
    let π : SpaceTime →L[ℝ] ℝ × ℝ :=
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)
    have h1 := π.hasFDerivAt.comp (0 : ℝ × ℝ)
      ((contDiff_lift (t := t) (σ := σ) (σ' := σ') hh).differentiable (by simp) 0).hasFDerivAt
    rw [show ⇑π ∘ lift t σ σ' h = id from funext fun v => by simp [π, lift]] at h1
    have h2 := h1.unique (hasFDerivAt_id 0)
    exact (DFunLike.congr_fun h2 u).symm.trans ((congrArg π e).trans (DFunLike.congr_fun h2 u'))
  · set B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
      ((2 * σ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((2 * σ') • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : (fderiv ℝ fun v => (lift t σ σ' h v).2) = fun v => B v := funext fun v => by
      refine HasFDerivAt.fderiv ((((hasFDerivAt_fst (p := v)).pow 2).const_mul σ).const_add t
        |>.add (((hasFDerivAt_snd (p := v)).pow 2).const_mul σ') |>.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun u => ?_
      simp [B]
      ring
    rw [hd, B.hasFDerivAt.fderiv]
    intro u u' e
    refine Prod.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero hσ) ?_)
      (mul_left_cancel₀ (mul_ne_zero two_ne_zero hσ') ?_)
    · simpa [B] using congrArg (fun L => L (1, 0)) e
    · simpa [B] using congrArg (fun L => L (0, 1)) e

/-- Over the open disc there is no other critical point. -/
theorem eq_origin_of_isCriticalPoint (hf : T.HasMorseForm t σ σ' r δ h) (hh : ContDiff ℝ ∞ h)
    (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) {p : SpaceTime} (hc : T.IsCriticalPoint p)
    (hτ : |p.2 - t| < δ) (hd : p.1 0 ^ 2 + p.1 1 ^ 2 < r ^ 2) : p = (!₂[0, 0, h 0], t) := by
  set v₀ := shadowPoint p with hv₀
  have hp : lift t σ σ' h v₀ = p := lift_shadowPoint hf hc.1 hτ.le hd.le
  have hq : σ * v₀.1 ^ 2 + σ' * v₀.2 ^ 2 = p.2 - t := by
    have := congrArg Prod.snd hp
    simp [lift] at this
    linarith
  set u : ℝ × ℝ := (σ * v₀.1, σ' * v₀.2)
  have hline : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
  have hcurve := ((contDiff_lift (t := t) (σ := σ) (σ' := σ') hh).differentiable (by simp)
    v₀).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hmem := mem_tangentSpan_of_eventually (S := T.carrier) hcurve
    ((Continuous.tendsto' (f := fun s : ℝ => v₀ + s • u) (by fun_prop) 0 v₀ (by simp)).eventually
      (eventually_lift_mem hf hd (hq.symm ▸ hτ)))
  have h0 := hc.2 (fderiv ℝ (lift t σ σ' h) v₀ u) (by simpa [tangentSpan, hp] using hmem)
  have htime : HasDerivAt (fun s : ℝ => t + σ * (v₀.1 + s * u.1) ^ 2 + σ' * (v₀.2 + s * u.2) ^ 2)
      (2 * ((σ * v₀.1) ^ 2 + (σ' * v₀.2) ^ 2)) 0 :=
    ((((((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add v₀.1).pow 2).const_mul σ).const_add t
      |>.add (((((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add v₀.2).pow 2).const_mul σ')
      ).congr_deriv (by simp [u]; ring)
  have h1 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hcurve
  have h2 := h1.unique (htime.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [lift]))
  simp only [ContinuousLinearMap.coe_snd'] at h2
  rw [h2] at h0
  have e₁ : v₀.1 = 0 := by
    have : (σ * v₀.1) ^ 2 = 0 := by nlinarith [sq_nonneg (σ * v₀.1), sq_nonneg (σ' * v₀.2)]
    exact (mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)).resolve_left hσ
  have e₂ : v₀.2 = 0 := by
    have : (σ' * v₀.2) ^ 2 = 0 := by nlinarith [sq_nonneg (σ * v₀.1), sq_nonneg (σ' * v₀.2)]
    exact (mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)).resolve_left hσ'
  rw [← hp, show v₀ = 0 from Prod.ext e₁ e₂]
  simp [lift]

/-- At a saddle the time has no extremum over the origin. -/
theorem not_isLocalExtrOn (hf : T.HasMorseForm t 1 (-1) r δ h) (hh : ContDiff ℝ ∞ h)
    (hr : 0 < r) (hδ : 0 < δ) :
    ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier (!₂[0, 0, h 0], t) := by
  set p : SpaceTime := (!₂[0, 0, h 0], t)
  have hp0 : lift t 1 (-1) h 0 = p := by simp [lift, p]
  have hev := eventually_lift_mem hf (v₀ := 0) (by simp [sq_pos_of_pos hr]) (by simpa using hδ)
  -- the time along either axis
  have key : ∀ (d : ℝ × ℝ) {P : ℝ → Prop}, (∀ᶠ q in 𝓝[T.carrier] p, P q.2) →
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ P (lift t 1 (-1) h (s • d)).2 := fun d P hP => by
    have hd : Tendsto (fun s : ℝ => s • d) (𝓝[≠] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun s : ℝ => lift t 1 (-1) h (s • d)) (𝓝[≠] 0) (𝓝[T.carrier] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hp0 ▸ ((contDiff_lift hh).continuous.tendsto 0).comp hd,
        hd.eventually hev⟩
    exact eventually_mem_nhdsWithin.and (ht.eventually hP)
  rintro (hmin | hmax)
  · obtain ⟨s, hs, hle⟩ := (key (0, 1) (P := fun x => p.2 ≤ x) hmin).exists
    simp [lift, p] at hle
    exact hs hle
  · obtain ⟨s, hs, hle⟩ := (key (1, 0) (P := fun x => x ≤ p.2) hmax).exists
    simp [lift, p] at hle
    exact hs hle

end Canon.LinkCobordism.HasMorseForm
