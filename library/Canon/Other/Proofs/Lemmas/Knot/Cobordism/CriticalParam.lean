import Canon.Other.Proofs.Knot.Cobordism.CriticalPoint
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Mathlib.Topology.Order.LocalExtr

/-!
# Critical points in parametrisations

A parametrisation of a surface in which the time is a function, with non-zero derivative, of a
non-degenerate sum of two squares shows a non-degenerate critical point, at a saddle no extremum;
where the surface lies in a horizontal level set, the spatial gradient vanishes at critical points.

## Main results

* `LinkCobordism.isNondegenerateCriticalPoint_of_squares`,
  `LinkCobordism.not_isLocalExtrOn_of_squares`;
* `LinkCobordism.IsCriticalPoint.eq_zero_of_linear`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {f : ℝ × ℝ → SpaceTime} {g : ℝ → ℝ} {σ σ' : ℝ}

/-- Where the time is a function, of non-zero derivative, of a non-degenerate sum of squares, the
middle is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint_of_squares (hint : (f 0).2 ∈ Ioo (0 : ℝ) 1)
    (hf : ContDiffAt ℝ ∞ f 0) (hinj : Injective (fderiv ℝ f 0))
    (hmem : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier) (hg : ContDiffAt ℝ ∞ g 0) (hg' : deriv g 0 ≠ 0)
    (htime : ∀ᶠ y in 𝓝 0, (f y).2 = g (σ * y.1 ^ 2 + σ' * y.2 ^ 2)) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) :
    T.IsNondegenerateCriticalPoint (f 0) := by
  set q : ℝ × ℝ → ℝ := fun y => σ * y.1 ^ 2 + σ' * y.2 ^ 2
  set B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
    ((2 * σ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((2 * σ') • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hq : ∀ y, HasFDerivAt q (B y) y := fun y =>
    ((((hasFDerivAt_fst (p := y)).pow 2).const_mul σ).add
      (((hasFDerivAt_snd (p := y)).pow 2).const_mul σ')).congr_fderiv
      (ContinuousLinearMap.ext fun u => by simp [B]; ring)
  have hq0 : q 0 = 0 := by simp [q]
  have hqc : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa [hq0] using (hq 0).continuousAt.tendsto
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := 2) (WithTop.coe_le_coe.2 le_top) (by simp)
  have hgd : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ g (q y) := by
    filter_upwards [hqc.eventually (eventually_mem_nhds_iff.2 hU)] with y hy
    exact (hgU.contDiffAt hy).differentiableAt (by simp)
  have hfd : (fderiv ℝ fun y => (f y).2) =ᶠ[𝓝 0] fun y => deriv g (q y) • B y := by
    filter_upwards [htime.eventually_nhds, hgd] with y hy hgy
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun z => (f z).2) (f := fun z => g (q z)) hy]
    exact (hgy.hasDerivAt.comp_hasFDerivAt y (hq y)).fderiv
  have hdg : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 := (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hhess : HasFDerivAt (fderiv ℝ fun y => (f y).2) (deriv g 0 • B) 0 := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hfd
    have h := (HasFDerivAt.comp (0 : ℝ × ℝ) (g := deriv g) (hq0.symm ▸ hdg.hasFDerivAt :
      HasFDerivAt (deriv g) _ (q 0)) (hq 0)).smul B.hasFDerivAt
    exact h.congr_fderiv (by simp [hq0])
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hzero : ∀ u, (fderiv ℝ f 0 u).2 = 0 := fun u => by
    have e := hfd.self_of_nhds
    rw [hd.snd.fderiv] at e
    simpa using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M u) e
  have hp : f 0 ∈ T.carrier := hmem.self_of_nhds
  refine ⟨⟨hp, fun v hv => ?_⟩, hint, f, hf, rfl, hinj, hmem, ?_⟩
  · have hu : ∀ u, fderiv ℝ f 0 u ∈ tangentSpan T.carrier (f 0) := fun u => by
      have hline : HasDerivAt (fun s : ℝ => s • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      have h := mem_tangentSpan_of_eventually (S := T.carrier)
        (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
        ((Continuous.tendsto' (f := fun s : ℝ => s • u) (by fun_prop) 0 0 (by simp)).eventually
          hmem)
      simpa [tangentSpan] using h
    obtain ⟨a₀, a₁, hli, heq, -⟩ := T.exists_curves hp
    let D : (ℝ × ℝ) →ₗ[ℝ] tangentSpan T.carrier (f 0) :=
      (fderiv ℝ f 0).toLinearMap.codRestrict _ hu
    have hD : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
      simp)).1 fun u u' e => hinj (congrArg Subtype.val e)
    obtain ⟨u, hu'⟩ := hD ⟨v, hv⟩
    rw [← show fderiv ℝ f 0 u = v from congrArg Subtype.val hu']
    exact hzero u
  · rw [hhess.fderiv]
    intro u u' e
    refine Prod.ext (mul_left_cancel₀ (mul_ne_zero hg' (mul_ne_zero two_ne_zero hσ)) ?_)
      (mul_left_cancel₀ (mul_ne_zero hg' (mul_ne_zero two_ne_zero hσ')) ?_)
    · simpa [B, mul_assoc] using congrArg (fun M => M (1, 0)) e
    · simpa [B, mul_assoc] using congrArg (fun M => M (0, 1)) e

/-- A map with a differentiable left inverse has injective derivative. -/
theorem injective_fderiv_of_leftInverse {G : SpaceTime → ℝ × ℝ} (hG : DifferentiableAt ℝ G (f 0))
    (hf : DifferentiableAt ℝ f 0) (h : ∀ᶠ y in 𝓝 0, G (f y) = y) : Injective (fderiv ℝ f 0) := by
  have h1 := ((hG.hasFDerivAt.comp (0 : ℝ × ℝ) hf.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := id) (h.mono fun y hy => hy.symm)).unique (hasFDerivAt_id 0)
  exact LeftInverse.injective (g := fderiv ℝ G (f 0)) fun u => DFunLike.congr_fun h1 u

/-- At a saddle so given the time has no extremum. -/
theorem not_isLocalExtrOn_of_squares (hf : ContinuousAt f 0)
    (hmem : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier) (hg' : deriv g 0 ≠ 0)
    (htime : ∀ᶠ y in 𝓝 0, (f y).2 = g (y.1 ^ 2 - y.2 ^ 2)) :
    ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier (f 0) := by
  intro h
  -- every small number is such a difference of squares
  set s : ℝ → ℝ × ℝ := fun x => (√(max x 0), √(max (-x) 0))
  have hs : Tendsto s (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous s).tendsto' 0 0 (by simp [s])
  have hsq : ∀ x, (s x).1 ^ 2 - (s x).2 ^ 2 = x := fun x => by
    simp only [s, Real.sq_sqrt (le_max_right _ _)]
    rcases le_total x 0 with hx | hx <;> simp [hx]
  have h0 : (f 0).2 = g 0 := by simpa using htime.self_of_nhds
  have ht : Tendsto (fun x => f (s x)) (𝓝 0) (𝓝[T.carrier] (f 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hf.tendsto.comp hs, hs.eventually hmem⟩
  have he : ∀ᶠ x in 𝓝 0, (f (s x)).2 = g x := (hs.eventually htime).mono fun x hx => by
    rw [hx, hsq]
  refine hg' (IsLocalExtr.deriv_eq_zero (?_ : IsLocalExtr g 0))
  rcases h with hmin | hmax
  · exact .inl (((ht.eventually hmin).and he).mono fun x hx => by rw [← h0, ← hx.2]; exact hx.1)
  · exact .inr (((ht.eventually hmax).and he).mono fun x hx => by rw [← h0, ← hx.2]; exact hx.1)

/-- A critical point of a surface whose tangent vectors are horizontal in space and satisfy one
linear equation has no spatial part in the equation. -/
theorem IsCriticalPoint.eq_zero_of_linear {p : SpaceTime} (hc : T.IsCriticalPoint p) {a b c : ℝ}
    (h : ∀ u ∈ tangentSpan T.carrier p, u.1 2 = 0 ∧ a * u.1 0 + b * u.1 1 + c * u.2 = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  have hab : a ^ 2 + b ^ 2 ≠ 0 := fun e => hne
    ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a, sq_nonneg b]),
      pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg a, sq_nonneg b])⟩
  set w : SpaceTime := (!₂[-b, a, 0], 0)
  have hle : tangentSpan T.carrier p ≤ Submodule.span ℝ {w} := fun u hu => by
    obtain ⟨h2, heq⟩ := h u hu
    have ht : u.2 = 0 := hc.2 u hu
    rw [ht, mul_zero, add_zero] at heq
    refine Submodule.mem_span_singleton.2 ⟨(a * u.1 1 - b * u.1 0) / (a ^ 2 + b ^ 2), ?_⟩
    refine Prod.ext (PiLp.ext fun i => ?_) (by simp [w, ht])
    fin_cases i
    · simp [w]
      field_simp
      linear_combination (-a) * heq
    · simp [w]
      field_simp
      linear_combination (-b) * heq
    · simp [w, h2]
  obtain ⟨a₀, a₁, hli, hspan, -⟩ := T.exists_curves hc.1
  have h1 := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({w} : Set SpaceTime))
  rw [hspan, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli] at h1
  simp at h1

end Canon.LinkCobordism
