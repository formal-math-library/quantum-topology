/-
Gray stability: a family of contact forms is pulled back to multiples of the first one.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.GrayStability.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gray stability

On a closed manifold a family of one-forms that is smooth in time and point and non-degenerate is
carried, by the isotopy along the field of Gray's trick, to positive multiples of its first form:
the value `g` of the form on a transported vector solves `g' = μ g`.

## Main results

* `GrayTrick.exists_isotopy_field`: the isotopy, with its field.
* `GrayTrick.exists_isotopy_pullback_eq_smul`: Gray stability.
-/

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace GrayTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {A : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- A family with its time reparametrised by a smooth map is one again. -/
theorem IsGrayFamily.reparam (h : IsGrayFamily A) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    IsGrayFamily fun t => A (σ t) where
  contDiffOn x₀ := (h.contDiffOn x₀).comp
    ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨trivial, hp.2⟩
  exists_ne_zero t := h.exists_ne_zero (σ t)
  eq_zero t := h.eq_zero (σ t)

omit [FiniteDimensional ℝ E] in
/-- Where a family is constant in time, its field vanishes. -/
theorem field_eq_zero_of_eventually (h : IsGrayFamily A) {t : ℝ} (x : M)
    (hc : ∀ᶠ s in 𝓝 t, A s = A t) : field A t x = 0 := by
  set z := extChartAt 𝓘(ℝ, E) x x
  have hd := (h.contDiffAt_coordForm x (p := (t, z)) (mem_extChartAt_target x)).differentiableAt
    (by simp)
  have hl : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have h1 := HasFDerivAt.comp_hasDerivAt (l := coordForm A x) (f := fun s : ℝ => (s, z)) t
    hd.hasFDerivAt hl
  have h2 : (coordForm A x ∘ fun s : ℝ => (s, z)) =ᶠ[𝓝 t] fun _ => coordForm A x (t, z) := by
    filter_upwards [hc] with s hs
    simp only [comp_apply, coordForm, hs]
  have h3 : fderiv ℝ (coordForm A x) (t, z) (1, 0) = 0 :=
    (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t _)
  rw [field, coordSolve, h3, solve_zero]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The field of a family run through the smooth step vanishes off the unit interval. -/
theorem IsGrayFamily.field_reparam_eq_zero (h : IsGrayFamily A) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1)
    (x : M) : field (fun t => A (Real.smoothTransition t)) t x = 0 := by
  refine field_eq_zero_of_eventually (h.reparam Real.smoothTransition.contDiff) x ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht | ht
  · filter_upwards [eventually_lt_nhds ht] with s hs
    rw [Real.smoothTransition.zero_of_nonpos hs.le, Real.smoothTransition.zero_of_nonpos ht.le]
  · filter_upwards [eventually_gt_nhds ht] with s hs
    rw [Real.smoothTransition.one_of_one_le hs.le, Real.smoothTransition.one_of_one_le ht.le]

/-- **The equation of a transported vector.**  Along maps `φ t` with the velocity of Gray's field,
`g t = A t (φ t x) (Dφ t v)` satisfies `g' = μ g`. -/
theorem hasDerivAt_value (h : IsGrayFamily A) {φ : ℝ → M → M}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => φ p.1 p.2))
    {U : Set ℝ} (hU : IsOpen U)
    (hvel : ∀ s ∈ U, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ s x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field A s (φ s x) : E)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (x : M) (v : E) :
    HasDerivAt (fun t => A t (φ t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v])
      (multiplier A t₀ (φ t₀ x) * A t₀ (φ t₀ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t₀) x v]) t₀ := by
  set y₀ := φ t₀ x with hy₀
  set c₀ := extChartAt 𝓘(ℝ, E) x with hc₀
  set c₁ := extChartAt 𝓘(ℝ, E) y₀ with hc₁
  set z₀ := c₀ x with hz₀
  let Φ : ℝ × E → E := fun p => c₁ (φ p.1 (c₀.symm p.2))
  have hx0 : c₀.symm z₀ = x := c₀.left_inv (mem_extChartAt_source x)
  have hΦ0 : Φ (t₀, z₀) = c₁ y₀ := by simp only [Φ, hx0]; rfl
  have hin : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => φ p.1 (c₀.symm p.2)) (t₀, z₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₀.symm z₀ :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    exact (hφ (t₀, c₀.symm z₀)).comp (t₀, z₀)
      (((contDiff_fst (E := ℝ) (F := E)).contMDiff.contMDiffAt).prodMk
        (h1.comp (t₀, z₀) (contDiff_snd (E := ℝ) (F := E)).contMDiff.contMDiffAt))
  have hΦ : ContDiffAt ℝ ∞ Φ (t₀, z₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp (t₀, z₀) ?_ hin
    show ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c₁ (φ t₀ (c₀.symm z₀))
    rw [hx0]
    exact contMDiffAt_extChartAt
  have hsrc : ∀ᶠ p in 𝓝 (t₀, z₀), φ p.1 (c₀.symm p.2) ∈ c₁.source :=
    hin.continuousAt.preimage_mem_nhds
      (by simp only [hx0]; exact extChartAt_source_mem_nhds y₀)
  let F : ℝ × E → E := fun p => (coordSolve A y₀ p).1
  have hflow : ∀ᶠ p in 𝓝 (t₀, z₀), fderiv ℝ Φ p (1, 0) = F (p.1, Φ p) := by
    filter_upwards [hsrc, (hΦ.of_le (m := 1) (by simp)).eventually (by simp),
      (hU.preimage continuous_fst).mem_nhds (x := (t₀, z₀)) ht₀] with p hp hΦp hpU
    have hp' : φ p.1 (c₀.symm p.2) ∈ (chartAt E y₀).source := by
      rwa [← extChartAt_source 𝓘(ℝ, E)]
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hp').hasMFDerivAt.comp p.1
      (hvel p.1 hpU (c₀.symm p.2))
    rw [hasMFDerivAt_iff_hasFDerivAt,
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange hp'] at h1
    have h2 : HasFDerivAt (fun s => Φ (s, p.2))
        ((fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ ℝ E)) p.1 :=
      HasFDerivAt.comp (g := Φ) (f := fun s : ℝ => (s, p.2)) p.1
        (hΦp.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left p.1 p.2)
    have h3 := DFunLike.congr_fun (h2.unique h1) (1 : ℝ)
    show _ = (coordSolve A y₀ (p.1, c₁ (φ p.1 (c₀.symm p.2)))).1
    rw [hc₁, solve_coordForm h y₀ hp]
    refine Eq.trans ?_ (h3.trans ?_)
    · rfl
    · show tangentCoordChange 𝓘(ℝ, E) _ y₀ _ ((1 : ℝ) • field A p.1 (φ p.1 (c₀.symm p.2))) = _
      rw [one_smul]
  have hT : ∀ᶠ q in 𝓝 (t₀, Φ (t₀, z₀)), q.2 ∈ c₁.target := by
    rw [hΦ0]
    exact ((isOpen_extChartAt_target y₀).preimage continuous_snd).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℝ, E)) y₀)
  have heq : ∀ u, fderiv ℝ (coordForm A y₀) (t₀, Φ (t₀, z₀)) (1, 0) u +
      curl (coordForm A y₀) (t₀, Φ (t₀, z₀)) (F (t₀, Φ (t₀, z₀))) u =
        multiplier A t₀ y₀ * coordForm A y₀ (t₀, Φ (t₀, z₀)) u := by
    intro u
    rw [hΦ0]
    exact (solve_apply (h.isNondegenerate y₀ (mem_extChartAt_target y₀)) _ u).1
  have key := hasDerivAt_transport (a := coordForm A y₀) (F := F) v
    (hΦ.of_le (by exact WithTop.coe_le_coe.2 le_top))
    ((h.contDiffAt_coordForm y₀ hT.self_of_nhds).differentiableAt (by simp))
    ((h.contDiffAt_coordSolve y₀ hT.self_of_nhds).fst.differentiableAt (by simp))
    hflow (by
      filter_upwards [hT] with q hq
      exact (solve_apply (h.isNondegenerate y₀ hq) _ 0).2) heq
  have hval : ∀ᶠ t in 𝓝 t₀, A t (φ t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v] =
      coordForm A y₀ (t, Φ (t, z₀)) (fderiv ℝ Φ (t, z₀) (0, v)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hsrc.and ((hΦ.of_le (m := 1) (by simp)).eventually (by simp)))] with t ht
    obtain ⟨ht1, hΦt⟩ := ht
    change φ t (c₀.symm z₀) ∈ c₁.source at ht1
    rw [hx0] at ht1
    have ht' : φ t x ∈ (chartAt E y₀).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x :=
      ((hφ.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c₁ (φ t x) :=
      mdifferentiableAt_extChartAt ht'
    have e1 := (hc.comp x hd).mfderiv
    rw [mfderiv_comp x hc hd, Manifold.mfderiv_extChartAt_eq_tangentCoordChange ht'] at e1
    have e2 : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x (c₁ ∘ φ t) = fun z => Φ (t, z) := by
      funext z
      simp [writtenInExtChartAt, Φ, hc₀, chartAt_self_eq]
    have e3 : fderivWithin ℝ (fun z => Φ (t, z)) (range 𝓘(ℝ, E)) z₀ =
        (fderiv ℝ Φ (t, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
      rw [show range (𝓘(ℝ, E)) = univ by simp, fderivWithin_univ]
      exact ((hΦt.differentiableAt one_ne_zero).hasFDerivAt.comp z₀
        (hasFDerivAt_prodMk_right t z₀)).fderiv
    rw [e2] at e1
    have e4 : tangentCoordChange 𝓘(ℝ, E) (φ t x) y₀ (φ t x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) = fderiv ℝ Φ (t, z₀) (0, v) :=
      (DFunLike.congr_fun e1 v).trans (DFunLike.congr_fun e3 v)
    rw [← e4, coordForm_apply]
    have e5 : c₁.symm (Φ (t, z₀)) = φ t x := by
      simp only [Φ, hx0]
      exact c₁.left_inv ht1
    rw [e5]
    refine congrArg (fun w : E => A t (φ t x) ![w]) ?_
    have e6 : ∀ w : E, tangentCoordChange 𝓘(ℝ, E) y₀ (φ t x) (φ t x)
        (tangentCoordChange 𝓘(ℝ, E) (φ t x) y₀ (φ t x) w) = w := fun w => by
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, ht1⟩, mem_extChartAt_source _⟩,
        tangentCoordChange_self (mem_extChartAt_source _)]
    exact (e6 _).symm
  refine (key.congr_deriv ?_).congr_of_eventuallyEq hval
  rw [hval.self_of_nhds]

variable [T2Space M] [CompactSpace M]

/-- **The isotopy of Gray's trick.**  It runs along the field of the family, with its time
reparametrised by a smooth step, and carries the first form to positive multiples of the last. -/
theorem exists_isotopy_field (h : IsGrayFamily A) :
    ∃ (φ : ℝ → M → M) (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ⇑(ψ t) = φ (Real.smoothTransition t)) ∧ (∀ x, φ 0 x = x) ∧
      (∀ s ∈ Ioo (-2 : ℝ) 3, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ s x) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (field (fun t => A (Real.smoothTransition t)) s (φ s x) : E))) ∧
      ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v : E,
        A 1 (ψ 1 x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ 1) x v] = c * A 0 x ![v] := by
  set B := fun t => A (Real.smoothTransition t) with hB
  have hBg : IsGrayFamily B := h.reparam Real.smoothTransition.contDiff
  have hB0 : B 0 = A 0 := by simp [hB]
  have hB1 : B 1 = A 1 := by simp [hB, Real.smoothTransition.one_of_one_le le_rfl]
  obtain ⟨φ, hφ, hφ0, hvel, ψ, hψ, hψe⟩ := exists_flow (contMDiff_field hBg)
    fun t ht => h.field_reparam_eq_zero ht
  have hψ1 : ⇑(ψ 1) = φ 1 := funext fun x => by
    rw [hψe, Real.smoothTransition.one_of_one_le le_rfl]
  refine ⟨φ, ψ, hψ, fun t => funext (hψe t), hφ0, hvel, fun x => ?_⟩
  rw [hψ1]
  set m := fun t => multiplier B t (φ t x) with hm
  have c0 : Continuous fun t : ℝ => (t, x) := continuous_id.prodMk continuous_const
  have c1 : Continuous fun t : ℝ => (t, φ t x) :=
    continuous_id.prodMk (Continuous.comp (f := fun t : ℝ => (t, x)) hφ.continuous c0)
  have hmc : Continuous m :=
    Continuous.comp (f := fun t : ℝ => (t, φ t x)) (contMDiff_multiplier hBg).continuous c1
  refine ⟨Real.exp (∫ t in (0 : ℝ)..1, m t), Real.exp_pos _, fun v => ?_⟩
  set g := fun t => B t (φ t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v] with hg
  set G := fun t => g t * Real.exp (-(∫ s in (0 : ℝ)..t, m s)) with hG
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G 0 t := by
    intro t ht
    have h1 := hasDerivAt_value hBg hφ isOpen_Ioo hvel (t₀ := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ x v
    exact (h1.mul ((hmc.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp)).congr_deriv
      (by simp only [hm]; ring)
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
    (right_mem_Icc.2 zero_le_one)
  have hg0 : g 0 = A 0 x ![v] := by
    simp only [hg, hB0]
    have : φ 0 = id := funext hφ0
    rw [this, mfderiv_id]
    rfl
  have hg1 : g 1 = A 1 (φ 1 x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ 1) x v] := by
    simp only [hg, hB1]
  simp only [hG, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hg1, ← hg0, ← hc, Real.exp_neg]
  field_simp

/-- **Gray stability.**  On a closed manifold, a smooth non-degenerate family `A` of one-forms has
an isotopy `ψ` with `(ψ 1)^* (A 1)` a positive smooth multiple of `A 0`. -/
theorem exists_isotopy_pullback_eq_smul (h : IsGrayFamily A) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ 1) (A 1) = fun x => f x • A 0 x := by
  obtain ⟨-, ψ, hψ, -, -, -, hval⟩ := exists_isotopy_field h
  choose f hf0 hf using hval
  refine ⟨ψ, hψ, f, fun x₀ => ?_, hf0, ?_⟩
  · obtain ⟨u, hu⟩ := (h.isNondegenerate x₀ (t := (0 : ℝ))
      (mem_extChartAt_target x₀)).exists_ne_zero
    set c := extChartAt 𝓘(ℝ, E) x₀
    have hP := (h.isSmoothForm 1).pullback (ψ 1).contMDiff (I := 𝓘(ℝ, E))
    have hnum : ContDiffAt ℝ ∞ (fun z => toLinear (Manifold.formInChartB 𝓘(ℝ, E) x₀
        (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ 1) (A 1)) z) u) (c x₀) :=
      ((toLinear (E := E)).contDiff.contDiffAt.comp _ ((hP x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)))).clm_apply
        contDiffAt_const
    have hden : ContDiffAt ℝ ∞ (fun z => coordForm A x₀ (0, z) u) (c x₀) :=
      ((h.contDiffAt_coordForm x₀ (p := ((0 : ℝ), c x₀)) (mem_extChartAt_target x₀)).comp (c x₀)
        (contDiff_prodMk_right (0 : ℝ)).contDiffAt).clm_apply contDiffAt_const
    have hne := hden.continuousAt.eventually_ne hu
    refine ((hnum.div hden hu).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀,
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞)).continuousAt.eventually hne] with y hy hyne
    have hcy : (extChartAt 𝓘(ℝ, E) x₀).symm (c y) = y := c.left_inv hy
    simp only [comp_apply, Pi.div_apply]
    rw [eq_div_iff hyne, toLinear_apply, coordForm_apply, hcy]
    show f y * _ = A 1 (ψ 1 ((extChartAt 𝓘(ℝ, E) x₀).symm (c y)))
      (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ 1) ((extChartAt 𝓘(ℝ, E) x₀).symm (c y))
        (tangentCoordChange 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm (c y))
          ((extChartAt 𝓘(ℝ, E) x₀).symm (c y)) (![u] i)))
    rw [hcy, ← hf]
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  · funext x
    ext w
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Manifold.pullback_apply]
    have hw : w = ![w 0] := funext fun i => by fin_cases i; rfl
    rw [hw]
    refine Eq.trans ?_ (hf x (w 0))
    exact congrArg _ (funext fun i => by fin_cases i; rfl)

end GrayTrick
