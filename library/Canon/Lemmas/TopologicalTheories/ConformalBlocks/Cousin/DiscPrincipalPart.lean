/-
Principal parts from given discs and constants.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.BoundedCorrectors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.FamilyOscillation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.PrincipalParts

/-!
# Principal parts from discs and constants

The functions with one high pole and bounded growth depend on the surface only through two
constants: one bounding the energy of holomorphic forms by Cauchy integrals on the circles of
given discs, and one bounding values by integrals of derivatives off the discs.

## Main results

* `FarTopology.ConformalBlocks.exists_principalPart_bound_of_discs`: the bound from the constants.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff Manifold ComplexConjugate

namespace FarTopology.ConformalBlocks

universe u

/-- **Principal parts from constants**: `M` and `R` depend only on the radii, the number of
integrals and the two constants, not on the surface, its charts and the number `k`. -/
theorem exists_principalPart_bound_of_discs {κ : Type*} [Fintype κ] {δ : Option κ → ℝ}
    (hδ : ∀ i, 0 < δ i) {r : ℝ} (hr : δ none < r) (n : ℕ) {C' C₁ : ℝ} (hC' : 0 ≤ C')
    (hC₁ : 0 ≤ C₁) :
    ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
      [RiemannSurface X] [CompactSpace X] (e : Option κ → atlas ℂ X) (F K' : Set X) (base : X → X),
      (∀ i, closedBall 0 (δ i) ⊆ (e i).1.target) →
      (∀ i i', i ≠ i' → Disjoint ((e i).1.symm '' closedBall 0 (δ i))
        ((e i').1.symm '' closedBall 0 (δ i'))) →
      IsClosed F → (∀ i, (e i).1.symm '' closedBall 0 (δ i) ⊆ F) →
      closedBall 0 r ⊆ (e none).1.target →
      (∀ j, (e (some j)).1.symm 0 ∉ (e none).1.symm '' closedBall 0 r) →
      (e none).1.symm '' sphere 0 r ⊆ K' → Disjoint K' F →
      (∀ y, ∀ y' ∈ connectedComponent y, base y' = base y) →
      (∀ θ ∈ holomorphicOneForms X, formEnergy (fun e' z => conj (θ e' z)) ≤
        C' * ∑ j, ∑ i ∈ Finset.range n,
          ‖∮ z in C(0, δ (some j) / 4), (z ^ (i + 1))⁻¹ * θ (e (some j)) z‖ ^ 2) →
      (∀ g B, HasDerivIntegralBound Fᶜ g B → ∀ y ∈ K', ‖g y - g (base y)‖ ≤ C₁ * B) →
      ∀ k : ℕ, ∃ g : X → ℂ,
        (∀ y, (∀ i, y ≠ (e i).1.symm 0) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) ∧
        (∀ j, ∃ h, AnalyticAt ℂ h 0 ∧
          g ∘ (e (some j)).1.symm =ᶠ[𝓝[≠] 0] fun w => (w ^ n)⁻¹ * h w) ∧
        (∃ h, DiffContOnCl ℂ h (ball 0 r) ∧
          (∀ w ∈ closedBall 0 r, w ≠ 0 → g ((e none).1.symm w) = (w ^ k)⁻¹ + h w) ∧
          ∀ w ∈ closedBall 0 r, ‖h w‖ ≤ M * R ^ k) ∧
        ∀ y ∈ K', ‖g y‖ ≤ M * R ^ k := by
  classical
  have hr0 : 0 < r := (hδ none).trans hr
  choose χ hχd hχs hχ1 using fun i => exists_cutOff (0 : ℂ) (hδ i)
  let P : κ × Fin n → ℂ → ℂ := fun l w => (w ^ (l.2.1 + 1))⁻¹
  have hP : ∀ l, ∀ w, w ≠ 0 → AnalyticAt ℂ (P l) w := fun l w hw =>
    (analyticAt_id.pow _).inv (pow_ne_zero _ hw)
  let φ : κ × Fin n → ℂ → ℂ := fun l w => wirtingerBar (χ (some l.1)) w * P l w
  set d₀ := δ none with hd₀
  obtain ⟨M₁, hM₁⟩ := (contDiff_wirtinger (hχd none)).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) (hχs none))).2
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  set vol := volume.real (closedBall (0 : ℂ) d₀) with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  set L : ℝ := ((Fintype.card (κ × Fin n) : ℕ) : ℝ) with hL
  set C'' := Real.sqrt (4 * C' * L) with hC''
  set A₀ := C'' * (M₁ * Real.sqrt vol) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set E₀ := Real.sqrt (2 ^ Fintype.card (κ × Fin n) *
    (M₁ ^ 2 * vol + 2 * ∑ l, A₀ ^ 2 * ∫ w, normSq (φ l w))) with hE₀
  set R := max (max 1 r⁻¹) (2 / d₀) with hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRr : r⁻¹ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₁ * E₀ + 1, R, by positivity, hR1, ?_⟩
  intro X _ _ _ _ e F K' base hsub hdisj hFc hDF hrt hfree hsphere hKF hbase hsep hosc k
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hRk : 0 ≤ R ^ k := by positivity
  set pt : Option κ → X := fun i => (e i).1.symm 0 with hpt
  let D : Option κ → Set X := fun i => (e i).1.symm '' closedBall 0 (δ i)
  have hptD : ∀ i, pt i ∈ D i := fun i => mem_image_of_mem _ (mem_closedBall_self (hδ i).le)
  have hDconn : ∀ i, D i ⊆ connectedComponent (pt i) := fun i =>
    (((convex_closedBall (0 : ℂ) (δ i)).isPreconnected).image _
      ((e i).1.continuousOn_symm.mono (hsub i))).subset_connectedComponent (hptD i)
  -- the correctors
  have hcut := fun l : κ × Fin n => cutOff_mul (e (some l.1)) (hδ _) (hsub _) (hχd _) (hχs _)
    (hχ1 _) (P := P l) fun w _ hw => hP l w hw
  have hφs : ∀ l, tsupport (φ l) ⊆ (e (some l.1)).1.target := fun l =>
    ((hcut l).2.1.trans (closedBall_subset_closedBall (by linarith [hδ (some l.1)]))).trans (hsub _)
  have hφc : ∀ l, HasCompactSupport (φ l) := fun l =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hcut l).2.1
  set τ : κ × Fin n → atlas ℂ X → ℂ → ℂ := fun l => chartForm (e (some l.1)) (φ l) with hτ
  have hτm : ∀ l, τ l ∈ zeroOneForms X := fun l =>
    chartForm_mem _ (hcut l).1 (hφc l) (hφs l)
  have hτE : ∀ l, formEnergy (τ l) = ∫ w, normSq (φ l w) := fun l =>
    formEnergy_chartForm _ (hcut l).1 (hφc l) (hφs l)
  have hτsep : ∀ θ ∈ holomorphicOneForms X, Real.sqrt (formEnergy fun e' z => conj (θ e' z)) ≤
      C'' * ‖fun l => formPairing (τ l) θ‖ := by
    intro θ hθ
    set N := ‖fun l => formPairing (τ l) θ‖ with hN
    have hint : ∀ (j : κ) (i : Fin n),
        ‖∮ z in C(0, δ (some j) / 4), (z ^ (i.1 + 1))⁻¹ * θ (e (some j)) z‖ ≤ 2 * N := by
      intro j i
      have hd := hδ (some j)
      have hval := integral_wirtingerBar_mul_of_punctured (χ := χ (some j))
        (g := fun w => P (j, i) w * θ (e (some j)) w) (c := 0)
        (r := δ (some j) / 4) (R := δ (some j)) (by linarith) ((hχd _).of_le (by simp))
        ((hχs _).trans (closedBall_subset_ball (by linarith)))
        (fun w hw => by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 ((mem_closedBall.1 hw).trans_lt
            (by linarith : δ (some j) / 4 < δ (some j) / 2)))] with v hv
          exact hχ1 _ v hv)
        (fun w hw => ((hP (j, i) w hw.2).differentiableAt.mul
          ((hθ (e (some j)) (e (some j))).1.differentiableAt ((e (some j)).1.open_target.mem_nhds
            (hsub _ (ball_subset_closedBall hw.1))))).differentiableWithinAt)
      have hp : formPairing (τ (j, i)) θ =
          ∫ w, wirtingerBar (χ (some j)) w * (P (j, i) w * θ (e (some j)) w) := by
        simp only [hτ]
        rw [formPairing_chartForm (φ := φ (j, i)) _ (hcut (j, i)).1 (hφc _) (hφs _) hθ]
        simp only [φ, mul_assoc]
      rw [← hp] at hval
      rw [← norm_neg, ← hval, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun l => formPairing (τ l) θ) (j, i))
        two_pos.le
    have hsum : ∑ j, ∑ i ∈ Finset.range n,
        ‖∮ z in C(0, δ (some j) / 4), (z ^ (i + 1))⁻¹ * θ (e (some j)) z‖ ^ 2 ≤
          L * (2 * N) ^ 2 := by
      calc _ ≤ ∑ _j : κ, ∑ _i ∈ Finset.range n, (2 * N) ^ 2 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi =>
              pow_le_pow_left₀ (norm_nonneg _) (hint j ⟨i, Finset.mem_range.1 hi⟩) 2
        _ = _ := by simp [hL, mul_assoc]
    calc Real.sqrt (formEnergy fun e' z => conj (θ e' z))
        ≤ Real.sqrt (4 * C' * L * N ^ 2) := Real.sqrt_le_sqrt
          ((hsep θ hθ).trans ((mul_le_mul_of_nonneg_left hsum hC').trans_eq (by ring)))
      _ = C'' * N := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  -- the principal part
  set e₀ := e none with he₀
  set Q : ℂ → ℂ := fun w => (w ^ k)⁻¹ with hQ
  have hcut₀ := cutOff_mul e₀ (hδ none) (hsub none) (hχd none) (hχs none) (hχ1 none)
    (P := Q) fun w _ hne => (analyticAt_id.pow k).inv (pow_ne_zero _ hne)
  let φ₀ : ℂ → ℂ := fun w => wirtingerBar (χ none) w * Q w
  have hφ₀s : tsupport φ₀ ⊆ closedBall 0 d₀ :=
    hcut₀.2.1.trans (closedBall_subset_closedBall (by linarith [hδ none]))
  have hφ₀c : HasCompactSupport φ₀ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hcut₀.2.1
  have hφ₀b : ∀ w, ‖φ₀ w‖ ≤ M₁ * R ^ k := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) (d₀ / 2)
    · rw [show φ₀ w = 0 from hcut₀.2.2.1 w hw, norm_zero]
      positivity
    · rw [mem_ball, not_lt, dist_zero_right] at hw
      simp only [φ₀, Q, norm_mul, norm_inv, norm_pow, ← inv_pow]
      refine mul_le_mul (hM₁ w) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) hM₁0
      refine (inv_anti₀ (half_pos (hδ none)) hw).trans ?_
      rw [inv_div]
      exact le_max_right _ _
  set σ : atlas ℂ X → ℂ → ℂ := chartForm e₀ φ₀ with hσ
  have hσm : σ ∈ zeroOneForms X := chartForm_mem _ hcut₀.1 hφ₀c (hφ₀s.trans (hsub none))
  have hσb : ∀ θ ∈ holomorphicOneForms X, ‖formPairing σ θ‖ ≤
      M₁ * R ^ k * Real.sqrt vol * Real.sqrt (formEnergy fun e' z => conj (θ e' z)) := by
    intro θ hθ
    have h1 := setIntegral_norm_le_sqrt_formEnergy (τ := fun e' z => conj (θ e' z))
      (isDensity_normSq_of_mem (conjForm_mem hθ)) e₀
      (continuous_conj.comp_continuousOn (hθ e₀ e₀).1.continuousOn)
      (isCompact_closedBall (0 : ℂ) d₀) (hsub none)
    simp only [RCLike.norm_conj] at h1
    rw [mul_assoc _ (Real.sqrt vol)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    simp only [hσ]
    rw [formPairing_chartForm _ hcut₀.1 hφ₀c (hφ₀s.trans (hsub none)) hθ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 d₀) fun w hw => by
        show φ₀ w * θ e₀ w = 0
        rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ₀s h), zero_mul],
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun w => ?_)
    · exact (((hθ e₀ e₀).1.continuousOn.mono (hsub none)).norm.const_smul (M₁ * R ^ k)
        ).integrableOn_compact (isCompact_closedBall _ _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ₀b w) (norm_nonneg _)
  obtain ⟨a, u, hu, hdu, ha⟩ := exists_dbar_eq_sub_sum_of_le hτm (Real.sqrt_nonneg _) hτsep hσm
    (by positivity : 0 ≤ M₁ * R ^ k * Real.sqrt vol) hσb
  have ha' : ∀ l, ‖a l‖ ≤ A₀ * R ^ k := fun l => (ha l).trans_eq (by simp only [hA₀]; ring)
  have hE : Real.sqrt (formEnergy (dbar u)) ≤ E₀ * R ^ k := by
    have hσE : formEnergy σ ≤ M₁ ^ 2 * vol * (R ^ k) ^ 2 := by
      simp only [hσ]
      rw [formEnergy_chartForm _ hcut₀.1 hφ₀c (hφ₀s.trans (hsub none)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 d₀) fun w hw => by
            show normSq (φ₀ w) = 0
            rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ₀s h), map_zero]]
      refine (setIntegral_mono_on ((continuous_normSq.comp
          hcut₀.1.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (integrableOn_const (isCompact_closedBall _ _).measure_ne_top) measurableSet_closedBall
        (g := fun _ => (M₁ * R ^ k) ^ 2) fun w _ => ?_).trans_eq ?_
      · show normSq (φ₀ w) ≤ _
        rw [normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφ₀b w) 2
      · rw [setIntegral_const, smul_eq_mul]
        ring
    have hb : formEnergy (dbar u) ≤ (2 ^ Fintype.card (κ × Fin n) *
        (M₁ ^ 2 * vol + 2 * ∑ l, A₀ ^ 2 * ∫ w, normSq (φ l w))) * (R ^ k) ^ 2 := by
      rw [hdu]
      refine (formEnergy_sub_sum_le Finset.univ hσm hτm a).trans ?_
      rw [Finset.card_univ, mul_assoc, add_mul, mul_assoc (2 : ℝ), Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add hσE (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => ?_) (by norm_num))) (by positivity)
      have h0 : (0 : ℝ) ≤ ∫ w, normSq (φ l w) := integral_nonneg fun _ => normSq_nonneg _
      rw [hτE]
      calc ‖a l‖ ^ 2 * ∫ w, normSq (φ l w) ≤ (A₀ * R ^ k) ^ 2 * ∫ w, normSq (φ l w) := by
            gcongr
            exact ha' l
        _ = _ := by ring
    rw [hE₀]
    refine (Real.sqrt_le_sqrt hb).trans_eq ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hRk]
  set q₀ : X → ℂ := e₀.1.source.indicator fun y => χ none (e₀.1 y) * Q (e₀.1 y) with hq₀
  set q : κ × Fin n → X → ℂ := fun l =>
    (e (some l.1)).1.source.indicator fun y => χ (some l.1) ((e (some l.1)).1 y) *
      P l ((e (some l.1)).1 y) with hq
  set g₀ : X → ℂ := fun y => q₀ y - (∑ l, a l * q l y) - u y with hg₀
  set g : X → ℂ := fun y => g₀ y - g₀ (base y) with hg
  have hq₀0 : ∀ y ∉ D none, q₀ y = 0 := hcut₀.2.2.2.1
  have hq0 : ∀ l, ∀ y ∉ D (some l.1), q l y = 0 := fun l => (hcut l).2.2.2.1
  have hoff : ∀ y ∉ F, g₀ y = -u y := fun y hy => by
    have h1 : ∀ i, y ∉ D i := fun i h => hy (hDF i h)
    simp [g₀, hq₀0 y (h1 none), hq0 _ y (h1 _)]
  -- holomorphic off the centres
  have hfd : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, (∀ i, e'.1.symm z ≠ pt i) →
      DifferentiableAt ℂ (g₀ ∘ e'.1.symm) z := by
    intro e' z hz hne
    have hS : ∀ s : Finset (κ × Fin n),
        DifferentiableAt ℝ (fun w => ∑ l ∈ s, a l * q l (e'.1.symm w)) z ∧
        wirtingerBar (fun w => ∑ l ∈ s, a l * q l (e'.1.symm w)) z =
          ∑ l ∈ s, a l * τ l e' z := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [(wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
      | insert l s hl ih =>
        simp only [Finset.sum_insert hl]
        obtain ⟨h1, h2⟩ := (hcut l).2.2.2.2.2 e' z hz (hne _)
        refine ⟨(h1.const_mul (a l)).add ih.1, ?_⟩
        rw [← ih.2]
        refine ((wirtinger_add (h1.const_mul (a l)) ih.1).2).trans ?_
        rw [show (fun w => a l * (q l ∘ e'.1.symm) w) = fun w => a l * q l (e'.1.symm w) from rfl,
          (wirtinger_const_mul (f := fun w => q l (e'.1.symm w)) (a l) h1).2]
        exact congrArg (fun v => a l * v + _) h2
    obtain ⟨h1, h2⟩ := hcut₀.2.2.2.2.2 e' z hz (hne none)
    obtain ⟨h3, h4⟩ := hS Finset.univ
    have h5 := hu.differentiableAt e' hz
    have hd : DifferentiableAt ℝ (g₀ ∘ e'.1.symm) z := (h1.sub h3).sub h5
    refine differentiableAt_of_wirtingerBar_eq_zero hd ?_
    have hue := congrFun (congrFun hdu e') z
    simp only [dbar, indicator_of_mem hz, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hue
    have hsub2 : ∀ {f f' : ℂ → ℂ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ f' z →
        wirtingerBar (fun w => f w - f' w) z = wirtingerBar f z - wirtingerBar f' z :=
      fun hf hf' => by
        simp only [wirtingerBar, fderiv_fun_sub hf hf', sub_apply]
        ring
    rw [show g₀ ∘ e'.1.symm = fun w => ((q₀ ∘ e'.1.symm) w -
        ∑ l, a l * q l (e'.1.symm w)) - (u ∘ e'.1.symm) w from rfl,
      hsub2 (f := fun w => (q₀ ∘ e'.1.symm) w - ∑ l, a l * q l (e'.1.symm w))
        (f' := u ∘ e'.1.symm) (h1.sub h3) h5,
      hsub2 (f := q₀ ∘ e'.1.symm) h1 h3, h2, h4, hue]
    ring
  have hout : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target ∩ e'.1.symm ⁻¹' Fᶜ, ∀ i,
      e'.1.symm z ≠ pt i := fun e' z hz i h => hz.2 (h ▸ hDF i (hptD i))
  have hbound : HasDerivIntegralBound Fᶜ g₀ (E₀ * R ^ k) := by
    refine ⟨by positivity, fun e' => ⟨fun z hz =>
      (hfd e' z hz.1 (hout e' z hz)).differentiableWithinAt, fun T hT hsub' => ?_⟩⟩
    calc ∫ w in T, ‖deriv (g₀ ∘ e'.1.symm) w‖ = ∫ w in T, ‖del u e' w‖ := by
          refine setIntegral_congr_fun hT.measurableSet fun w hw => ?_
          obtain ⟨hwt, hwF⟩ := hsub' hw
          have hev : g₀ ∘ e'.1.symm =ᶠ[𝓝 w] fun v => (-1) * u (e'.1.symm v) := by
            filter_upwards [(e'.1.continuousAt_symm hwt).preimage_mem_nhds
              (hFc.isOpen_compl.mem_nhds hwF)] with v hv
            simp [hoff _ hv]
          have hd := hfd e' w hwt (hout e' w (hsub' hw))
          rw [← (wirtinger_of_differentiableAt hd).1, (wirtinger_congr hev).1,
            (wirtinger_const_mul (f := fun v => u (e'.1.symm v)) (-1)
              (hu.differentiableAt e' hwt)).1, del, indicator_of_mem hwt]
          simp [Function.comp_def]
      _ ≤ Real.sqrt (volume.real T) * Real.sqrt (formEnergy (del u)) :=
          setIntegral_norm_le_sqrt_formEnergy (isDensity_normSq hu).1 e'
            (((contDiffOn_wirtinger e'.1.open_target (hu e')).1.continuousOn).congr
              fun z hz => indicator_of_mem hz _) hT fun w hw => (hsub' hw).1
      _ ≤ Real.sqrt (volume.real T) * (E₀ * R ^ k) := by
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hE) (Real.sqrt_nonneg _)
          rw [formEnergy, integralForm_normSq_del_eq hu, formEnergy]
      _ = _ := by ring
  have hKbound : ∀ y ∈ K', ‖g y‖ ≤ C₁ * E₀ * R ^ k := fun y hy =>
    (hosc g₀ _ hbound y hy).trans_eq (mul_assoc _ _ _).symm
  have hgd : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, (∀ i, e'.1.symm z ≠ pt i) →
      DifferentiableAt ℂ (g ∘ e'.1.symm) z := by
    intro e' z hz hne
    refine ((hfd e' z hz hne).sub_const (g₀ (base (e'.1.symm z)))).congr_of_eventuallyEq ?_
    filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent)] with v hv
    simp only [g, Function.comp_apply, hbase _ _ hv]
  have huball : ∀ i, AnalyticAt ℂ (u ∘ (e i).1.symm) 0 := by
    intro i
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) :
      (0 : ℂ) ∈ ball 0 (δ i / 2))] with w hw
    have hwd : w ∈ closedBall 0 (δ i) :=
      closedBall_subset_closedBall (half_le_self (hδ i).le) (ball_subset_closedBall hw)
    refine differentiableAt_of_wirtingerBar_eq_zero (hu.differentiableAt (e i) (hsub i hwd)) ?_
    have hue := congrFun (congrFun hdu (e i)) w
    simp only [dbar, indicator_of_mem (hsub i hwd), Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hue
    rw [hue]
    have hzero : ∀ (i' : Option κ) (f : ℂ → ℂ), tsupport f ⊆ closedBall 0 (δ i') →
        (i' = i → f w = 0) → chartForm (e i') f (e i) w = 0 := fun i' f hf h0 => by
      by_cases hi' : i' = i
      · subst hi'
        rw [chartForm_self _ (hf.trans (hsub i'))]
        exact h0 rfl
      · exact chartForm_eq_zero_of_notMem _ _ fun h =>
          (hdisj i' i hi').le_bot ⟨image_mono hf h, ⟨w, hwd, rfl⟩⟩
    have h1 : σ (e i) w = 0 := hzero none φ₀ hφ₀s fun h => by
      subst h
      exact hcut₀.2.2.1 w hw
    have h2 : ∀ l, τ l (e i) w = 0 := fun l => hzero (some l.1) (φ l)
      ((hcut l).2.1.trans (closedBall_subset_closedBall (by linarith [hδ (some l.1)])))
      fun h => by
        subst h
        exact (hcut l).2.2.1 w hw
    simp [h1, h2]
  have hnear : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) (δ i / 2) ∧
      g ((e i).1.symm w) = g₀ ((e i).1.symm w) - g₀ (base (pt i)) := by
    intro i
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) :
      (0 : ℂ) ∈ ball 0 (δ i / 2))] with w hw
    refine ⟨hw, ?_⟩
    simp only [g]
    rw [hbase (pt i) _ (hDconn i ⟨w, closedBall_subset_closedBall (half_le_self (hδ i).le)
      (ball_subset_closedBall hw), rfl⟩)]
  refine ⟨g, fun y hy => ?_, fun j => ?_, ?_, fun y hy =>
    (hKbound y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hRk)⟩
  · refine mdifferentiableAt_of_comp_symm (hgd (chartMem y) _ (mem_chart_target ℂ y) fun i => ?_)
    rw [show (chartMem y).1.symm (chartAt ℂ y y) = y from
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact hy i
  · -- the poles at the given points
    refine ⟨fun w => -(∑ l : κ × Fin n, if l.1 = j then
        a l * w ^ (n - (l.2.1 + 1)) else 0) -
      w ^ n * ((u ∘ (e (some j)).1.symm) w + g₀ (base (pt (some j)))), ?_, ?_⟩
    · refine AnalyticAt.sub (AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun l _ => ?_))
        ((analyticAt_id.pow n).mul ((huball (some j)).add analyticAt_const))
      split
      · exact analyticAt_const.mul (analyticAt_id.pow _)
      · exact analyticAt_const
    · filter_upwards [nhdsWithin_le_nhds (hnear (some j)), self_mem_nhdsWithin] with w hw hwc
      obtain ⟨hw, hwg⟩ := hw
      have hne : w ≠ 0 := hwc
      have hwd : w ∈ closedBall 0 (δ (some j)) := closedBall_subset_closedBall
        (half_le_self (hδ _).le) (ball_subset_closedBall hw)
      have hql : ∀ l : κ × Fin n, q l ((e (some j)).1.symm w) =
          if l.1 = j then P l w else 0 := by
        intro l
        split
        · next h =>
          subst h
          exact (hcut l).2.2.2.2.1 w hw
        · next h =>
          exact hq0 l _ fun hD => (hdisj (some l.1) (some j) (by simpa using h)).le_bot
            ⟨hD, ⟨w, hwd, rfl⟩⟩
      rw [Function.comp_apply, hwg]
      simp only [g₀, hq₀0 _ fun hD => (hdisj none (some j) (by simp)).le_bot
        ⟨hD, ⟨w, hwd, rfl⟩⟩, hql, zero_sub, Function.comp_apply]
      rw [mul_sub, mul_neg, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne),
        one_mul, sub_sub]
      refine congrArg₂ (fun A B => -A - B) (Finset.sum_congr rfl fun l _ => ?_) rfl
      split
      · next h =>
        have hl := l.2.2
        have hpow : w ^ n = w ^ (n - (l.2.1 + 1)) * w ^ (l.2.1 + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hl]
        simp only [P]
        rw [hpow]
        field_simp [pow_ne_zero _ hne]
      · simp
  -- the regular part
  set s := g₀ (base (pt none)) with hs
  set h : ℂ → ℂ := fun w => if w = 0 then -u (pt none) - s
    else g (e₀.1.symm w) - (w ^ k)⁻¹ with hh
  have hne : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → ∀ i, e₀.1.symm w ≠ pt i := by
    rintro w hw hw0 (_ | j) heq
    · exact hw0 (e₀.1.symm.injOn (hrt hw) (hrt (mem_closedBall_self hr0.le)) heq)
    · exact hfree j ⟨w, hw, heq⟩
  have hhd : ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · refine (((huball none).differentiableAt.neg).sub_const s).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ none)) :
        (0 : ℂ) ∈ ball 0 (d₀ / 2))] with v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [h, pt, e₀]
      · have hvd : e₀.1.symm v ∈ D none := ⟨v, closedBall_subset_closedBall
          (half_le_self (hδ none).le) (ball_subset_closedBall hv), rfl⟩
        have hq₀v : q₀ (e₀.1.symm v) = (v ^ k)⁻¹ := hcut₀.2.2.2.2.1 v hv
        have hgv : g (e₀.1.symm v) = g₀ (e₀.1.symm v) - s := by
          simp only [g, hs, hbase (pt none) _ (hDconn none hvd)]
        have hsum : ∑ l, a l * q l (e₀.1.symm v) = 0 := Finset.sum_eq_zero fun l _ => by
          rw [hq0 l _ fun hD => (hdisj (some l.1) none (by simp)).le_bot ⟨hD, hvd⟩, mul_zero]
        simp only [h, if_neg hv0, hgv, g₀, hq₀v, Function.comp_apply, hsum, sub_zero, Pi.neg_apply]
        simp only [e₀]
        ring
    · refine ((hgd e₀ w (hrt hw) (hne w hw hw0)).sub (((differentiableAt_id).pow k).inv
          (pow_ne_zero _ hw0))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v (hv : v ≠ 0)
      simp [h, hv]
  have hcl : DiffContOnCl ℂ h (ball 0 r) := DifferentiableOn.diffContOnCl fun w hw =>
    (hhd w (closure_ball_subset_closedBall hw)).differentiableWithinAt
  refine ⟨h, hcl, fun w hw hw0 => by simp [h, hw0], fun w hw => ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun v hv => ?_)
    (by rwa [closure_ball _ hr0.ne'])
  rw [frontier_ball _ hr0.ne', mem_sphere, dist_zero_right] at hv
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv; exact hr0.ne hv
  simp only [h, if_neg hv0]
  calc ‖g (e₀.1.symm v) - (v ^ k)⁻¹‖ ≤ ‖g (e₀.1.symm v)‖ + ‖(v ^ k)⁻¹‖ := norm_sub_le _ _
    _ ≤ C₁ * E₀ * R ^ k + R ^ k := by
        refine add_le_add (hKbound _ (hsphere ⟨v, by simp [hv], rfl⟩)) ?_
        rw [norm_inv, norm_pow, hv, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hRr k
    _ = (C₁ * E₀ + 1) * R ^ k := by ring

end FarTopology.ConformalBlocks

end
