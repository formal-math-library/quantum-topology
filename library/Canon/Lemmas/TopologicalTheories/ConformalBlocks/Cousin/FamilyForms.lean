/-
Cauchy integrals at fixed points control holomorphic forms uniformly in a family.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CoordinateFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.DerivativeBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.EnergyCover
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic forms in a family

Let fixed points meet every component.  Near a parameter of a family of complex structures, the
energy of a holomorphic form is at most a constant times the squares of finitely many Cauchy
integrals at these points, with one constant and one number of integrals: otherwise forms of
energy one would have a limit all of whose Taylor coefficients at the points vanish, and it would
vanish, though the energy is a continuous function of the bounded coefficients.

## Main results

* `FarTopology.ConformalBlocks.exists_formEnergy_le_circleIntegrals`: the uniform bound.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli BordismB
open scoped Topology ContDiff Manifold NNReal ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {P : Type*} [TopologicalSpace P] {S : ClosedOrientedManifold 2}

/-- **Uniform separation**: near `s₀` the energy of every holomorphic form is bounded by finitely
many Cauchy integrals at the points `x j`, uniformly in the parameter and the form. -/
theorem exists_formEnergy_le_circleIntegrals {C : P → ComplexStructure S} {s₀ : P}
    (hC : ∀ y : S.carrier, ∃ ζ, IsCoordinateFamilyNear C s₀ ζ ∧ y ∈ (ζ s₀).source)
    {κ : Type*} [Fintype κ] {x : κ → S.carrier} (hx : ∀ y, ∃ j, x j ∈ connectedComponent y)
    {η : κ → P → OpenPartialHomeomorph S.carrier ℂ} (hη : ∀ j, IsCoordinateFamilyNear C s₀ (η j))
    (hηx : ∀ j, x j ∈ (η j s₀).source ∧ η j s₀ (x j) = 0)
    {δ : κ → ℝ} (hδ : ∀ j, 0 < δ j) (hsub : ∀ j, closedBall 0 (δ j) ⊆ (η j s₀).target) :
    ∃ (n : ℕ) (C' : ℝ), 0 ≤ C' ∧ ∀ᶠ s in 𝓝 s₀,
      ∀ θ ∈ holomorphicOneForms (MaximalSurface (C s).Curve),
        formEnergy (fun e z => conj (θ e z)) ≤ C' * ∑ j, ∑ i ∈ Finset.range n,
          ‖∮ z in C(0, δ j / 4), (z ^ (i + 1))⁻¹ * formIn θ (η j s) z‖ ^ 2 := by
  classical
  by_contra hneg
  push Not at hneg
  -- finitely many moving discs cover the surface
  choose ζ' hζ' hy' using hC
  have hR' : ∀ y, ∃ R, 0 < R ∧ closedBall (ζ' y s₀ y) R ⊆ (ζ' y s₀).target := fun y => by
    obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((ζ' y s₀).open_target.mem_nhds ((ζ' y s₀).map_source (hy' y)))
    exact ⟨R, hR, h⟩
  choose R' hR' hsub' using hR'
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun y => (ζ' y s₀).source ∩ ζ' y s₀ ⁻¹' ball (ζ' y s₀ y) (R' y / 4))
    fun y => ((ζ' y s₀).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hy' y, mem_ball_self (by linarith [hR' y])⟩
  let ζ : κ ⊕ t → P → OpenPartialHomeomorph S.carrier ℂ := Sum.elim η fun y => ζ' y
  let pt : κ ⊕ t → S.carrier := Sum.elim x fun y => y
  let ρ : κ ⊕ t → ℝ := Sum.elim (fun j => δ j / 4) fun y => R' y / 4
  let c : κ ⊕ t → ℂ := fun i => ζ i s₀ (pt i)
  have hρ : ∀ i, 0 < ρ i := by
    rintro (j | y)
    · exact div_pos (hδ j) four_pos
    · exact div_pos (hR' y) four_pos
  have hpt : ∀ i, pt i ∈ (ζ i s₀).source := by
    rintro (j | y)
    · exact (hηx j).1
    · exact hy' y
  have hfam : ∀ i, IsCoordinateFamilyNear C s₀ (ζ i) := by
    rintro (j | y)
    · exact hη j
    · exact hζ' y
  have hct : ∀ i, closedBall (c i) (4 * ρ i) ⊆ (ζ i s₀).target := by
    rintro (j | y)
    · simp only [c, ζ, pt, ρ, Sum.elim_inl, (hηx j).2, mul_div_cancel₀ _ (four_ne_zero' ℝ)]
      exact hsub j
    · simp only [c, ζ, pt, ρ, Sum.elim_inr, mul_div_cancel₀ _ (four_ne_zero' ℝ)]
      exact hsub' y
  let V : κ ⊕ t → Set S.carrier := fun i => (ζ i s₀).source ∩ ζ i s₀ ⁻¹' ball (c i) (ρ i)
  have hVo : ∀ i, IsOpen (V i) := fun i => (ζ i s₀).isOpen_inter_preimage isOpen_ball
  have hptV : ∀ i, pt i ∈ V i := fun i => ⟨hpt i, mem_ball_self (hρ i)⟩
  have hVcov : ∀ y, ∃ i, y ∈ V i := fun y => by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
    exact ⟨Sum.inr ⟨z, hz⟩, hyz⟩
  let K : κ ⊕ t → Set S.carrier := fun i => (ζ i s₀).symm '' closedBall (c i) (ρ i)
  have hρ4 : ∀ i, closedBall (c i) (ρ i) ⊆ (ζ i s₀).target := fun i =>
    (closedBall_subset_closedBall (by linarith [hρ i])).trans (hct i)
  have hKc : ∀ i, IsCompact (K i) := fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((ζ i s₀).continuousOn_symm.mono (hρ4 i))
  have hVK : ∀ i, V i ⊆ K i := fun i y hy =>
    ⟨_, ball_subset_closedBall hy.2, (ζ i s₀).left_inv hy.1⟩
  let Good : Set P := {s | ∀ i, (ζ i s : OpenPartialHomeomorph (C s).Curve ℂ) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (C s).Curve ∧ closedBall (c i) (3 * ρ i) ⊆ (ζ i s).target ∧
      K i ⊆ (ζ i s).source ∧ ζ i s '' K i ⊆ ball (c i) (2 * ρ i)}
  have hgood : Good ∈ 𝓝 s₀ := by
    refine eventually_all.2 fun i => ?_
    have h1 := (hfam i).eventually_symm (closedBall (c i) (3 * ρ i)) (isCompact_closedBall _ _)
      ((closedBall_subset_closedBall (by linarith [hρ i])).trans (hct i)) univ isOpen_univ
      (subset_univ _)
    have hKs : K i ⊆ (ζ i s₀).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (ζ i s₀).map_target (hρ4 i hz)
    have h2 := (hfam i).eventually_apply (K i) (hKc i) hKs (ball (c i) (2 * ρ i)) isOpen_ball (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [(ζ i s₀).right_inv (hρ4 i hz)]
      exact closedBall_subset_ball (by linarith [hρ i]) hz)
    filter_upwards [(hfam i).mem_maximalAtlas, h1, h2] with s hs hs1 hs2
    exact ⟨hs, hs1.1, hs2.1, hs2.2⟩
  -- a filter along which normalised forms lose their Cauchy integrals
  let L : ∀ q : ℕ × P, (atlas ℂ (MaximalSurface (C q.2).Curve) → ℂ → ℂ) → κ → ℕ → ℂ :=
    fun q θ j i => ∮ z in C(0, δ j / 4), (z ^ (i + 1))⁻¹ * formIn θ (η j q.2) z
  let A : Set (ℕ × P) := {q | q.2 ∈ Good ∧
    ∃ θ ∈ holomorphicOneForms (MaximalSurface (C q.2).Curve),
      formEnergy (fun e z => conj (θ e z)) = 1 ∧
        ∀ j, ∀ i < q.1, ‖L q θ j i‖ ^ 2 ≤ 1 / ((q.1 : ℝ) + 1)}
  have hA : ∃ᶠ q in atTop ×ˢ 𝓝 s₀, q ∈ A := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨N, hN, O, hO, hNO⟩ := mem_prod_iff.1 hU
    obtain ⟨m, hm⟩ := mem_atTop_sets.1 hN
    obtain ⟨s, ⟨θ, hθ, hlt⟩, hsO, hsG⟩ :=
      ((hneg m ((m : ℝ) + 1) (by positivity)).and_eventually
        (inter_mem hO hgood : O ∩ Good ∈ 𝓝 s₀)).exists
    set E := formEnergy fun e z => conj (θ e z) with hE
    have hsum0 : 0 ≤ ((m : ℝ) + 1) * ∑ j, ∑ i ∈ Finset.range m,
        ‖∮ z in C(0, δ j / 4), (z ^ (i + 1))⁻¹ * formIn θ (η j s) z‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hE0 : 0 < E := hsum0.trans_lt hlt
    set a : ℂ := (((Real.sqrt E)⁻¹ : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = E⁻¹ := by
      simp [a, abs_of_nonneg (Real.sqrt_nonneg E), Real.sq_sqrt hE0.le]
    refine ⟨(m, s), hNO ⟨hm m le_rfl, hsO⟩, hsG, a • θ, Submodule.smul_mem _ _ hθ, ?_,
      fun j i hi => ?_⟩
    · have he : (fun e z => ((normSq (conj ((a • θ) e z)) : ℝ) : ℂ)) =
          ((‖a‖ ^ 2 : ℝ) : ℂ) • fun e z => (normSq (conj (θ e z)) : ℂ) := by
        funext e z
        simp [normSq_eq_norm_sq, mul_pow]
      rw [formEnergy, he, integralForm_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        show (integralForm fun e z => (normSq (conj (θ e z)) : ℂ)).re = E from rfl, ha,
        inv_mul_cancel₀ hE0.ne']
    · have hmem : (η j s : OpenPartialHomeomorph (MaximalSurface (C s).Curve) ℂ) ∈
          atlas ℂ (MaximalSurface (C s).Curve) := (hsG (Sum.inl j)).1
      have hL : L (m, s) (a • θ) j i = a * L (m, s) θ j i := by
        simp only [L, formIn_of_mem _ hmem, Pi.smul_apply,
          smul_eq_mul, mul_left_comm _ a, circleIntegral.integral_const_mul]
      rw [hL, norm_mul, mul_pow, ha, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1),
        mul_assoc, ← le_div_iff₀' (by positivity : (0 : ℝ) < E⁻¹), one_div, inv_inv, mul_comm]
      refine le_trans ?_ hlt.le
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (Finset.single_le_sum (f := fun i => ‖L (m, s) θ j i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hi)) (Finset.single_le_sum
          (f := fun j => ∑ i ∈ Finset.range m, ‖L (m, s) θ j i‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have := frequently_mem_iff_neBot.1 hA
  let u := Ultrafilter.of ((atTop ×ˢ 𝓝 s₀) ⊓ 𝓟 A)
  have hu : (u : Filter (ℕ × P)) ≤ (atTop ×ˢ 𝓝 s₀) ⊓ 𝓟 A := Ultrafilter.of_le _
  have huA : ∀ᶠ q in (u : Filter (ℕ × P)), q ∈ A :=
    le_principal_iff.1 (hu.trans inf_le_right)
  have hu1 : Tendsto Prod.fst (u : Filter (ℕ × P)) atTop :=
    tendsto_fst.mono_left (hu.trans inf_le_left)
  have hu2 : Tendsto Prod.snd (u : Filter (ℕ × P)) (𝓝 s₀) :=
    tendsto_snd.mono_left (hu.trans inf_le_left)
  let θ : ∀ q : ℕ × P, atlas ℂ (MaximalSurface (C q.2).Curve) → ℂ → ℂ := fun q =>
    if h : q ∈ A then h.2.choose else 0
  have hθ : ∀ q ∈ A, θ q ∈ holomorphicOneForms (MaximalSurface (C q.2).Curve) ∧
      formEnergy (fun e z => conj (θ q e z)) = 1 ∧
        ∀ j, ∀ i < q.1, ‖L q (θ q) j i‖ ^ 2 ≤ 1 / ((q.1 : ℝ) + 1) := fun q hq => by
    simp only [θ, dif_pos hq]
    exact hq.2.choose_spec
  let h : κ ⊕ t → ℕ × P → ℂ → ℂ := fun i q => formIn (θ q) (ζ i q.2)
  -- the coefficients have limits
  have hlim : ∀ i, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (c i) (5 / 2 * ρ i)) ∧
      TendstoUniformlyOn (h i) H (u : Filter (ℕ × P)) (closedBall (c i) (2 * ρ i)) := by
    intro i
    obtain ⟨B, hB0, hB⟩ := exists_norm_le_setIntegral (c := c i) (ρ := 5 / 2 * ρ i)
      (R := 3 * ρ i) (by linarith [hρ i]) (by linarith [hρ i])
    obtain ⟨H, hHd, hH⟩ := exists_limit_of_bounded u (G := h i) (c := c i) (R := 5 / 2 * ρ i)
      (M := B * Real.sqrt (volume.real (closedBall (c i) (3 * ρ i)))) <| by
        filter_upwards [huA] with q hq
        obtain ⟨hθm, hθE, -⟩ := hθ q hq
        obtain ⟨hm, ht3, -⟩ := hq.1 i
        simp only [h, formIn_of_mem (X := MaximalSurface (C q.2).Curve) _ hm]
        have hd := (hθm ⟨ζ i q.2, hm⟩ ⟨ζ i q.2, hm⟩).1
        refine ⟨hd.mono ((ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith [hρ i]))).trans ht3), fun w hw => ?_⟩
        refine (hB _ (ζ i q.2).open_target ht3 _ hd w (ball_subset_closedBall hw)).trans
          (mul_le_mul_of_nonneg_left ?_ hB0)
        have h1 := setIntegral_norm_le_sqrt_formEnergy (τ := fun e z => conj (θ q e z))
          (isDensity_normSq_of_mem (conjForm_mem hθm)) ⟨ζ i q.2, hm⟩
          (continuous_conj.comp_continuousOn hd.continuousOn) (isCompact_closedBall _ _) ht3
        rw [hθE, Real.sqrt_one, mul_one] at h1
        simpa using h1
    refine ⟨H, hHd, ?_⟩
    refine hH (2 * ρ i) (by linarith [hρ i]) (fun _ => id) ?_
    exact fun v hv => Eventually.of_forall fun _ w _ => refl_mem_uniformity hv
  choose H hHd hH using hlim
  -- at the points the limit has no Taylor coefficient
  have hzero : ∀ j, ∀ z ∈ ball (c (Sum.inl j)) (5 / 2 * ρ (Sum.inl j)),
      H (Sum.inl j) z = 0 := by
    intro j
    set i : κ ⊕ t := Sum.inl j
    have hci : c i = 0 := (hηx j).2
    have hρi : ρ i = δ j / 4 := rfl
    have hint : ∀ m, (∮ z in C(0, δ j / 4), (z ^ (m + 1))⁻¹ * H i z) = 0 := by
      intro m
      have hd4 : (0 : ℝ) < δ j / 4 := div_pos (hδ j) four_pos
      have hcont : ContinuousOn (fun z => (z ^ (m + 1))⁻¹ * H i z) (sphere 0 (δ j / 4)) := by
        refine ContinuousOn.mul ((continuousOn_pow _).inv₀ fun z hz => pow_ne_zero _ fun h0 => ?_)
          ((hHd i).continuousOn.mono ?_)
        · rw [mem_sphere, h0, dist_self] at hz
          exact hd4.ne hz
        · rw [hci, hρi]
          exact sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith))
      have hlim1 : Tendsto (fun q => L q (θ q) j m) (u : Filter (ℕ × P))
          (𝓝 (∮ z in C(0, δ j / 4), (z ^ (m + 1))⁻¹ * H i z)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        set D := 2 * Real.pi * (δ j / 4) * ((δ j / 4) ^ (m + 1))⁻¹ with hD
        have hD0 : 0 < D := by positivity
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hH i) (ε / (2 * D)) (by positivity),
          huA] with q hq hqA
        obtain ⟨hθm, -, -⟩ := hθ q hqA
        obtain ⟨hm, ht3, -⟩ := hqA.1 i
        have hqc : ContinuousOn (fun z => (z ^ (m + 1))⁻¹ * h i q z) (sphere 0 (δ j / 4)) := by
          refine ContinuousOn.mul ((continuousOn_pow _).inv₀ fun z hz => pow_ne_zero _
            fun h0 => ?_) ?_
          · rw [mem_sphere, h0, dist_self] at hz
            exact hd4.ne hz
          · simp only [h, formIn_of_mem (X := MaximalSurface (C q.2).Curve) _ hm]
            refine (hθm ⟨ζ i q.2, hm⟩ ⟨ζ i q.2, hm⟩).1.continuousOn.mono ?_
            refine subset_trans ?_ ht3
            rw [hci, hρi]
            exact sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
        rw [dist_eq_norm, show L q (θ q) j m =
            ∮ z in C(0, δ j / 4), (z ^ (m + 1))⁻¹ * h i q z from rfl,
          ← circleIntegral.integral_sub (hqc.circleIntegrable hd4.le)
            (hcont.circleIntegrable hd4.le)]
        refine (circleIntegral.norm_integral_le_of_norm_le_const hd4.le
          (C := ((δ j / 4) ^ (m + 1))⁻¹ * (ε / (2 * D))) fun z hz => ?_).trans_lt ?_
        · have hzc : z ∈ closedBall (c i) (2 * ρ i) := by
            rw [hci, hρi]
            exact closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hz)
          rw [mem_sphere, dist_zero_right] at hz
          rw [← mul_sub, norm_mul, norm_inv, norm_pow, hz]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← dist_eq_norm, dist_comm]
          exact (hq z hzc).le
        · rw [show 2 * Real.pi * (δ j / 4) * (((δ j / 4) ^ (m + 1))⁻¹ * (ε / (2 * D))) =
            D * (ε / (2 * D)) by rw [hD]; ring,
            show D * (ε / (2 * D)) = ε / 2 by field_simp]
          linarith
      have hlim2 : Tendsto (fun q => L q (θ q) j m) (u : Filter (ℕ × P)) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 by positivity)
        filter_upwards [huA, hu1.eventually (eventually_gt_atTop (max m N))] with q hq hq1
        have hle := (hθ q hq).2.2 j m ((le_max_left _ _).trans_lt hq1)
        rw [dist_zero_right]
        refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hle.trans ?_).trans_lt hN)
        exact one_div_le_one_div_of_le (by positivity) (by
          exact_mod_cast Nat.succ_le_succ ((le_max_right m N).trans hq1.le))
      exact tendsto_nhds_unique hlim1 hlim2
    have hpow : ∀ z ∈ ball (0 : ℂ) (δ j / 4), H i z = 0 := by
      intro z hz
      have hd : DiffContOnCl ℂ (H i) (ball (0 : ℂ) (δ j / 4)) := by
        refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball _ (div_pos (hδ j) four_pos).ne']
        refine (hHd i).mono ?_
        rw [hci, hρi]
        exact closedBall_subset_ball (by linarith [hδ j])
      set r : ℝ≥0 := ⟨δ j / 4, (div_pos (hδ j) four_pos).le⟩
      have hp : HasFPowerSeriesOnBall (H i) (cauchyPowerSeries (H i) 0 (δ j / 4)) 0 r :=
        hd.hasFPowerSeriesOnBall (R := r) (show (0 : ℝ≥0) < r from div_pos (hδ j) four_pos)
      have hcoef : cauchyPowerSeries (H i) 0 (δ j / 4) = 0 := by
        funext m
        ext
        simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
          FormalMultilinearSeries.zero_apply, zero_apply, smul_eq_mul, sub_zero]
        rw [show (∮ z in C(0, δ j / 4), z⁻¹ ^ m * (z⁻¹ * H i z)) = 0 by
          refine (circleIntegral.integral_congr (div_pos (hδ j) four_pos).le fun z _ => ?_).trans
            (hint m)
          simp only [pow_succ, mul_inv, inv_pow, mul_assoc]]
        simp
      rw [hcoef] at hp
      exact (hp.hasSum_sub (y := z) (by
        rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
        exact hz)).unique (by simp)
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((hHd i).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self (by linarith [hρ i])) ?_
    rw [hci]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (div_pos (hδ j) four_pos))] with z hz
    exact hpow z hz
  -- vanishing spreads over overlaps
  have hspread : ∀ i j, (∀ z ∈ ball (c i) (5 / 2 * ρ i), H i z = 0) → (V i ∩ V j).Nonempty →
      ∀ z ∈ ball (c j) (5 / 2 * ρ j), H j z = 0 := by
    rintro i j hi ⟨y, hyi, hyj⟩
    set z₀ := ζ j s₀ y with hz₀
    have hO : IsOpen ((ζ j s₀).target ∩ (ζ j s₀).symm ⁻¹' V i ∩ ball (c j) (ρ j)) :=
      ((ζ j s₀).symm.isOpen_inter_preimage (hVo i)).inter isOpen_ball
    have hz₀O : z₀ ∈ (ζ j s₀).target ∩ (ζ j s₀).symm ⁻¹' V i ∩ ball (c j) (ρ j) :=
      ⟨⟨(ζ j s₀).map_source hyj.1, by rw [mem_preimage, (ζ j s₀).left_inv hyj.1]; exact hyi⟩,
        hyj.2⟩
    obtain ⟨σ, hσ, hσO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀O)
    have hσt : closedBall z₀ σ ⊆ (ζ j s₀).target := fun z hz => (hσO hz).1.1
    obtain ⟨Lc, hLc, hDL, hLV⟩ := exists_compact_between
      ((isCompact_closedBall z₀ σ).image_of_continuousOn ((ζ j s₀).continuousOn_symm.mono hσt))
      (hVo i) (image_subset_iff.2 fun z hz => (hσO hz).1.2)
    have hev1 := (hfam j).eventually_symm (closedBall z₀ σ) (isCompact_closedBall _ _) hσt
      (interior Lc) isOpen_interior hDL
    have hev2 := (hfam i).eventually_apply Lc hLc (fun w hw => (hLV hw).1) (ball (c i) (ρ i))
      isOpen_ball (image_subset_iff.2 fun w hw => (hLV hw).2)
    have hloc : ∀ z ∈ ball z₀ (σ / 2), H j z = 0 := by
      intro z hz
      have hzc : z ∈ closedBall (c j) (2 * ρ j) := closedBall_subset_closedBall
        (by linarith [hρ j]) (ball_subset_closedBall
          (hσO (closedBall_subset_closedBall (half_le_self hσ.le) (ball_subset_closedBall hz))).2)
      refine tendsto_nhds_unique ((hH j).tendsto_at hzc) ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      set D := ρ i / (σ / 2)
      have hD0 : 0 < D := div_pos (hρ i) (half_pos hσ)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hH i) (ε / D) (by positivity), huA,
        hu2.eventually hev1, hu2.eventually hev2] with q hq hqA h1 h2
      obtain ⟨hθm, -, -⟩ := hθ q hqA
      obtain ⟨hmi, -⟩ := hqA.1 i
      obtain ⟨hmj, -⟩ := hqA.1 j
      set w := ((ζ j q.2).symm.trans (ζ i q.2) : OpenPartialHomeomorph ℂ ℂ)
      have hws : closedBall z₀ σ ⊆ w.source := fun v hv =>
        ⟨h1.1 hv, h2.1 (interior_subset (h1.2 (mem_image_of_mem _ hv)))⟩
      have hwb : ∀ v ∈ closedBall z₀ σ, w v ∈ ball (c i) (ρ i) := fun v hv =>
        h2.2 (mem_image_of_mem _ (interior_subset (h1.2 (mem_image_of_mem _ hv))))
      let ei : atlas ℂ (MaximalSurface (C q.2).Curve) := ⟨ζ i q.2, hmi⟩
      let ej : atlas ℂ (MaximalSurface (C q.2).Curve) := ⟨ζ j q.2, hmj⟩
      have hwd : DifferentiableOn ℂ w w.source := differentiableOn_transition ei ej
      have hzs : closedBall z (σ / 2) ⊆ closedBall z₀ σ := by
        refine closedBall_subset_closedBall' ?_
        rw [mem_ball] at hz
        linarith
      have hzσ : z ∈ closedBall z₀ σ := hzs (mem_closedBall_self (half_pos hσ).le)
      have hwz : ‖deriv w z‖ ≤ D := by
        have hd : DiffContOnCl ℂ (fun v => w v - c i) (ball z (σ / 2)) := by
          refine DifferentiableOn.diffContOnCl ((hwd.sub_const _).mono ?_)
          rw [closure_ball _ (half_pos hσ).ne']
          exact hzs.trans hws
        have := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hσ) hd
          (C := ρ i) fun v hv => by
            have hvb := hwb v (hzs (sphere_subset_closedBall hv))
            rw [mem_ball, dist_eq_norm] at hvb
            exact hvb.le
        rwa [deriv_sub_const] at this
      have heq : h j q z = h i q (w z) * deriv w z := by
        simp only [h, formIn_of_mem (X := MaximalSurface (C q.2).Curve) _ hmi,
          formIn_of_mem (X := MaximalSurface (C q.2).Curve) _ hmj]
        exact (hθm ⟨ζ i q.2, hmi⟩ ⟨ζ j q.2, hmj⟩).2.2 z (hws hzσ)
      have hwc : w z ∈ closedBall (c i) (2 * ρ i) :=
        closedBall_subset_closedBall (by linarith [hρ i]) (ball_subset_closedBall (hwb z hzσ))
      have hsmall : ‖h i q (w z)‖ < ε / D := by
        have h0 := hi (w z) (ball_subset_ball (by linarith [hρ i]) (hwb z hzσ))
        have h3 := hq (w z) hwc
        rwa [h0, dist_zero_left] at h3
      rw [dist_zero_right, heq, norm_mul]
      calc ‖h i q (w z)‖ * ‖deriv w z‖ ≤ ‖h i q (w z)‖ * D :=
            mul_le_mul_of_nonneg_left hwz (norm_nonneg _)
        _ < ε / D * D := mul_lt_mul_of_pos_right hsmall hD0
        _ = ε := div_mul_cancel₀ _ hD0.ne'
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((hHd j).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (z₀ := z₀) (ball_subset_ball (by linarith [hρ j]) hz₀O.2) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hσ) : z₀ ∈ ball z₀ (σ / 2))]
      with z hz
    exact hloc z hz
  -- so the limit vanishes
  have hall : ∀ i, ∀ z ∈ ball (c i) (5 / 2 * ρ i), H i z = 0 := by
    set Z : Set S.carrier := ⋃ i ∈ {i | ∀ z ∈ ball (c i) (5 / 2 * ρ i), H i z = 0}, V i with hZ
    have hZc : IsClopen Z := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
        isOpen_biUnion fun i _ => hVo i⟩
      obtain ⟨i, hi⟩ := hVcov y
      refine mem_of_superset ((hVo i).mem_nhds hi) fun z hz hzZ => ?_
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzZ
      exact hy (mem_iUnion₂.2 ⟨i, hspread k i hk ⟨z, hzk, hz⟩, hi⟩)
    intro i
    obtain ⟨j, hj⟩ := hx (pt i)
    have hmem : pt i ∈ Z := by
      refine (IsClopen.connectedComponent_subset hZc
        (mem_iUnion₂.2 ⟨Sum.inl j, hzero j, hptV (Sum.inl j)⟩ : x j ∈ Z)) ?_
      rw [← connectedComponent_eq hj]
      exact mem_connectedComponent
    obtain ⟨k, hk, hik⟩ := mem_iUnion₂.1 hmem
    exact hspread k i hk ⟨_, hik, hptV i⟩
  -- but the energy stays one
  set T : ℝ := ∑ i, volume.real (closedBall (c i) (2 * ρ i)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨q, hqA, hq⟩ := (huA.and (eventually_all.2 fun i =>
    Metric.tendstoUniformlyOn_iff.1 (hH i) (Real.sqrt (1 / (2 * (T + 1))))
      (Real.sqrt_pos.2 (by positivity)))).exists
  obtain ⟨hθm, hθE, -⟩ := hθ q hqA
  have hle := formEnergy_le_sum_setIntegral (conjForm_mem hθm)
    (e := fun i => ⟨ζ i q.2, (hqA.1 i).1⟩) (K := K) hKc (fun i => (hqA.1 i).2.2.1)
    (fun y => ⟨(hVcov y).choose, hVK _ (hVcov y).choose_spec⟩)
    (U := fun i => ball (c i) (2 * ρ i)) (fun i => isOpen_ball) (fun i => (hqA.1 i).2.2.2)
    (fun i => ball_subset_closedBall) (fun i => isCompact_closedBall _ _)
    (fun i => (closedBall_subset_closedBall (by linarith [hρ i])).trans (hqA.1 i).2.1)
  rw [hθE] at hle
  have hlt : ∀ i, ∫ z in closedBall (c i) (2 * ρ i),
      normSq (conj (θ q ⟨ζ i q.2, (hqA.1 i).1⟩ z)) ≤
        1 / (2 * (T + 1)) * volume.real (closedBall (c i) (2 * ρ i)) := by
    intro i
    have hsq : ∀ z ∈ closedBall (c i) (2 * ρ i),
        normSq (conj (θ q ⟨ζ i q.2, (hqA.1 i).1⟩ z)) ≤ 1 / (2 * (T + 1)) := fun z hz => by
      have h0 := hall i z (closedBall_subset_ball (by linarith [hρ i]) hz)
      have h1 := hq i z hz
      simp only [h, formIn_of_mem (X := MaximalSurface (C q.2).Curve) _ (hqA.1 i).1, h0,
        dist_zero_left] at h1
      rw [normSq_conj, normSq_eq_norm_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1.le 2).trans_eq (Real.sq_sqrt (by positivity))
    have hc : ContinuousOn (fun z => normSq (conj (θ q ⟨ζ i q.2, (hqA.1 i).1⟩ z)))
        (closedBall (c i) (2 * ρ i)) :=
      continuous_normSq.comp_continuousOn (continuous_conj.comp_continuousOn
        ((hθm ⟨ζ i q.2, (hqA.1 i).1⟩ ⟨ζ i q.2, (hqA.1 i).1⟩).1.continuousOn.mono
          ((closedBall_subset_closedBall (by linarith [hρ i])).trans (hqA.1 i).2.1)))
    refine (setIntegral_mono_on (hc.integrableOn_compact (isCompact_closedBall _ _))
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top) measurableSet_closedBall
      hsq).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have := hle.trans (Finset.sum_le_sum fun i _ => hlt i)
  rw [← Finset.mul_sum, ← hT, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
  linarith

end FarTopology.ConformalBlocks

end
