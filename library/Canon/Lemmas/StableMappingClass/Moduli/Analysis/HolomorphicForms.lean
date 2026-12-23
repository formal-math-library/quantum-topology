/-
The holomorphic forms of a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The holomorphic forms of a compact Riemann surface

They form a finite dimensional space: a form whose first `m` Taylor coefficients vanish at the
centres of a finite covering by coordinate discs is, on the discs, at most `2 ^ (-m)` times its
bound on the discs of twice the radius, which is a fixed multiple of its bound on the discs. The
pairing of a form with its conjugate is positive.

## Main results

* `instance : Module.Finite ℂ (holomorphicOneForms X)`.
* `conjForm_mem`, `eq_zero_of_formPairing_conj_eq_zero`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter RiemannSurface Metric
open scoped Real Topology ContDiff ComplexConjugate Manifold

noncomputable section

/-- Taking the divided difference is linear on functions differentiable at the point. -/
theorem dslope_add_const_mul {f g : ℂ → ℂ} {c : ℂ} (hf : DifferentiableAt ℂ f c)
    (hg : DifferentiableAt ℂ g c) (a : ℂ) :
    dslope (fun z => f z + a * g z) c = fun z => dslope f c z + a * dslope g c z := by
  funext z
  rcases eq_or_ne z c with rfl | hz
  · simp [dslope_same, deriv_fun_add hf (hg.const_mul a)]
  · simp only [dslope_of_ne _ hz, slope, vsub_eq_sub, smul_eq_mul]
    ring

/-- The divided differences of a function holomorphic on an open set are holomorphic there. -/
theorem differentiableOn_iterate_dslope {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hc : c ∈ U) (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ ((fun g => dslope g c)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Complex.differentiableOn_dslope (hU.mem_nhds hc)).2 ih

/-- Iterated divided differences are linear. -/
theorem iterate_dslope_add_const_mul {f g : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hc : c ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (a : ℂ) (k : ℕ) :
    (fun h => dslope h c)^[k] (fun z => f z + a * g z) =
      fun z => (fun h => dslope h c)^[k] f z + a * (fun h => dslope h c)^[k] g z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact dslope_add_const_mul
      ((differentiableOn_iterate_dslope hU hc hf k).differentiableAt (hU.mem_nhds hc))
      ((differentiableOn_iterate_dslope hU hc hg k).differentiableAt (hU.mem_nhds hc)) a

/-- A function with vanishing first divided differences is a power times the next one. -/
theorem eq_pow_mul_iterate_dslope {f : ℂ → ℂ} {c : ℂ} {m : ℕ}
    (h : ∀ k < m, (fun g => dslope g c)^[k] f c = 0) (z : ℂ) :
    f z = (z - c) ^ m * (fun g => dslope g c)^[m] f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih fun k hk => h k (Nat.lt_succ_of_lt hk)]
    have h1 := sub_smul_dslope ((fun g => dslope g c)^[m] f) c z
    rw [h m (Nat.lt_succ_self m), sub_zero, smul_eq_mul] at h1
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, h1]

/-- Schwarz's bound for a function vanishing to order `m` at the centre. -/
theorem norm_le_of_iterate_dslope_eq_zero {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hR : 0 < R) (hRU : closedBall c R ⊆ U) (hf : DifferentiableOn ℂ f U) {m : ℕ}
    (h : ∀ k < m, (fun g => dslope g c)^[k] f c = 0) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    (hrR : r ≤ R) {z : ℂ} (hz : z ∈ closedBall c r) : ‖f z‖ ≤ (r / R) ^ m * M := by
  set q := (fun g => dslope g c)^[m] f with hq
  have hqd : DifferentiableOn ℂ q U :=
    differentiableOn_iterate_dslope hU (hRU (mem_closedBall_self hR.le)) hf m
  have hsphere : ∀ w ∈ frontier (ball c R), ‖q w‖ ≤ M / R ^ m := fun w hw => by
    rw [frontier_ball c hR.ne'] at hw
    have hwn : ‖w - c‖ = R := by rw [← dist_eq_norm]; exact hw
    have h1 := hM w (sphere_subset_closedBall hw)
    rw [eq_pow_mul_iterate_dslope h w, norm_mul, norm_pow, hwn] at h1
    rw [le_div_iff₀ (pow_pos hR m)]
    linarith
  have hcl : closure (ball c R) ⊆ U := by rwa [closure_ball c hR.ne']
  have hqz : ‖q z‖ ≤ M / R ^ m :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hqd.mono hcl).diffContOnCl hsphere (by
        rw [closure_ball c hR.ne']; exact closedBall_subset_closedBall hrR hz)
  have hzn : ‖z - c‖ ≤ r := by rw [← dist_eq_norm]; exact hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hR.le))
  rw [eq_pow_mul_iterate_dslope h z, norm_mul, norm_pow, ← hq, div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hR m), mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn m) ((le_div_iff₀ (pow_pos hR m)).1 hqz)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le m))
    (pow_nonneg ((norm_nonneg _).trans hzn) m)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- On finitely many coordinate discs covering the surface a holomorphic form controls its values
on the larger discs. -/
private theorem exists_bound {N : ℕ} (c : Fin N → atlas ℂ X) (z₀ : Fin N → ℂ) (δ : Fin N → ℝ)
    (hsub : ∀ j, closedBall (z₀ j) (2 * δ j) ⊆ (c j).1.target) (hδ : ∀ j, 0 < δ j)
    (hcov : ∀ x : X, ∃ j, x ∈ (c j).1.source ∧ (c j).1 x ∈ closedBall (z₀ j) (δ j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ holomorphicOneForms X, ∀ M : ℝ,
      (∀ j, ∀ z ∈ closedBall (z₀ j) (δ j), ‖θ (c j) z‖ ≤ M) →
      ∀ j, ∀ z ∈ closedBall (z₀ j) (2 * δ j), ‖θ (c j) z‖ ≤ B * M := by
  classical
  have hsub1 : ∀ k, closedBall (z₀ k) (δ k) ⊆ (c k).1.target := fun k =>
    (closedBall_subset_closedBall (by linarith [hδ k])).trans (hsub k)
  let K : Fin N × Fin N → Set ℂ := fun p => closedBall (z₀ p.1) (2 * δ p.1) ∩
    (c p.1).1.symm ⁻¹' ((c p.2).1.symm '' closedBall (z₀ p.2) (δ p.2))
  have hKs : ∀ p, K p ⊆ ((c p.1).1.symm.trans (c p.2).1).source := fun p z hz => by
    obtain ⟨w, hw, hwz⟩ := hz.2
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨hsub p.1 hz.1, hwz ▸ (c p.2).1.map_target (hsub1 p.2 hw)⟩
  have hKc : ∀ p, IsCompact (K p) := fun p => by
    have h1 : IsClosed (K p) :=
      ((c p.1).1.continuousOn_symm.mono (hsub p.1)).preimage_isClosed_of_isClosed
        isClosed_closedBall
        ((isCompact_closedBall _ _).image_of_continuousOn
          ((c p.2).1.continuousOn_symm.mono (hsub1 p.2))).isClosed
    exact (isCompact_closedBall _ _).of_isClosed_subset h1 inter_subset_left
  have hb : ∀ p, ∃ B : ℝ, ∀ z ∈ K p, ‖deriv ((c p.1).1.symm.trans (c p.2).1) z‖ ≤ B := fun p =>
    (hKc p).exists_bound_of_continuousOn
      (((differentiableOn_transition (c p.2) (c p.1)).deriv
        ((c p.1).1.symm.trans (c p.2).1).open_source).continuousOn.mono (hKs p))
  choose B hB using hb
  refine ⟨∑ p, |B p|, Finset.sum_nonneg fun p _ => abs_nonneg _, fun θ hθ M hM j z hz => ?_⟩
  obtain ⟨k, hks, hk⟩ := hcov ((c j).1.symm z)
  have hzK : z ∈ K (j, k) := ⟨hz, _, hk, (c k).1.left_inv hks⟩
  rw [(hθ (c k) (c j)).2.2 z (hKs (j, k) hzK), norm_mul]
  have hv : ‖θ (c k) (((c j).1.symm.trans (c k).1) z)‖ ≤ M := hM k _ hk
  have hd := (hB (j, k) z hzK).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p => |B p|) (fun p _ => abs_nonneg _) (Finset.mem_univ (j, k))))
  rw [mul_comm]
  exact mul_le_mul hd hv (norm_nonneg _) (Finset.sum_nonneg fun p _ => abs_nonneg _)

/-- **Finiteness.** The holomorphic forms of a compact surface form a finite dimensional space. -/
instance finite_holomorphicOneForms : Module.Finite ℂ (holomorphicOneForms X) := by
  classical
  have hex : ∀ x : X, ∃ δ : ℝ, 0 < δ ∧
      closedBall (chartAt ℂ x x) (2 * δ) ⊆ (chartAt ℂ x).target := fun x => by
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (chartAt ℂ x).open_target _
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    exact ⟨ε / 4, by linarith, (closedBall_subset_ball (by linarith)).trans h⟩
  choose d hd hdsub using hex
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun x => (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (d x))
    fun x => ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, mem_ball_self (hd x)⟩
  let x₀ : Fin s.card → X := fun j => (s.equivFin.symm j).1
  let c : Fin s.card → atlas ℂ X := fun j => ⟨chartAt ℂ (x₀ j), chart_mem_atlas ℂ (x₀ j)⟩
  let z₀ : Fin s.card → ℂ := fun j => chartAt ℂ (x₀ j) (x₀ j)
  let δ : Fin s.card → ℝ := fun j => d (x₀ j)
  have hsub : ∀ j, closedBall (z₀ j) (2 * δ j) ⊆ (c j).1.target := fun j => hdsub (x₀ j)
  have hδ : ∀ j, 0 < δ j := fun j => hd (x₀ j)
  have hcov : ∀ x : X, ∃ j, x ∈ (c j).1.source ∧ (c j).1 x ∈ closedBall (z₀ j) (δ j) := fun x => by
    have hx : x ∈ ⋃ y ∈ s, (chartAt ℂ y).source ∩ chartAt ℂ y ⁻¹' ball (chartAt ℂ y y) (d y) := by
      rw [hs]; trivial
    obtain ⟨y, hy, h1, h2⟩ := mem_iUnion₂.1 hx
    refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simp only [c, z₀, δ, x₀, Equiv.symm_apply_apply]
    exact ⟨h1, ball_subset_closedBall h2⟩
  obtain ⟨B, hB0, hB⟩ := exists_bound c z₀ δ hsub hδ hcov
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (B + 1)⁻¹ by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hmem : ∀ j, z₀ j ∈ (c j).1.target := fun j =>
    hsub j (mem_closedBall_self (by linarith [hδ j]))
  let L : holomorphicOneForms X →ₗ[ℂ] Fin s.card × Fin m → ℂ :=
    { toFun := fun θ p => (fun g => dslope g (z₀ p.1))^[p.2] (θ.1 (c p.1)) (z₀ p.1)
      map_add' := fun θ η => funext fun p => by
        have h := iterate_dslope_add_const_mul (c p.1).1.open_target (hmem p.1)
          (θ.2 (c p.1) (c p.1)).1 (η.2 (c p.1) (c p.1)).1 1 p.2
        simp only [one_mul] at h
        simpa [Pi.add_def] using congrFun h (z₀ p.1)
      map_smul' := fun a θ => funext fun p => by
        have h := iterate_dslope_add_const_mul (c p.1).1.open_target (hmem p.1)
          (θ.2 (c p.1) (c p.1)).1 (θ.2 (c p.1) (c p.1)).1 (a - 1) p.2
        have e1 : (fun z => θ.1 (c p.1) z + (a - 1) * θ.1 (c p.1) z) =
            (a • θ : holomorphicOneForms X).1 (c p.1) := by
          funext z
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e1] at h
        simp only [h, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  refine FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2
    fun θ hθ => ?_))
  have hzero : ∀ j, ∀ k < m, (fun g => dslope g (z₀ j))^[k] (θ.1 (c j)) (z₀ j) = 0 :=
    fun j k hk => congrFun hθ (j, ⟨k, hk⟩)
  have hcont : ∀ j, ∃ M, ∀ z ∈ closedBall (z₀ j) (δ j), ‖θ.1 (c j) z‖ ≤ M := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn ((θ.2 (c j) (c j)).1.continuousOn.mono
      ((closedBall_subset_closedBall (by linarith [hδ j])).trans (hsub j)))
  choose M hM using hcont
  -- a bound improves itself
  have hstep : ∀ A : ℝ, (∀ j, ∀ z ∈ closedBall (z₀ j) (δ j), ‖θ.1 (c j) z‖ ≤ A) →
      ∀ j, ∀ z ∈ closedBall (z₀ j) (δ j), ‖θ.1 (c j) z‖ ≤ (1 / 2) ^ m * (B * A) := by
    intro A hA j z hz
    have h := norm_le_of_iterate_dslope_eq_zero (c j).1.open_target (by linarith [hδ j]) (hsub j)
      (θ.2 (c j) (c j)).1 (hzero j) (fun w hw => hB θ.1 θ.2 A hA j w hw)
      (by linarith [hδ j]) hz
    rwa [show δ j / (2 * δ j) = 1 / 2 by field_simp [(hδ j).ne']] at h
  set q : ℝ := (1 / 2) ^ m * B with hq
  have hq1 : q < 1 := by
    calc q ≤ (B + 1)⁻¹ * B := mul_le_mul_of_nonneg_right hm.le hB0
      _ < 1 := by rw [inv_mul_lt_iff₀ (by positivity), mul_one]; linarith
  have hiter : ∀ n : ℕ, ∀ j, ∀ z ∈ closedBall (z₀ j) (δ j),
      ‖θ.1 (c j) z‖ ≤ q ^ n * ∑ i, |M i| := by
    intro n
    induction n with
    | zero =>
      intro j z hz
      rw [pow_zero, one_mul]
      exact (hM j z hz).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)))
    | succ n ih =>
      intro j z hz
      refine (hstep _ ih j z hz).trans (le_of_eq ?_)
      rw [hq, pow_succ]
      ring
  have hsmall : ∀ j, ∀ z ∈ closedBall (z₀ j) (δ j), θ.1 (c j) z = 0 := fun j z hz => by
    have hlim : Tendsto (fun n : ℕ => q ^ n * ∑ i, |M i|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).mul_const
        (∑ i, |M i|)
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun n => hiter n j z hz)
  refine Subtype.ext (funext fun e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target
  · obtain ⟨j, hjs, hj⟩ := hcov (e.1.symm z)
    have hz' : z ∈ (e.1.symm.trans (c j).1).source := by simp [hz, hjs]
    rw [(θ.2 (c j) e).2.2 z hz', show (e.1.symm.trans (c j).1) z = (c j).1 (e.1.symm z) from rfl,
      hsmall j _ hj, zero_mul]
    rfl
  · exact (θ.2 e e).2.1 hz

omit [CompactSpace X] [RiemannSurface X] in
/-- The conjugate of a holomorphic form is a smooth form of type `(0, 1)`. -/
theorem conjForm_mem {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X) :
    (fun e z => conj (θ e z)) ∈ zeroOneForms X := fun e e' =>
  ⟨conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
    (((hθ e e).1.contDiffOn e.1.open_target (n := ∞)).restrict_scalars ℝ),
    fun z hz => by simp [(hθ e e).2.1 hz],
    fun z hz => by simp [(hθ e e').2.2 z hz]⟩

/-- The pairing of a holomorphic form with its conjugate vanishes only for the zero form. -/
theorem eq_zero_of_formPairing_conj_eq_zero {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms X) (h : formPairing (fun e z => conj (θ e z)) θ = 0) :
    θ = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  choose t ht0 ht using C.nonneg
  rw [formPairing, hC, Cutoffs.integral] at h
  set f : Fin C.num → ℂ → ℝ := fun j z => t j ((C.chart j).1.symm z) * normSq (θ (C.chart j) z)
  have hf : ∀ j z, C.fn j ((C.chart j).1.symm z) * (conj (θ (C.chart j) z) * θ (C.chart j) z) =
      (f j z : ℂ) := fun j z => by
    simp only [f, ht, ofReal_mul, normSq_eq_conj_mul_self]
  simp only [hf, integral_complex_ofReal, ← ofReal_sum, ofReal_eq_zero] at h
  have hpart : ∀ j, ∫ z in (C.chart j).1.target, f j z = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => setIntegral_nonneg
      (C.chart i).1.open_target.measurableSet fun z _ =>
        mul_nonneg (ht0 i _) (normSq_nonneg _)).1 h j (Finset.mem_univ j)
  have hfc : ∀ j, ContinuousOn (f j) (C.chart j).1.target := fun j => by
    have h1 : ContinuousOn (fun z => (C.fn j ((C.chart j).1.symm z)).re) (C.chart j).1.target :=
      continuous_re.comp_continuousOn (C.smooth j (C.chart j)).continuousOn
    simp only [ht, ofReal_re] at h1
    exact h1.mul (continuous_normSq.comp_continuousOn (hθ (C.chart j) (C.chart j)).1.continuousOn)
  have hvanish : ∀ j, ∀ z ∈ (C.chart j).1.target, f j z = 0 := fun j => by
    have hi : IntegrableOn (f j) (C.chart j).1.target := by
      have h1 := (integrableOn_mul_density (isDensity_zeroOne_mul (conjForm_mem hθ) hθ)
        (C.smooth j).continuous (C.chart j) (C.tsupport_subset j)).re
      simpa [IntegrableOn, hf] using h1
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (ht0 j _) (normSq_nonneg _)) hi).1 (hpart j)
    exact Measure.eqOn_open_of_ae_eq h1 (C.chart j).1.open_target (hfc j) continuousOn_const
  funext e z
  by_cases hz : z ∈ e.1.target
  · obtain ⟨j, hj⟩ : ∃ j, C.fn j (e.1.symm z) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simpa [hcon] using C.sum_eq_one (e.1.symm z)
    have hjs : e.1.symm z ∈ (C.chart j).1.source := C.tsupport_subset j (subset_tsupport _ hj)
    have hz' : z ∈ (e.1.symm.trans (C.chart j).1).source := by simp [hz, hjs]
    have h0 := hvanish j _ ((C.chart j).1.map_source hjs)
    simp only [f, (C.chart j).1.left_inv hjs] at h0
    rw [ht] at hj
    have hw := normSq_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hj))
    rw [(hθ (C.chart j) e).2.2 z hz', show ((e.1.symm.trans (C.chart j).1) z) =
      (C.chart j).1 (e.1.symm z) from rfl, hw, zero_mul]
    rfl
  · exact (hθ e e).2.1 hz

end

end StableMappingClass.Moduli
