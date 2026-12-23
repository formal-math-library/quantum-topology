/-
The estimates of the linearised monopole operator on a manifold with a cylindrical end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.FlatEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Estimates on a manifold with a cylindrical end

A framed three-manifold has a cylindrical end if it has a proper exhaustion `τ` over whose positive
part the frame is flat up to a rotation, with bounded structure functions, and `τ` is the third
coordinate up to sign. On jets supported in the end the operator at a constant spinor `s ≠ 0` is
bounded below in `L²_1`, with a constant independent of the support. On jets supported in a compact set the operator of a bounded
configuration satisfies the elliptic estimate.

## Main definitions

* `SeibergWitten.Cylinder.IsCylindricalEnd`: a cylindrical end.

## Main results

* `SeibergWitten.Cylinder.tendsto_jetSmul`: jets are limits of their cut-offs.
* `SeibergWitten.Cylinder.norm_le_of_value_le`: the bound in `L²_1` from that of the value.
* `SeibergWitten.Cylinder.exists_norm_le_constant`: the bound from below on the end.
* `SeibergWitten.Cylinder.exists_norm_le_of_isCompact`: the elliptic estimate.
* `SeibergWitten.Cylinder.norm_jetDeriv_le`: its form with a constant for all manifolds.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The bound in `L²_1` of a jet with compact support by its image, given the bound `b` of its
value, the bound `N` of the structure functions and `B` of the part of order zero. -/
def supportConstant (N B b : ℝ) : ℝ :=
  ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ *
    (b + 3 * (2 * (1 + B * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ * b) +
      √(principalConstant N) * b))

/-- It is not negative. -/
theorem supportConstant_nonneg {N B b : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) :
    0 ≤ supportConstant N B b := by
  unfold supportConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- A cylindrical end: a proper exhaustion `τ` over whose positive part the frame is flat up to a
rotation which turns the first field to the direction, with bounded structure functions, and `τ`
is the third coordinate up to sign. -/
structure IsCylindricalEnd (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (τ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ τ
  isCompact_le : ∀ R, IsCompact {x | τ x ≤ R}
  isRotatedFlatRegion : IsRotatedFlatRegion he u {x | 0 < τ x}
  exists_bound_structureFunction :
    ∃ N : ℝ, ∀ x, 0 < τ x → ∀ i j k, |structureFunction he i j k x| ≤ N
  abs_frameDeriv_eq : ∀ x, 0 < τ x → ∀ i, |frameDeriv e i τ x| = if i = 2 then 1 else 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The derivatives of the exhaustion are bounded. -/
theorem IsCylindricalEnd.exists_bound_frameDeriv (h : IsCylindricalEnd he u τ) :
    ∃ B : ℝ, ∀ x i, |frameDeriv e i τ x| ≤ B := by
  have hc : Continuous fun x => ∑ i, |frameDeriv e i τ x| :=
    continuous_finsetSum _ fun i _ => (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous h.contMDiff (by simp)).abs
  obtain ⟨B, hB⟩ := ((h.isCompact_le 0).image hc).bddAbove
  refine ⟨max B 1, fun x i => ?_⟩
  by_cases hx : τ x ≤ 0
  · exact ((Finset.single_le_sum (f := fun i => |frameDeriv e i τ x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (hB (mem_image_of_mem _ hx))).trans (le_max_left _ _)
  · rw [h.abs_frameDeriv_eq x (not_le.1 hx)]
    split_ifs <;> simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- Cut-offs with compact support which exhaust the manifold, with bounded derivatives. -/
theorem IsCylindricalEnd.exists_exhaustion (h : IsCylindricalEnd he u τ) :
    ∃ (θ : ℕ → M → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ n, IsBoundedCutoff e (θ n)) ∧
      (∀ n x, |θ n x| ≤ 1 ∧ ∀ i, |frameDeriv e i (θ n) x| ≤ C) ∧
      (∀ n, tsupport (θ n) ⊆ {x | τ x ≤ 2 * (n + 1 : ℝ)}) ∧
      ∀ x, ∀ᶠ n in atTop, θ n =ᶠ[𝓝 x] fun _ => 1 := by
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 - t)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ0 : ∀ t, 2 ≤ t → ψ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 : ∀ t, t ≤ 1 → ψ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hd0 : ∀ t ∉ Icc (1 : ℝ) 2, deriv ψ t = 0 := fun t ht => by
    rcases lt_or_ge t 1 with h1 | h1
    · exact (show ψ =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
        filter_upwards [Iio_mem_nhds h1] with s hs using hψ1 s hs.le).deriv_eq.trans (deriv_const _ _)
    · have h2 : 2 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      exact (show ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
        filter_upwards [Ioi_mem_nhds h2] with s hs using hψ0 s hs.le).deriv_eq.trans (deriv_const _ _)
  obtain ⟨D, hD⟩ := (hψ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc hd0)
  obtain ⟨B, hB⟩ := h.exists_bound_frameDeriv
  have hψn : ∀ n : ℕ, ContDiff ℝ ∞ fun t => ψ ((n + 1 : ℝ)⁻¹ * t) := fun n =>
    hψ.comp (contDiff_const.mul contDiff_id)
  have hdn : ∀ (n : ℕ) t, |deriv (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) t| ≤ D := fun n t => by
    rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))).trans
      ((Real.norm_eq_abs _).symm.trans_le (hD _))
  have hone : ∀ t, |ψ t| ≤ 1 := fun t => abs_le.2
    ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  refine ⟨fun n x => ψ ((n + 1 : ℝ)⁻¹ * τ x), max (D * B) 0, le_max_right _ _, fun n =>
    isBoundedCutoff_comp h.contMDiff hB (hψn n) (C := max 1 D) fun t =>
      ⟨(hone _).trans (le_max_left _ _), (hdn n t).trans (le_max_right _ _)⟩,
    fun n x => ⟨hone _, fun i => ?_⟩, fun n => ?_, fun x => ?_⟩
  · have hψ' : DifferentiableAt ℝ (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) (τ x) :=
      ((hψn n).differentiable (by simp)) _
    have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hψ'.hasFDerivAt).comp x
      (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
    have h2 : frameDeriv e i (fun y => ψ ((n + 1 : ℝ)⁻¹ * τ y)) x =
        fderiv ℝ (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) (τ x) (frameDeriv e i τ x) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1
    rw [h2, fderiv_eq_smul_deriv, smul_eq_mul, abs_mul, mul_comm]
    exact (mul_le_mul (hdn n _) (hB x i) (abs_nonneg _)
      ((abs_nonneg _).trans (hdn n (τ x)))).trans (le_max_left _ _)
  · refine closure_minimal (fun x hx => ?_) (isClosed_le h.contMDiff.continuous continuous_const)
    by_contra hx'
    refine hx (hψ0 _ ?_)
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith [not_le.1 (show ¬ τ x ≤ 2 * (n + 1 : ℝ) from hx')]
  · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : τ x < (n + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds hlt] with y hy
    refine hψ1 _ ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_of_lt hy

/-- The derivative along a field of the frame, in Euclidean triples. -/
def jetDeriv (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L ContinuousLinearMap.proj i ∘L
    ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)).compLpL 2 (frameVolume e) ∘L
      (frameSobolevJets V₈ he).subtypeL

/-- The principal part on jets. -/
def jetPrincipal (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  principalCLM.compLpL 2 (frameVolume e) ∘L (frameSobolevJets V₈ he).subtypeL

/-- A square integrable jet is bounded by its components in other coordinates. -/
private theorem norm_le_norm_compLp_add {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : W →L[ℝ] V) (T : V →L[ℝ] W) (hST : ∀ v, S (T v) = v) (f : Lp (V × (Fin 3 → V)) 2 μ) :
    ‖f‖ ≤ ‖S‖ * (‖(T ∘L ContinuousLinearMap.fst ℝ V (Fin 3 → V)).compLp f‖ + ∑ i,
      ‖(T ∘L ContinuousLinearMap.proj i ∘L
        ContinuousLinearMap.snd ℝ V (Fin 3 → V)).compLp f‖) := by
  set T₀ := T ∘L ContinuousLinearMap.fst ℝ V (Fin 3 → V)
  set T₁ := fun i => T ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V (Fin 3 → V)
  set G : Lp ℝ 2 μ := (Lp.memLp (T₀.compLp f)).norm.toLp _ +
    ∑ i, (Lp.memLp ((T₁ i).compLp f)).norm.toLp _
  have hG : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖S‖ * ‖G x‖ := by
    filter_upwards [T₀.coeFn_compLp f, ae_all_iff.2 fun i => (T₁ i).coeFn_compLp f,
      Lp.coeFn_add ((Lp.memLp (T₀.compLp f)).norm.toLp _)
        (∑ i, (Lp.memLp ((T₁ i).compLp f)).norm.toLp _),
      Lp.coeFn_finsetSum Finset.univ fun i => (Lp.memLp ((T₁ i).compLp f)).norm.toLp _,
      (Lp.memLp (T₀.compLp f)).norm.coeFn_toLp,
      ae_all_iff.2 fun i => (Lp.memLp ((T₁ i).compLp f)).norm.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    have hGx : G x = ‖T (f x).1‖ + ∑ i, ‖T ((f x).2 i)‖ := by
      rw [h3, Pi.add_apply, h4, Finset.sum_apply, h5]
      simp only [h6, h1, h2]
      rfl
    have h0 : 0 ≤ ∑ i, ‖T ((f x).2 i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hle : ∀ v : V, ‖v‖ ≤ ‖S‖ * ‖T v‖ := fun v => by simpa [hST] using S.le_opNorm (T v)
    rw [hGx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine norm_prod_le_iff.2 ⟨(hle _).trans (by nlinarith [norm_nonneg S]),
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hle _).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun i => ‖T ((f x).2 i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := G) hG).trans ?_
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)))) (norm_nonneg _) <;>
  · rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]

/-- The norm of a jet is bounded by those of its value and of its derivatives. -/
theorem norm_jet_le (J : ↥(frameSobolevJets V₈ he)) :
    ‖J‖ ≤ ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ *
      (‖tripleIncl he J‖ + ∑ i, ‖jetDeriv he i J‖) := by
  have h := norm_le_norm_compLp_add (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
    (tripleEquiv : V₈ →L[ℝ] TripleSpace) tripleEquiv.symm_apply_apply J.1
  have h0 : ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
      ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).compLp J.1 = tripleIncl he J := by
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleIncl he J, ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
      ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).coeFn_compLp J.1] with x hx hx'
    rw [hx, hx']
    rfl
  rw [h0] at h
  exact h

omit [BoundarylessManifold I M] in
/-- The square of the norm in `L²` is the integral of the square. -/
theorem norm_sq_eq_integral {F : M → TripleSpace} (f : Lp TripleSpace 2 (frameVolume e))
    (h : f =ᵐ[frameVolume e] F) : ‖f‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂frameVolume e := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

variable [T2Space M]

variable [SigmaCompactSpace M]

/-- **The elliptic estimate of jets with compact support**, with a constant which only depends
on the bound `N` of the structure functions. -/
theorem norm_jetDeriv_le {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {N : ℝ}
    (hN : ∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K) (i : Fin 3) :
    ‖jetDeriv he i J‖ ≤
      2 * ‖jetPrincipal he J‖ + √(principalConstant N) * ‖tripleIncl he J‖ := by
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0, hJfg⟩ := exists_rep_of_supportedJets hK hJ
  have hC0 := principalConstant_nonneg N
  have h := integral_sq_deriv_le_principal he hU hK hKU hN hf hg hfg hf0 hg0
  have h1 : ‖jetDeriv he i J‖ ^ 2 = ∫ x, ‖tripleEquiv (g i x)‖ ^ 2 ∂frameVolume e := by
    refine norm_sq_eq_integral _ ?_
    filter_upwards [((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈)).coeFn_compLp (p := 2) J.1, hJfg] with x hx hx'
    refine hx.trans ?_
    rw [hx']
    rfl
  have h2 : ‖jetPrincipal he J‖ ^ 2 =
      ∫ x, ‖principalCLM (f x, fun i => g i x)‖ ^ 2 ∂frameVolume e := by
    refine norm_sq_eq_integral _ ?_
    filter_upwards [principalCLM.coeFn_compLp (p := 2) J.1, hJfg] with x hx hx'
    exact hx.trans (by rw [hx'])
  have h3 : ‖tripleIncl he J‖ ^ 2 = ∫ x, ‖tripleEquiv (f x)‖ ^ 2 ∂frameVolume e := by
    refine norm_sq_eq_integral _ ?_
    filter_upwards [coeFn_tripleIncl he J, hJfg] with x hx hx'
    rw [hx, hx']
  rw [← h2, ← h3] at h
  have h4 : ‖jetDeriv he i J‖ ^ 2 ≤
      2 * ‖jetPrincipal he J‖ ^ 2 + principalConstant N * ‖tripleIncl he J‖ ^ 2 := by
    rw [h1]
    exact (Finset.single_le_sum (f := fun i => ∫ x, ‖tripleEquiv (g i x)‖ ^ 2 ∂frameVolume e)
      (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)).trans h
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 (h4.trans ?_)
  nlinarith [Real.sq_sqrt hC0, mul_nonneg (Real.sqrt_nonneg (principalConstant N)) (mul_nonneg
    (norm_nonneg (jetPrincipal he J)) (norm_nonneg (tripleIncl he J)))]

omit [SigmaCompactSpace M] in
/-- **Jets are limits of their cut-offs.** -/
theorem tendsto_jetSmul {θ : ℕ → M → ℝ} {C : ℝ} (hθ : ∀ n, IsBoundedCutoff e (θ n))
    (hb : ∀ n x, |θ n x| ≤ 1 ∧ ∀ i, |frameDeriv e i (θ n) x| ≤ C)
    (h1 : ∀ x, ∀ᶠ n in atTop, θ n =ᶠ[𝓝 x] fun _ => 1) (J : ↥(frameSobolevJets V₈ he)) :
    Tendsto (fun n => jetSmul he (hθ n) J) atTop (𝓝 J) := by
  set ν := frameVolume e
  set C' := max C 0
  rw [tendsto_subtype_rng]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have hmem : ∀ n, MemLp (fun x => (jetSmul he (hθ n) J).1 x - J.1 x) 2 ν := fun n =>
    (Lp.memLp _).sub (Lp.memLp _)
  have hint : ∀ n, eLpNorm (fun x => (jetSmul he (hθ n) J).1 x - J.1 x) 2 ν =
      ENNReal.ofReal (√(∫ x, ‖(jetSmul he (hθ n) J).1 x - J.1 x‖ ^ 2 ∂ν)) := fun n => by
    rw [(hmem n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp
  have hlim : Tendsto (fun n => ∫ x, ‖(jetSmul he (hθ n) J).1 x - J.1 x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero M ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ((2 + C') * ‖J.1 x‖) ^ 2) (fun n => (hmem n).1.norm.pow 2)
      (((Lp.memLp J.1).norm.const_mul _).integrable_sq) (fun n => ?_) ?_
    · filter_upwards [coeFn_jetSmul he (hθ n) J] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have hs : ‖θ n x • (J.1 x).1‖ ≤ ‖J.1 x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x).1).trans (norm_fst_le _)
      have hC' : 0 ≤ C' := le_max_right _ _
      rw [add_mul, two_mul, add_right_comm]
      refine add_le_add (norm_prod_le_iff.2 ⟨hs.trans (le_add_of_nonneg_right (by positivity)),
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩) le_rfl
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x).1).trans
          ((norm_le_pi_norm _ i).trans (norm_snd_le _))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (((hb n x).2 i).trans (le_max_left _ _)) (norm_fst_le _) (norm_nonneg _) hC'
    · filter_upwards [ae_all_iff.2 fun n => coeFn_jetSmul he (hθ n) J] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 x] with n hn
      have h0 : ∀ i, frameDeriv e i (θ n) x = 0 := fun i => by
        unfold frameDeriv
        rw [hn.mfderiv_eq, mfderiv_const]
        rfl
      simp [hx n, h0, hn.self_of_nhds]
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
  exact h2.congr fun n => (hint n).symm

variable {c : M → ℍ[ℝ] × (Fin 3 → ℝ)}
  {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The principal part of a jet is bounded by the operator and the value. -/
theorem norm_jetPrincipal_le_linearization
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    {K : Set M} {B : ℝ} (hB : ∀ᵐ x ∂frameVolume e, x ∈ K → ‖linearizationField he u c x‖ ≤ B)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K) :
    ‖jetPrincipal he J‖ ≤
      ‖T J‖ + B * ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ * ‖tripleIncl he J‖ := by
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  refine (norm_le_norm_add_norm_sub' _ (T J)).trans (add_le_add le_rfl ?_)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (jetPrincipal he J) (T J), hT J,
    principalCLM.coeFn_compLp (p := 2) J.1, coeFn_tripleIncl he J, hB,
    (show ∀ᵐ x ∂frameVolume e, x ∉ K → J.1 x = 0 from hJ)] with x h1 h2 h3 h4 h5 h6
  have h3' : jetPrincipal he J x = principalCLM (J.1 x) := h3
  have hsplit : tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)) =
      principalCLM (J.1 x) + linearizationField he u c x (J.1 x).1 := by
    rw [linearizationSymbol_eq_add, principalCLM_apply, linearizationField, _root_.add_apply,
      baseAt_apply]
    abel
  rw [h1, Pi.sub_apply, h2, h3', h4, hsplit, sub_add_cancel_left, norm_neg]
  by_cases hx : x ∈ K
  · refine ((linearizationField he u c x).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (h5 hx) (by simpa [S] using S.le_opNorm (tripleEquiv (J.1 x).1))
      (norm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans (h5 hx))
  · simp [h6 hx]

/-- **The bound in `L²_1` from that of the value**, for jets with compact support. -/
theorem norm_le_of_value_le
    (hT : ∀ J, T J =ᵐ[frameVolume e]
      fun y => tripleEquiv (linearizationSymbol he u y (c y).1 (c y).2 (J.1 y)))
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {N B b : ℝ} (hB0 : 0 ≤ B)
    (hN : ∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N)
    (hB : ∀ᵐ x ∂frameVolume e, x ∈ K → ‖linearizationField he u c x‖ ≤ B)
    {J : ↥(frameSobolevJets V₈ he)} (hJ : J ∈ supportedJets he K)
    (hb : ‖tripleIncl he J‖ ≤ b * ‖T J‖) : ‖J‖ ≤ supportConstant N B b * ‖T J‖ := by
  set S := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  set C := √(principalConstant N)
  have hS : 0 ≤ S := ContinuousLinearMap.opNorm_nonneg _
  have hP : ‖jetPrincipal he J‖ ≤ (1 + B * S * b) * ‖T J‖ := by
    nlinarith [norm_jetPrincipal_le_linearization hT hB hJ,
      mul_le_mul_of_nonneg_left hb (mul_nonneg hB0 hS)]
  have hD : ∀ i, ‖jetDeriv he i J‖ ≤ (2 * (1 + B * S * b) + C * b) * ‖T J‖ := fun i => by
    nlinarith [norm_jetDeriv_le hU hK hKU hN hJ i,
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (principalConstant N))]
  refine (norm_jet_le J).trans ?_
  rw [supportConstant, mul_assoc S, add_mul, mul_assoc 3]
  refine mul_le_mul_of_nonneg_left (add_le_add hb ((Finset.sum_le_sum fun i _ => hD i).trans_eq ?_))
    hS
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [S, C]
  push_cast
  ring

/-- **The operator of the end is bounded below in `L²_1`**, uniformly in the support, for every
configuration which is the constant spinor `s ≠ 0` on the end. -/
theorem exists_norm_le_constant (h : IsCylindricalEnd he u τ) {s : ℝ} (hs : s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : M → ℍ[ℝ] × (Fin 3 → ℝ))
      (hc : MemLp (linearizationField he u c) ∞ (frameVolume e)),
      (∀ x, 0 < τ x → c x = ((s : ℍ[ℝ]), 0)) → ∀ a : ℝ, 0 < a →
        ∀ J ∈ supportedJets he {x | a ≤ τ x}, ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖ := by
  obtain ⟨N, hN⟩ := h.exists_bound_structureFunction
  have hU := h.isRotatedFlatRegion.isParallelRegion
  obtain ⟨θ, C₄, -, hθ, hθb, hθs, hθ1⟩ := h.exists_exhaustion
  refine ⟨supportConstant N (parallelBound s N) (2 / |s|),
    supportConstant_nonneg (parallelBound_nonneg s N) (by positivity),
    fun c hc hcs a ha J hJ => ?_⟩
  set T := boundedLinearization he u c hc
  set A := supportConstant N (parallelBound s N) (2 / |s|)
  have key : ∀ n, ‖jetSmul he (hθ n) J‖ ≤ A * ‖T (jetSmul he (hθ n) J)‖ := fun n => by
    set K := {x | a ≤ τ x} ∩ {x | τ x ≤ 2 * (n + 1 : ℝ)}
    set J' := jetSmul he (hθ n) J
    have hK : IsCompact K := (h.isCompact_le _).inter_left
      (isClosed_le continuous_const h.contMDiff.continuous)
    have hKU : K ⊆ {x | 0 < τ x} := fun x hx => ha.trans_le hx.1
    have hJ' : J' ∈ supportedJets he K := by
      filter_upwards [show ∀ᵐ x ∂frameVolume e, x ∉ {x | a ≤ τ x} → J.1 x = 0 from hJ,
        coeFn_jetSmul he (hθ n) J] with x hx hx' hxK
      rw [hx']
      by_cases ha' : a ≤ τ x
      · have hns : x ∉ tsupport (θ n) := fun hxs => hxK ⟨ha', hθs n hxs⟩
        simp [image_eq_zero_of_notMem_tsupport hns, frameDeriv_eq_zero_of_notMem_tsupport e _ hns]
        rfl
      · simp [hx ha']
        rfl
    refine norm_le_of_value_le (coeFn_boundedLinearization hc) hU.isOpen hK hKU
      (parallelBound_nonneg s N) hN (ae_of_all _ fun x hx => ?_) hJ' ?_
    · have hx' : (0 : ℝ) < τ x := hKU hx
      refine le_trans (le_of_eq ?_)
        (norm_linearizationField_le_of_parallel (hU.isParallelAt x hx') s (hN x hx'))
      simp only [linearizationField, hcs x hx']
    · rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hs), mul_comm]
      exact abs_mul_norm_tripleIncl_le_of_parallel hU hc hcs hK hKU hJ'
  exact le_of_tendsto_of_tendsto' (tendsto_jetSmul hθ hθb hθ1 J).norm
    (((T.continuous.tendsto _).comp (tendsto_jetSmul hθ hθb hθ1 J)).norm.const_mul A) key

/-- **The elliptic estimate on a compact piece** for the operator of a bounded configuration. -/
theorem exists_norm_le_of_isCompact (he : IsLocalFrameOn I E ∞ e univ)
    {c : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J ∈ supportedJets he K,
      ‖J‖ ≤ C * (‖boundedLinearization he u c hc J‖ + ‖tripleIncl he J‖) := by
  set C₁ := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  have hC₁ : 0 ≤ C₁ := ContinuousLinearMap.opNorm_nonneg _
  have hjet : ∀ J : ↥(frameSobolevJets V₈ he), _ := norm_jet_le
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hsf : Continuous fun x => ∑ i, ∑ j, ∑ k, |structureFunction he i j k x| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => (contMDiff_structureFunction he i j k).continuous.abs
  obtain ⟨N, hN⟩ := (hL.image hsf).bddAbove
  set C₃ := √(principalConstant N)
  have hC₃ : 0 ≤ C₃ := Real.sqrt_nonneg _
  have hest : ∀ (U K : Set M), IsOpen U → IsCompact K → K ⊆ U →
      (∀ x ∈ U, ∀ i j k, |structureFunction he i j k x| ≤ N) →
      ∀ J ∈ supportedJets he K, ∀ i,
        ‖jetDeriv he i J‖ ≤ 2 * ‖jetPrincipal he J‖ + C₃ * ‖tripleIncl he J‖ :=
    fun U K hU hK hKU hN J hJ i => norm_jetDeriv_le hU hK hKU hN hJ i
  set Z := fieldMulL (frameVolume e) (linearizationField he u c) hc
  set S : TripleSpace →L[ℝ] V₈ := (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set C₂ := ‖Z‖ * ‖S‖
  set A := C₁ * (7 + 6 * C₂ + 3 * C₃)
  refine ⟨A, by positivity, fun J hJ => ?_⟩
  have hval : jetValue he V₈ J = S.compLp (tripleIncl he J) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_jetValue he J, S.coeFn_compLp (tripleIncl he J), coeFn_tripleIncl he J]
      with x h1 h2 h3
    rw [h1, h2, h3]
    simp [S]
  have hP : ‖jetPrincipal he J‖ ≤
      ‖boundedLinearization he u c hc J‖ + C₂ * ‖tripleIncl he J‖ := by
    have h : jetPrincipal he J = boundedLinearization he u c hc J - Z (jetValue he V₈ J) :=
      (eq_sub_iff_add_eq.2 rfl)
    rw [h]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [hval]
    exact (Z.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (S.norm_compLp_le _)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hD : ∀ i, ‖jetDeriv he i J‖ ≤ (2 + 2 * C₂ + C₃) *
      (‖boundedLinearization he u c hc J‖ + ‖tripleIncl he J‖) := fun i => by
    have := hest (interior L) K isOpen_interior hK hKL (fun x hx i j k => by
      refine le_trans ?_ (hN (mem_image_of_mem _ (interior_subset hx)))
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun k => |structureFunction he i j k x|)
        (fun k _ => by positivity) (Finset.mem_univ k)) J hJ i
    nlinarith [norm_nonneg (boundedLinearization he u c hc J), norm_nonneg (tripleIncl he J),
      mul_nonneg hC₃ (norm_nonneg (boundedLinearization he u c hc J)),
      mul_nonneg (show 0 ≤ C₂ by positivity) (norm_nonneg (boundedLinearization he u c hc J))]
  refine (hjet J).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  have hsum : ∑ i, ‖jetDeriv he i J‖ ≤ 3 * ((2 + 2 * C₂ + C₃) *
      (‖boundedLinearization he u c hc J‖ + ‖tripleIncl he J‖)) :=
    (Finset.sum_le_sum fun i _ => hD i).trans_eq (by simp)
  nlinarith [norm_nonneg (boundedLinearization he u c hc J), norm_nonneg (tripleIncl he J)]

end SeibergWitten.Cylinder
