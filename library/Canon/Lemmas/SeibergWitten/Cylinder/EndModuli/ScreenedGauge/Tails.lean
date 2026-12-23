/-
Tails of screened gauge phases and compactness of values of bounded jets with small tails.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection

/-!
# Tails along an end

Let the gauge direction `P k` be opposite to the projection of a square integrable triple `b` on
the gauge directions.  Tested with `θ² k` this gives `‖P (θ k)‖ ≤ ‖θ b‖ + ‖2 k dθ‖`, so that
for a slowly varying cut-off of the end the tails of `P k` are as small as those of `b`.  Bounded
jets whose values have uniformly small tails have a subsequence with values converging in `L²`.

## Main results

* `SeibergWitten.Cylinder.IsCylindricalEnd.exists_tailCutoff`: slowly varying cut-offs of the end.
* `SeibergWitten.Cylinder.norm_gaugeImage_jetSmul_le`: the tail estimate.
* `SeibergWitten.Cylinder.exists_subseq_tendsto_tripleIncl`: compactness of the values.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇}

variable [T2Space M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **Slowly varying cut-offs of the end**: they vanish where `τ ≤ n`, are one outside a compact
set and have derivatives `O (1 / (n + 1))`. -/
theorem IsCylindricalEnd.exists_tailCutoff (h : IsCylindricalEnd he u τ) :
    ∃ (θ : ℕ → M → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℕ, IsBoundedCutoff e (θ n) ∧
      HasCompactSupport (fun x => 1 - θ n x) ∧
      ∀ x, |θ n x| ≤ 1 ∧ (τ x ≤ n → θ n x = 0) ∧
        ∀ i, |frameDeriv e i (θ n) x| ≤ C / (n + 1) := by
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hψ0 : ∀ t, t ≤ 1 → ψ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 : ∀ t, 2 ≤ t → ψ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  have hone : ∀ t, |ψ t| ≤ 1 := fun t => abs_le.2
    ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  have hd0 : ∀ t ∉ Icc (1 : ℝ) 2, deriv ψ t = 0 := fun t ht => by
    rcases lt_or_ge t 1 with h1 | h1
    · exact (show ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
        filter_upwards [Iio_mem_nhds h1] with s hs using hψ0 s hs.le).deriv_eq.trans
          (deriv_const _ _)
    · have h2 : 2 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
      exact (show ψ =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
        filter_upwards [Ioi_mem_nhds h2] with s hs using hψ1 s hs.le).deriv_eq.trans
          (deriv_const _ _)
  obtain ⟨D, hD⟩ := (hψ.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc hd0)
  obtain ⟨B, hB⟩ := h.exists_bound_frameDeriv
  refine ⟨fun n x => ψ ((n + 1 : ℝ)⁻¹ * τ x), max (D * B) 0, le_max_right _ _,
    fun n => ⟨?_, ?_, fun x => ⟨hone _, fun hx => hψ0 _ ?_, fun i => ?_⟩⟩⟩
  · refine isBoundedCutoff_comp h.contMDiff hB
      (hψ.comp (contDiff_const.mul contDiff_id)) (C := max 1 D) fun t => ⟨(hone _).trans
        (le_max_left _ _), ?_⟩
    show |deriv (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) t| ≤ _
    rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    refine ((mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (by linarith [n.cast_nonneg (α := ℝ)]))).trans ?_).trans (le_max_right _ _)
    exact (Real.norm_eq_abs _).symm.trans_le (hD _)
  · refine HasCompactSupport.intro (h.isCompact_le (2 * (n + 1 : ℝ))) fun x hx => ?_
    show 1 - ψ ((n + 1 : ℝ)⁻¹ * τ x) = 0
    rw [hψ1 _ ?_, sub_self]
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith [not_le.1 (show ¬ τ x ≤ 2 * (n + 1 : ℝ) from hx)]
  · rw [inv_mul_le_iff₀ (by positivity), mul_one]
    linarith
  · have hψn : ContDiff ℝ ∞ fun t => ψ ((n + 1 : ℝ)⁻¹ * t) :=
      hψ.comp (contDiff_const.mul contDiff_id)
    have hψ' : DifferentiableAt ℝ (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) (τ x) :=
      (hψn.differentiable (by simp)) _
    have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hψ'.hasFDerivAt).comp x
      (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
    have h2 : frameDeriv e i (fun y => ψ ((n + 1 : ℝ)⁻¹ * τ y)) x =
        fderiv ℝ (fun t => ψ ((n + 1 : ℝ)⁻¹ * t)) (τ x) (frameDeriv e i τ x) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1
    rw [h2, fderiv_eq_smul_deriv, deriv_comp_mul_left, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity), div_eq_inv_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    exact (mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hD _)) (hB x i) (abs_nonneg _)
      ((norm_nonneg _).trans (hD 0))).trans (le_max_left _ _)

/-- The value of a product with a cut-off is the product of the value. -/
theorem tripleIncl_jetSmul_eq_fieldMulL {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (J : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he (jetSmul he hθ J) =
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) (tripleIncl he J) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he (jetSmul he hθ J), coeFn_jetSmul he hθ J,
    coeFn_tripleIncl he J,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (tripleIncl he J)]
    with x h1 h2 h3 h4
  rw [h1, h2, h4, h3]
  exact map_smul tripleEquiv _ _

omit [T2Space M] [BoundarylessManifold I M] in
/-- Multiplication by a function is symmetric. -/
theorem inner_fieldMulL_scalarField {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (f g : Lp TripleSpace 2 (frameVolume e)) :
    ⟪f, fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) g⟫ =
      ⟪fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) f,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) g] with x h1 h2
  rw [h1, h2]
  show ⟪f x, θ x • g x⟫ = ⟪θ x • f x, g x⟫
  rw [real_inner_smul_left, real_inner_smul_right]

variable (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

/-- The gauge direction of a product with a cut-off. -/
private theorem coeFn_gaugeImage_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (k : ↥(frameSobolevJets ℝ he)) :
    gaugeImage he u c hc (jetSmul he hθ k) =ᵐ[frameVolume e] fun x =>
      θ x • gaugeImage he u c hc k x +
        (2 * (k.1 x).1) • tripleEquiv ((0, fun i => frameDeriv e i θ x, 0) : V₈) := by
  filter_upwards [coeFn_gaugeImage hc (jetSmul he hθ k), coeFn_gaugeImage hc k,
    coeFn_jetSmul he hθ k] with x h1 h2 h3
  rw [h1, h2, h3, ← map_smul, ← map_smul, ← map_add]
  congr 1
  refine Prod.ext (by simp [mul_smul]) (Prod.ext (funext fun i => ?_) (by simp))
  simp
  ring

/-- **The tail estimate**: where `P k` is opposite to the projection of `b` on the gauge
directions, `P (θ k)` and `θ P k` are bounded by `θ b` and `k dθ`. -/
theorem norm_gaugeImage_jetSmul_le {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) {δ : ℝ}
    (hδ : ∀ x i, |frameDeriv e i θ x| ≤ δ) {k : ↥(frameSobolevJets ℝ he)}
    {b : Lp TripleSpace 2 (frameVolume e)}
    (horth : ∀ z, ⟪gaugeImage he u c hc k, gaugeImage he u c hc z⟫ =
      -⟪b, gaugeImage he u c hc z⟫) :
    ‖gaugeImage he u c hc (jetSmul he hθ k)‖ ≤
      ‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) b‖ +
        2 * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * δ * ‖k‖ ∧
    ‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (gaugeImage he u c hc k)‖ ≤
      ‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) b‖ +
        2 * (2 * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * δ * ‖k‖) := by
  set P := gaugeImage he u c hc
  set Θ := fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
  set X := P (jetSmul he hθ k)
  set a := X - Θ (P k) with ha
  set R := 2 * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * δ * ‖k‖
  have haf : a =ᵐ[frameVolume e]
      fun x => (2 * (k.1 x).1) • tripleEquiv ((0, fun i => frameDeriv e i θ x, 0) : V₈) := by
    filter_upwards [Lp.coeFn_sub X (Θ (P k)), coeFn_gaugeImage_jetSmul hc hθ k,
      coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (P k)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    exact add_sub_cancel_left _ _
  have haR : ‖a‖ ≤ R := by
    show ‖a‖ ≤ 2 * ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * δ * ‖k.1‖
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [haf] with x hx
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x 0)
    have h1 : ‖((0, fun i => frameDeriv e i θ x, 0) : V₈)‖ ≤ δ := norm_prod_le_iff.2
      ⟨by simpa using hδ0, norm_prod_le_iff.2
        ⟨(pi_norm_le_iff_of_nonneg hδ0).2 fun i => hδ x i, by simpa using hδ0⟩⟩
    rw [hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    calc 2 * |(k.1 x).1| * ‖tripleEquiv ((0, fun i => frameDeriv e i θ x, 0) : V₈)‖
        ≤ 2 * ‖k.1 x‖ * (‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)) zero_le_two)
            (((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hPz : P (jetSmul he hθ (jetSmul he hθ k)) = Θ (X + a) := Lp.ext (by
    filter_upwards [coeFn_gaugeImage_jetSmul hc hθ (jetSmul he hθ k), coeFn_jetSmul he hθ k,
      coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (X + a), Lp.coeFn_add X a, haf]
      with x h1 h2 h3 h4 h5
    rw [h1, h3, h4, Pi.add_apply, h5, h2]
    show θ x • X x + (2 * (θ x • (k.1 x).1)) • _ = θ x • (X x + _)
    rw [smul_add, smul_smul, smul_eq_mul]
    ring_nf)
  have hkey : ‖X‖ ^ 2 - ‖a‖ ^ 2 = -⟪Θ b, X + a⟫ := by
    have h := horth (jetSmul he hθ (jetSmul he hθ k))
    rw [hPz, inner_fieldMulL_scalarField hθ, inner_fieldMulL_scalarField hθ,
      show Θ (P k) = X - a from (sub_sub_cancel _ _).symm] at h
    have hpq : ∀ p q : Lp TripleSpace 2 (frameVolume e),
        ⟪p - q, p + q⟫ = ‖p‖ ^ 2 - ‖q‖ ^ 2 := fun p q => by
      rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm q p]
      ring
    rw [← h, hpq]
  have hX : ‖X‖ ≤ ‖Θ b‖ + ‖a‖ := by
    by_contra hlt
    have h1 : -⟪Θ b, X + a⟫ ≤ ‖Θ b‖ * (‖X‖ + ‖a‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)))
    nlinarith [norm_nonneg (Θ b), norm_nonneg a, norm_nonneg X]
  refine ⟨hX.trans (add_le_add le_rfl haR), ?_⟩
  calc ‖Θ (P k)‖ = ‖X - a‖ := by rw [ha, sub_sub_cancel]
    _ ≤ ‖X‖ + ‖a‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- **Compactness of the values**: bounded jets whose values have uniformly small tails have a
subsequence whose values converge. -/
theorem exists_subseq_tendsto_tripleIncl [SigmaCompactSpace M] {θ : ℕ → M → ℝ}
    (hθ : ∀ n, IsBoundedCutoff e (θ n)) (hθc : ∀ n, HasCompactSupport fun x => 1 - θ n x)
    {J : ℕ → ↥(frameSobolevJets V₈ he)} {R : ℝ} (hJ : ∀ k, ‖J k‖ ≤ R) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (htail : ∀ k n, ‖fieldMulL (frameVolume e) (scalarField (θ n))
      (memLp_scalarField (hθ n)) (tripleIncl he (J k))‖ ≤ r n) :
    ∃ (φ : ℕ → ℕ) (G : Lp TripleSpace 2 (frameVolume e)), StrictMono φ ∧
      Tendsto (fun k => tripleIncl he (J (φ k))) atTop (𝓝 G) := by
  have hψ : ∀ n, IsBoundedCutoff e fun x => 1 - θ n x := fun n =>
    isBoundedCutoff_of_hasCompactSupport (he := he) (contMDiff_const.sub (hθ n).contMDiff) (hθc n)
  set Θ := fun n => fieldMulL (frameVolume e) (scalarField fun x => 1 - θ n x)
    (memLp_scalarField (hψ n))
  have hpiece : ∀ n, TotallyBounded (Θ n '' range fun k => tripleIncl he (J k)) := fun n => by
    obtain ⟨K, hK, hsub⟩ := (isCompactOperator_tripleIncl_jetSmul (he := he) (hψ n) (hθc n)
      ).image_closedBall_subset_compact R
    refine hK.totallyBounded.subset (Subset.trans ?_ hsub)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨J k, mem_closedBall_zero_iff.2 (hJ k), tripleIncl_jetSmul_eq_fieldMulL (hψ n) _⟩
  have htb := LongNeck.totallyBounded_of_pieces Θ
    (fun _ => ContinuousLinearMap.id ℝ (Lp TripleSpace 2 (frameVolume e))) hpiece hr
    fun f hf n => by
      obtain ⟨k, rfl⟩ := hf
      refine (le_of_eq (congrArg norm (Lp.ext ?_))).trans (htail k n)
      filter_upwards [Lp.coeFn_sub (tripleIncl he (J k)) (Θ n (tripleIncl he (J k))),
        coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) (hψ n)) (tripleIncl he (J k)),
        coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) (hθ n)) (tripleIncl he (J k))]
        with x h1 h2 h3
      show (_ - Θ n (tripleIncl he (J k)) : Lp TripleSpace 2 (frameVolume e)) x = _
      rw [h1, Pi.sub_apply, h2, h3]
      show (tripleIncl he (J k) : M → TripleSpace) x -
          (1 - θ n x) • (tripleIncl he (J k) : M → TripleSpace) x =
        θ n x • (tripleIncl he (J k) : M → TripleSpace) x
      rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨G, -, φ, hφ, hlim⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (x := fun k => tripleIncl he (J k)) fun k => subset_closure (mem_range_self k)
  exact ⟨φ, G, hφ, hlim⟩

end SeibergWitten.Cylinder

end
