/-
The parts of the extended Hessian along the zero modes of a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.LineMode

/-!
# Parts along zero modes

Near a vortex along a closed orbit the extended Hessian of a multiple `s m` of a zero mode has the
part `r ∫ ⟨m', {s m, B}⟩` along another zero mode `m'`, up to small terms, if the vortex has the
second part `r B`.

## Main results

* `SeibergWitten.VortexLine.IsDecaying.integral_inner_adjointLinearised`: zero modes are orthogonal
  to the image of the formal adjoint.
* `SeibergWitten.VortexLine.IsLineMode.exists_norm_loopPart_le`: the estimate for these parts.
-/

open Complex MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open EmbeddedContact.Ends (loops loopDeriv)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

/-- The integral of a derivative vanishes. -/
private theorem integral_fderiv_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℝ f) (h : Integrable f)
    (h' : Integrable (fderiv ℝ f)) (v : ℂ) : ∫ z, fderiv ℝ f z v = 0 := by
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp)
    (by simpa using h'.apply_continuousLinearMap v) (by simpa using h)
    (fun _ _ => differentiableAt_const _) fun x _ => hf x
  simpa using h1

private theorem integral_wirtinger_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℝ f) (h : Integrable f)
    (h' : Integrable (fderiv ℝ f)) : ∫ z, wirtinger f z = 0 ∧ ∫ z, wirtingerBar f z = 0 ∧
      Integrable (wirtinger f) ∧ Integrable (wirtingerBar f) := by
  have h1 := h'.apply_continuousLinearMap 1
  have h2 := (h'.apply_continuousLinearMap I).const_mul I
  refine ⟨?_, ?_, (h1.sub h2).div_const 2, (h1.add h2).div_const 2⟩
  · simp only [wirtinger]
    rw [integral_div, integral_sub h1 h2, integral_const_mul, integral_fderiv_eq_zero hf h h',
      integral_fderiv_eq_zero hf h h', mul_zero, sub_zero, zero_div]
  · simp only [wirtingerBar]
    rw [integral_div, integral_add h1 h2, integral_const_mul, integral_fderiv_eq_zero hf h h',
      integral_fderiv_eq_zero hf h h', mul_zero, add_zero, zero_div]

/-- Zero modes are orthogonal to the image of the formal adjoint. -/
theorem IsDecaying.integral_inner_adjointLinearised {κ C : ℝ} {q α : ℂ → ℂ}
    {x y : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsDecaying fun _ => x)
    (h0 : ∀ z, linearised κ q α x z = 0) (hy : ContDiff ℝ ∞ y) (h1 : ∀ z, ‖y z‖ ≤ C)
    (h2 : ∀ z, ‖fderiv ℝ y z‖ ≤ C) : ∫ z, inner ℂ (x z) (adjointLinearised κ q α y z) = 0 := by
  obtain ⟨c, K, hc, hK, h3⟩ := (isDecaying_iff.1 hx).exists_norm_le_exp
  have hx' : ContDiff ℝ ∞ x := hx.1.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have hC : 0 ≤ C := (norm_nonneg _).trans (h1 0)
  have hi := AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc
  have h (i : Fin 2) : ContDiff ℝ ∞ fun z => conj (x z i : ℂ) * y z i :=
    (conjCLE.contDiff.comp (contDiff_apply hx' i)).mul (contDiff_apply hy i)
  have h4 (z : ℂ) : ‖fderiv ℝ x z‖ ≤ K * Real.exp (-c * ‖z‖) := by
    have e1 : HasFDerivAt (x ∘ Prod.snd) _ ((0 : ℝ), z) :=
      (hx'.differentiable (by simp) z).hasFDerivAt.comp _ hasFDerivAt_snd
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e2 := (fderiv ℝ (fun p : ℝ × ℂ => x p.2) (0, z)).le_of_opNorm_le (h3 (0, z)).2 (0, v)
    rw [show (fun p : ℝ × ℂ => x p.2) = x ∘ Prod.snd from rfl, e1.fderiv] at e2
    simpa [Prod.norm_def] using e2
  have h5 (i : Fin 2) : Integrable fun z => conj (x z i : ℂ) * y z i := by
    refine (hi.const_mul (K * C)).mono' (h i).continuous.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_conj, mul_right_comm]
    exact mul_le_mul ((PiLp.norm_apply_le (x z) i).trans (h3 (0, z)).1)
      ((PiLp.norm_apply_le (y z) i).trans (h1 z)) (norm_nonneg _) (by positivity)
  have h6 (i : Fin 2) : Integrable (fderiv ℝ fun z => conj (x z i : ℂ) * y z i) := by
    refine (hi.const_mul (2 * (K * C))).mono' ((h i).continuous_fderiv
      (by simp)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have e1 := (conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj i :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ)).hasFDerivAt.comp z
        (hx'.differentiable (by simp) z).hasFDerivAt
    have e2 := ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp z (hy.differentiable (by simp) z).hasFDerivAt
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e3 : fderiv ℝ (fun z => conj (x z i : ℂ) * y z i) z v =
        conj (x z i) * (fderiv ℝ y z v) i + y z i * conj ((fderiv ℝ x z v) i) := by
      have := congrArg (fun L => L v) (e1.mul e2).fderiv
      exact this
    have e4 : ‖conj (x z i) * (fderiv ℝ y z v) i‖ ≤ K * Real.exp (-c * ‖z‖) * (C * ‖v‖) := by
      rw [norm_mul, norm_conj]
      exact mul_le_mul ((PiLp.norm_apply_le (x z) i).trans (h3 (0, z)).1) ((PiLp.norm_apply_le _
        i).trans ((fderiv ℝ y z).le_of_opNorm_le (h2 z) v)) (norm_nonneg _) (by positivity)
    have e5 : ‖y z i * conj ((fderiv ℝ x z v) i)‖ ≤ C * (K * Real.exp (-c * ‖z‖) * ‖v‖) := by
      rw [norm_mul, norm_conj]
      exact mul_le_mul ((PiLp.norm_apply_le (y z) i).trans (h1 z)) ((PiLp.norm_apply_le _
        i).trans ((fderiv ℝ x z).le_of_opNorm_le (h4 z) v)) (norm_nonneg _) hC
    rw [e3]
    exact (norm_add_le _ _).trans ((add_le_add e4 e5).trans_eq (by ring))
  have hd (i : Fin 2) := (h i).differentiable (by simp)
  obtain ⟨-, h7, -, h8⟩ := integral_wirtinger_eq_zero (hd 0) (h5 0) (h6 0)
  obtain ⟨h9, -, h10, -⟩ := integral_wirtinger_eq_zero (hd 1) (h5 1) (h6 1)
  have h11 (z : ℂ) : inner ℂ (x z) (adjointLinearised κ q α y z) =
      -(2 * wirtingerBar (fun w => conj (x w 0) * y w 0) z +
        2 * wirtinger (fun w => conj (x w 1) * y w 1) z) := by
    have := inner_linearised κ q α (hx'.differentiable (by simp) z) (hy.differentiable (by simp) z)
    rw [h0, inner_zero_left] at this
    linear_combination -this
  simp only [h11]
  rw [integral_neg, integral_add (h8.const_mul 2) (h10.const_mul 2), integral_const_mul,
    integral_const_mul, h7, h9, mul_zero, add_zero, neg_zero]


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {κ C : ℝ}
  {q α : ℂ → ℂ} {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {m m' B : ℂ → EuclideanSpace ℂ (Fin 2)}
  {a : ℝ → ℂ →L[ℝ] ℂ} {N : ℝ × ℂ → ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2)}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- Powers of the cut-off function in small lengths. -/
theorem LinearTube.abs_one_sub_cutoff_pow_le (T : LinearTube e) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ)
    (n : ℕ) : |1 - T.cutoff (z / ρ) ^ n| ≤ 3 / T.radius / ρ * ‖z‖ := by
  have hr := T.radius_pos
  have hz : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  rcases le_or_gt ‖z / (ρ : ℂ)‖ (T.radius / 3) with h | h
  · rw [T.cutoff_eq_one h, one_pow, sub_self, abs_zero]
    positivity
  · have h1 := T.cutoff_mem_Icc (z / ρ)
    have h2 : |1 - T.cutoff (z / ρ) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ h1.1 h1.2))]
      linarith [pow_nonneg h1.1 n]
    refine h2.trans ?_
    rw [hz] at h
    have h3 : 3 / T.radius / ρ * ‖z‖ = ‖z‖ / ρ / (T.radius / 3) := by field_simp
    rw [h3, le_div_iff₀ (by positivity), one_mul]
    exact h.le

private theorem norm_firstPart_sub_le (V : SpinorPair) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖firstPart V - x‖ ≤ ‖V - firstPair x‖ := by
  have h1 : firstPart (V - firstPair x) = firstPart V - x :=
    (congrArg Prod.fst (map_sub pairEquiv.symm V _)).trans (congrArg (firstPart V - ·)
      (firstPart_firstPair x))
  rw [← h1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_parts_sq (V - firstPair x)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The part of the extended Hessian of a zero mode along another zero mode.** -/
theorem IsLineMode.exists_norm_loopPart_le (h : IsLineMode T κ q α η m a N)
    (hT : T.IsAdapted he u v b) (hα : IsVortex κ q α) (hκ : 0 < κ) (hq : ∃ C, ∀ z, ‖q z‖ ≤ C)
    (hB : ContDiff ℝ ∞ B) (hB' : ∃ C, ∀ z, ‖B z‖ ≤ C) (hm : ContDiff ℝ ∞ m')
    (hm' : IsDecaying fun _ => m') (hm0 : ∀ z, linearised κ q α m' z = 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hC : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ (r : ℝ) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      IsNearVortex T κ q α η B C ρ r w →
      ∀ s s' : loops, (∀ t, (s' : ℝ → ℂ) t =
        I * (T.period⁻¹ • (loopDeriv s : ℝ → ℂ) t - a (T.period * t) ((s : ℝ → ℂ) t))) →
      ∀ t, ‖(T.loopPart ρ he hm (sliceOperator hn isSmoothMap_zero hw
          (T.loopField ρ he h.contDiff s) - T.loopField ρ he h.contDiff s') : ℝ → ℂ) t -
        (T.period * r) • ∫ z, inner ℂ (m' z) (bracketFirst κ ((s : ℝ → ℂ) t • m z) (B z))‖ ≤
          K * (1 + |r|) / ρ * ‖(s : ℝ → ℂ) t‖ := by
  obtain ⟨K₁, c₁, hK₁, hc₁, h1⟩ := h.exists_norm_sub_le (B := B) hT hκ hn hC
  obtain ⟨K₂, c₂, hK₂, hc₂, h2⟩ := h.exists_norm_main_le hκ.le hq hα.norm_le_one hB'
  obtain ⟨c, C₀, hc, hC0, h3⟩ := (isDecaying_iff.1 hm').exists_norm_le_exp
  obtain ⟨c', C', hc', hC', h4⟩ := h.hasDecay.exists_norm_apply_le
  have hr := T.radius_pos
  have hl := T.period_pos
  have hi := AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc
  have hi' := AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) (half_pos hc)
  set J := ∫ z, ‖m' z‖ * Real.exp (-c₁ * ‖z‖) with hJ
  set J' := ∫ z : ℂ, Real.exp (-(c / 2) * ‖z‖) with hJ'
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hJ0' : 0 ≤ J' := integral_nonneg fun _ => by positivity
  have hΨ : Integrable fun z => ‖m' z‖ * Real.exp (-c₁ * ‖z‖) := by
    refine (hi.const_mul C₀).mono' (hm.continuous.norm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have e1 : Real.exp (-c₁ * ‖z‖) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg z])
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) e1).trans (h3 (0, z)).1
  refine ⟨T.period * K₁ * J + T.period * (3 / T.radius) * (C₀ * K₂ * (2 / c)) * J', by positivity,
    fun ρ hρ r w hw hwv s s' hs t => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  set σ := (s : ℝ → ℂ) t with hσ
  set y := fun w => N (T.period * t, w) σ with hy
  have hy1 : ContDiff ℝ ∞ y :=
    (h.hasDecay.contDiff.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hexp (c : ℝ) (hc : 0 < c) (z : ℂ) : Real.exp (-c * ‖z‖) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg z])
  have h5 := hm'.integral_inner_adjointLinearised (C := C' * ‖σ‖) hm0 hy1
    (fun z => (h4 (T.period * t) z σ).2.1.trans (by
      gcongr
      exact mul_le_of_le_one_right hC' (hexp c' hc' z)))
    fun z => (h4 (T.period * t) z σ).2.2.trans (by
      gcongr
      exact mul_le_of_le_one_right hC' (hexp c' hc' z))
  set f := fun z => inner ℂ (m' z) (bracketFirst κ (σ • m z) (B z)) with hf
  set g := fun z => inner ℂ (m' z) (adjointLinearised κ q α y z) with hg
  have hfc : Continuous f := by
    have e1 := contDiff_apply (h.contDiff.const_smul σ)
    have e2 := contDiff_apply hB
    refine hm.continuous.inner (𝕜 := ℂ) (ContDiff.continuous (n := ∞) (𝕜 := ℝ) ?_)
    exact (contDiff_pair ((contDiff_const.mul (conjCLE.contDiff.comp (e1 1))).mul (e2 1))
      (((contDiff_const.mul (conjCLE.contDiff.comp (e1 0))).mul (e2 1)).sub
        ((contDiff_const.mul (e2 0)).mul (e1 1)))).const_smul (√(2 * κ) : ℂ)
  have hgc : Continuous g := hm.continuous.inner (𝕜 := ℂ)
    (contDiff_adjointLinearised hα.contDiff_connection hα.contDiff_section hy1).continuous
  have hb (z : ℂ) {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ ≤ K₂ * Real.exp (-c₂ * ‖z‖) * ‖σ‖) :
      ‖inner ℂ (m' z) x‖ ≤ C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖) := by
    have e1 : ‖x‖ ≤ K₂ * ‖σ‖ := hx.trans (by
      gcongr
      exact mul_le_of_le_one_right hK₂ (hexp c₂ hc₂ z))
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (h3 (0, z)).1 e1 (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hfb (z : ℂ) : ‖f z‖ ≤ C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖) := hb z (h2 (T.period * t) z σ).1
  have hgb (z : ℂ) : ‖g z‖ ≤ C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖) := hb z (h2 (T.period * t) z σ).2
  have hfi : Integrable f := (hi.const_mul _).mono' hfc.aestronglyMeasurable (ae_of_all _ hfb)
  have hgi : Integrable g := (hi.const_mul _).mono' hgc.aestronglyMeasurable (ae_of_all _ hgb)
  set G := fun z : ℂ => T.cutoff (z / ρ) • ((r * T.cutoff (z / ρ)) •
    bracketFirst κ (σ • m z) (B z) - adjointLinearised κ q α y z) with hG
  have h6 (z : ℂ) : inner ℂ (m' z) (T.cutoff (z / ρ) • G z) =
      (r * T.cutoff (z / ρ) ^ 3) • f z - (T.cutoff (z / ρ) ^ 2) • g z := by
    simp only [hG, smul_sub, smul_smul, inner_sub_right, inner_smul_right_eq_smul, hf, hg]
    congr 2 <;> ring
  have hχ : Continuous fun z : ℂ => T.cutoff (z / ρ) :=
    T.contDiff_cutoff.continuous.comp (by fun_prop)
  have h7 : Integrable fun z => inner ℂ (m' z) (T.cutoff (z / ρ) • G z) := by
    simp only [h6]
    refine ((hfi.norm.const_mul |r|).add hgi.norm).mono' (((continuous_const.mul (hχ.pow 3)).smul
      hfc).sub ((hχ.pow 2).smul hgc)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have e1 := T.cutoff_mem_Icc (z / ρ)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg e1.1 3)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg r)
        (pow_le_one₀ e1.1 e1.2)) (norm_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg e1.1 2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ e1.1 e1.2)
  have h8 := T.norm_loopPart_sub_le (hm := hm) ρ hρ0 (V := sliceOperator hn isSmoothMap_zero hw
    (T.loopField ρ he h.contDiff s) - T.loopField ρ he h.contDiff s') (t := t) (c := K₁ * ‖σ‖)
    (by positivity) h7 (fun z => (Real.exp_pos _).le) hΨ fun z hz => by
      have e1 := h1 ρ hρ r w hw hwv s s' hs t z hz
      have e2 : firstPair ((ρ * T.cutoff (z / ρ)) • ((r * T.cutoff (z / ρ)) •
          bracketFirst κ (σ • m z) (B z) - adjointLinearised κ q α y z)) =
          firstPair ((ρ : ℂ) • G z) := by
        simp only [hG, coe_smul, smul_smul]
      rw [e2] at e1
      refine (norm_firstPart_sub_le _ _).trans (e1.trans_eq (by ring))
  have hχ' (n : ℕ) {f : ℂ → ℂ} (hf : Continuous f) (hfi : Integrable f) :
      Integrable fun z : ℂ => (T.cutoff (z / ρ) ^ n) • f z := by
    refine hfi.norm.mono' ((hχ.pow n).smul hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have e1 := T.cutoff_mem_Icc (z / ρ)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg e1.1 n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ e1.1 e1.2)
  have h9 : (T.period • ∫ z, inner ℂ (m' z) (T.cutoff (z / ρ) • G z)) -
      (T.period * r) • ∫ z, f z = T.period •
        ∫ z, ((1 - T.cutoff (z / ρ) ^ 2) • g z - (r * (1 - T.cutoff (z / ρ) ^ 3)) • f z) := by
    have e1 : ∫ z, inner ℂ (m' z) (T.cutoff (z / ρ) • G z) =
        r • (∫ z, (T.cutoff (z / ρ) ^ 3) • f z) - ∫ z, (T.cutoff (z / ρ) ^ 2) • g z := by
      simp only [h6, mul_smul]
      rw [integral_sub ((hχ' 3 hfc hfi).fun_smul r) (hχ' 2 hgc hgi), integral_smul]
    have e2 (z : ℂ) : (1 - T.cutoff (z / ρ) ^ 2) • g z - (r * (1 - T.cutoff (z / ρ) ^ 3)) • f z =
        (g z - (T.cutoff (z / ρ) ^ 2) • g z) - r • (f z - (T.cutoff (z / ρ) ^ 3) • f z) := by
      module
    have e3 : Integrable fun z => g z - (T.cutoff (z / ρ) ^ 2) • g z := hgi.sub (hχ' 2 hgc hgi)
    have e4 : Integrable fun z => f z - (T.cutoff (z / ρ) ^ 3) • f z := hfi.sub (hχ' 3 hfc hfi)
    simp only [e1, e2]
    rw [integral_sub e3 (e4.fun_smul r), integral_sub hgi (hχ' 2 hgc hgi), integral_smul,
      integral_sub hfi (hχ' 3 hfc hfi), h5]
    module
  have h10 : ‖∫ z, ((1 - T.cutoff (z / ρ) ^ 2) • g z - (r * (1 - T.cutoff (z / ρ) ^ 3)) • f z)‖ ≤
      3 / T.radius / ρ * (1 + |r|) * (C₀ * K₂ * ‖σ‖) * (2 / c) * J' := by
    rw [hJ', ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi'.const_mul _) (ae_of_all _ fun z => ?_)
    have e1 : ‖z‖ * Real.exp (-c * ‖z‖) ≤ 2 / c * Real.exp (-(c / 2) * ‖z‖) := by
      have e2 : ‖z‖ ≤ 2 / c * Real.exp (c / 2 * ‖z‖) := by
        have e3 := Real.add_one_le_exp (c / 2 * ‖z‖)
        have e4 : ‖z‖ = 2 / c * (c / 2 * ‖z‖) := by field_simp
        exact e4.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      refine (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have e2 : ‖(1 - T.cutoff (z / ρ) ^ 2) • g z‖ ≤
        3 / T.radius / ρ * ‖z‖ * (C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (T.abs_one_sub_cutoff_pow_le hρ0 z 2) (hgb z) (norm_nonneg _) (by positivity)
    have e3 : ‖(r * (1 - T.cutoff (z / ρ) ^ 3)) • f z‖ ≤
        |r| * (3 / T.radius / ρ * ‖z‖ * (C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖))) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (T.abs_one_sub_cutoff_pow_le hρ0 z 3) (hfb z)
        (norm_nonneg _) (by positivity)) (abs_nonneg r)
    calc _ ≤ (1 + |r|) * (3 / T.radius / ρ * ‖z‖ * (C₀ * K₂ * ‖σ‖ * Real.exp (-c * ‖z‖))) :=
          (norm_sub_le _ _).trans ((add_le_add e2 e3).trans_eq (by ring))
      _ = 3 / T.radius / ρ * (1 + |r|) * (C₀ * K₂ * ‖σ‖) * (‖z‖ * Real.exp (-c * ‖z‖)) := by ring
      _ ≤ 3 / T.radius / ρ * (1 + |r|) * (C₀ * K₂ * ‖σ‖) * (2 / c * Real.exp (-(c / 2) * ‖z‖)) := by
          gcongr
      _ = _ := by ring
  rw [← sub_add_sub_cancel _ (T.period • ∫ z, inner ℂ (m' z) (T.cutoff (z / ρ) • G z))]
  refine (norm_add_le _ _).trans ?_
  erw [h9]
  rw [norm_smul, Real.norm_of_nonneg hl.le]
  refine (add_le_add h8 (mul_le_mul_of_nonneg_left h10 hl.le)).trans ?_
  have h11 : T.period / ρ * (K₁ * ‖σ‖ * J) ≤ T.period / ρ * (K₁ * ‖σ‖ * J) * (1 + |r|) :=
    le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg r])
  refine (add_le_add h11 le_rfl).trans_eq ?_
  field_simp

end SeibergWitten.VortexLine
