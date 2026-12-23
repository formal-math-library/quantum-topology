/-
The value at the centre of a ball, for systems of Dirac type in dimension three.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Sup

/-!
# The local estimate

In dimension three let `D V = ∑ i, σ i (∂ i V)` with constant skew `σ i` which satisfy the relations
of Clifford. If `‖D V‖ ≤ K / l * ‖V‖ + G` on the ball of radius `l` about `p`, then the value `V p`
is bounded by the mean of `‖V‖ ^ 2` over this ball and by `l * G`. With one more direction, in which
`V` is constant, this is the bound of `PropertyP.Interior.Sup` in dimension four.

## Main result

* `SeibergWitten.ZeroLine.exists_norm_le_sqrt_integral`.
-/

open MeasureTheory Metric Module FurtherProofs.PropertyP Set
open scoped NNReal Pointwise RealInnerProductSpace

noncomputable section

namespace SeibergWitten.ZeroLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {σ : Fin 3 → P →L[ℝ] P}

/-- With the identity as the coefficient of one more direction the system is of Dirac type. -/
theorem isDiracSymbol_cons (hσ : ∀ i a b, ⟪σ i a, b⟫ = -⟪a, σ i b⟫)
    (hσ' : ∀ i j a, σ i (σ j a) + σ j (σ i a) = if i = j then -(2 : ℝ) • a else 0) :
    IsDiracSymbol (Fin.cons (ContinuousLinearMap.id ℝ P) σ : Fin 4 → P →L[ℝ] P) where
  inner_add_inner i j p q := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [two_mul]
    · simp [hσ, (Fin.succ_ne_zero j).symm]
    · simp [hσ]
    · simp only [Fin.cons_succ, hσ, Fin.succ_inj]
      rw [← neg_add, ← inner_add_right, hσ']
      split_ifs <;> simp [real_inner_smul_right]
  surjective i := by
    refine Fin.cases Function.surjective_id (fun i a => ⟨-σ i a, ?_⟩) i
    have h1 := hσ' i i a
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h1
    rw [Fin.cons_succ, map_neg, smul_right_injective _ (two_ne_zero' ℝ) h1, neg_neg]

/-- The integral over the ball in dimension four of a function of three coordinates. -/
theorem exists_setIntegral_comp_le (b : Basis (Fin 3) ℝ E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y : EuclideanSpace ℝ (Fin 4), ‖∑ i : Fin 3, y i.succ • b i‖ ≤ M * ‖y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, f (∑ i : Fin 3, y i.succ • b i) ≤
        C * ∫ x in closedBall 0 M, f x ∂μ := by
  have := Module.Finite.of_basis b
  have := FiniteDimensional.proper ℝ E
  let c : Basis (Fin 4) ℝ (ℝ × E) :=
    ((Basis.singleton (Fin 1) ℝ).prod b).reindex (finSumFinEquiv (m := 1) (n := 3))
  have hc0 : c 0 = (1, 0) := by
    have h1 : (finSumFinEquiv (m := 1) (n := 3)).symm 0 = .inl 0 := rfl
    simp [c, h1]
  have hc1 (i : Fin 3) : c i.succ = (0, b i) := by
    have h1 : (finSumFinEquiv (m := 1) (n := 3)).symm i.succ = .inr i := by
      fin_cases i <;> rfl
    simp [c, h1]
  let T : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × E :=
    ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans c.equivFun.symm).toContinuousLinearEquiv
  let e : EuclideanSpace ℝ (Fin 4) ≃ᵐ ℝ × E := T.toHomeomorph.toMeasurableEquiv
  have he (y : EuclideanSpace ℝ (Fin 4)) : e y = (y 0, ∑ i : Fin 3, y i.succ • b i) := by
    change c.equivFun.symm y.ofLp = _
    rw [c.equivFun_symm_apply, Fin.sum_univ_succ, hc0]
    refine Prod.ext ?_ ?_ <;> simp [hc1, Prod.fst_sum, Prod.snd_sum]
  have h1 : (volume.map e).IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  have h2 := Measure.isAddLeftInvariant_eq_smul (volume.map e) ((volume : Measure ℝ).prod μ)
  set C : ℝ≥0 := Measure.addHaarScalarFactor (volume.map e) ((volume : Measure ℝ).prod μ)
  refine ⟨C * 2, by positivity, fun f hf hf0 => ?_⟩
  have h3 : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ e ⁻¹' (Icc (-1) 1 ×ˢ closedBall 0 M) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_preimage, he]
    exact ⟨abs_le.1 ((PiLp.norm_apply_le y 0).trans hy.le), mem_closedBall_zero_iff.2
      ((hM y).trans (mul_le_of_le_one_right hM0 hy.le))⟩
  have h4 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 4) => f (∑ i : Fin 3, y i.succ • b i))
      (e ⁻¹' (Icc (-1) 1 ×ˢ closedBall 0 M)) := by
    have h5 : IsCompact (T ⁻¹' (Icc (-1) 1 ×ˢ closedBall 0 M)) :=
      T.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod (isCompact_closedBall _ _))
    refine ContinuousOn.integrableOn_compact h5 (Continuous.continuousOn ?_)
    fun_prop
  refine (setIntegral_mono_set h4 (ae_of_all _ fun y => hf0 _) (LE.le.eventuallyLE h3)).trans_eq ?_
  have h5 := setIntegral_map_equiv (μ := volume) e (fun q : ℝ × E => f q.2)
    (Icc (-1) 1 ×ˢ closedBall 0 M)
  have h6 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := μ) (fun _ => (1 : ℝ)) f
    (Icc (-1) 1) (closedBall 0 M)
  simp only [he] at h5
  simp only [one_mul] at h6
  rw [← h5, h2, Measure.restrict_smul, integral_smul_nnreal_measure, h6, setIntegral_const,
    Measure.real, Real.volume_Icc]
  norm_num
  rw [NNReal.smul_def, smul_eq_mul, mul_assoc]

/-- The integral over a ball, in the coordinates in which it is about the origin. -/
theorem setIntegral_closedBall_comp (b : Basis (Fin 3) ℝ E) (f : E → ℝ) (p : E) {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M) :
    ∫ x in closedBall 0 M, f (p + s • x) ∂μ = (s ^ 3)⁻¹ * ∫ x in closedBall p (s * M), f x ∂μ := by
  have := Module.Finite.of_basis b
  have h1 := Measure.setIntegral_comp_smul_of_pos μ (fun x => f (p + x)) (closedBall 0 M) hs
  have h2 := (measurePreserving_add_left μ p).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft p).measurableEmbedding f (closedBall p (s * M))
  have h3 : s • closedBall (0 : E) M = (p + ·) ⁻¹' closedBall p (s * M) := by
    rw [_root_.smul_closedBall _ _ hM, smul_zero, Real.norm_of_nonneg hs.le]
    ext x
    simp
  rw [h1, finrank_eq_card_basis b, h3, h2, Fintype.card_fin, smul_eq_mul]

/-- **The local estimate** for a system of Dirac type in dimension three. -/
theorem exists_norm_le_sqrt_integral [FiniteDimensional ℝ P] (b : Basis (Fin 3) ℝ E)
    (hσ : ∀ i a b, ⟪σ i a, b⟫ = -⟪a, σ i b⟫)
    (hσ' : ∀ i j a, σ i (σ j a) + σ j (σ i a) = if i = j then -(2 : ℝ) • a else 0) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : E → P, ContDiff ℝ 1 V → ∀ (p : E) (l G : ℝ), 0 < l → 0 ≤ G →
      (∀ x ∈ closedBall p l, ‖∑ i, σ i (fderiv ℝ V x (b i))‖ ≤ K / l * ‖V x‖ + G) →
        ‖V p‖ ≤ C * (l ^ (-3 / 2 : ℝ) * √(∫ x in closedBall p l, ‖V x‖ ^ 2 ∂μ) + l * G) := by
  have := Module.Finite.of_basis b
  let Φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun y => ∑ i : Fin 3, y i.succ • b i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [mul_smul, Finset.smul_sum] }
  have hΦ (y : EuclideanSpace ℝ (Fin 4)) : Φ y = ∑ i : Fin 3, y i.succ • b i := rfl
  have hΦ0 : Φ (EuclideanSpace.single 0 1) = 0 := by
    simp [hΦ]
  have hΦ1 (i : Fin 3) : Φ (EuclideanSpace.single i.succ 1) = b i := by
    simp [hΦ]
  set M : ℝ := max ‖Φ‖ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM (y : EuclideanSpace ℝ (Fin 4)) : ‖Φ y‖ ≤ M * ‖y‖ :=
    Φ.le_of_opNorm_le (le_max_left _ _) y
  obtain ⟨C₁, hC₁, h₁⟩ := (isDiracSymbol_cons hσ hσ').exists_norm_le_integral one_pos le_rfl 0
    one_pos le_rfl (abs_nonneg K)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_setIntegral_comp_le (μ := μ) b (by linarith) hM
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  refine ⟨C₁ * (1 + √(ω * (C₂ * M ^ 3))), by positivity, fun V hV p l G hl hG h => ?_⟩
  have hs : 0 < l / M := by positivity
  have hlM : l / M * M = l := div_mul_cancel₀ l (by linarith)
  set v : EuclideanSpace ℝ (Fin 4) → P := fun y => V (p + (l / M) • Φ y)
  have hv : ContDiff ℝ 1 v := hV.comp (contDiff_const.add (contDiff_const.smul Φ.contDiff))
  have hd (y w : EuclideanSpace ℝ (Fin 4)) :
      fderiv ℝ v y w = (l / M) • fderiv ℝ V (p + (l / M) • Φ y) (Φ w) := by
    have h3 : HasFDerivAt v _ y := (hV.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((Φ.hasFDerivAt.const_smul (l / M)).const_add p)
    rw [h3.fderiv]
    simp
  have hX : IsFieldBound 1 0 (fun j _ => EuclideanSpace.single j 1)
      (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have h3 (y : EuclideanSpace ℝ (Fin 4)) : ∑ j, y j • EuclideanSpace.single j (1 : ℝ) = y := by
      ext i
      simp [Pi.single_apply]
    refine ⟨fun j => contDiff_const, fun j x _ => by simp, fun x _ y => ?_, fun x _ y => ?_⟩ <;>
      rw [h3] <;> simp
  have h3 := h₁ (fun j _ => EuclideanSpace.single j 1) v 0 hX hv (l * G) (by positivity)
    (fun y hy => ?_) 0 (by simp)
  · set J : ℝ := ∫ x in closedBall p l, ‖V x‖ ^ 2 ∂μ
    have h4 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖v y‖ ≤
        √(ω * (C₂ * M ^ 3)) * (l ^ (-3 / 2 : ℝ) * √J) := by
      have h5 {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 1) :=
        (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
          ball_subset_closedBall
      have h6 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (ball 0 1)) (h := fun _ => 1)
        (f := fun y => ‖v y‖) (fun _ => zero_le_one) (h5 continuous_const)
        (h5 (by have := hv.continuous; fun_prop)) (h5 (by have := hv.continuous; fun_prop))
      have h7 := h₂ (fun x => ‖V (p + (l / M) • x)‖ ^ 2) (by have := hV.continuous; fun_prop)
        fun x => by positivity
      have h8 : (l ^ (-3 / 2 : ℝ)) ^ 2 = (l ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_natCast, ← Real.rpow_neg hl.le]
        norm_num
      rw [setIntegral_closedBall_comp b (fun x => ‖V x‖ ^ 2) p hs (by linarith), hlM, div_pow,
        inv_div] at h7
      simp only [one_mul, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h6
      refine (sq_le_sq₀ (integral_nonneg fun y => norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (integral_nonneg fun x => by positivity), h8]
      refine h6.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_)
      ring
    have h5 : v 0 = V p := by simp [v]
    rw [← h5]
    refine h3.trans ?_
    have h6 : 0 ≤ l ^ (-3 / 2 : ℝ) * √J := by positivity
    have h7 : 0 ≤ √(ω * (C₂ * M ^ 3)) * (l * G) := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    linarith
  · have h4 : p + (l / M) • Φ y ∈ closedBall p l := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      have h5 := (hM y).trans (mul_le_of_le_one_right (by linarith) (mem_ball_zero_iff.1 hy).le)
      exact (mul_le_mul_of_nonneg_left h5 hs.le).trans_eq hlM
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hd, hΦ0, hΦ1, map_zero, smul_zero, map_smul, zero_add,
      ← Finset.smul_sum]
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    have h5 : l / M ≤ l := div_le_self hl.le hM1
    have h6 : l / M * (K / l) ≤ |K| := by
      rw [div_mul_div_comm, mul_comm M, mul_div_mul_left _ _ hl.ne']
      exact (le_abs_self _).trans_eq (abs_div K M) |>.trans
        (div_le_self (abs_nonneg K) (hM1.trans (le_abs_self M)))
    refine (mul_le_mul_of_nonneg_left (h _ h4) hs.le).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h5 hG)

end SeibergWitten.ZeroLine
