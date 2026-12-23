/-
Variations of solutions of the Seiberg-Witten equations, cut into parts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSection

/-!
# Variations in parts

We cut variations of a solution of the Seiberg-Witten equations into parts. The linearised equations
on a part contain the derivatives of the cut-off function. Far from a holomorphic curve variations
of thin vortices are small, in terms of the adjoint equation. So these derivatives hardly matter if
the function changes slowly in the time, and in the space only far from the curve.

## Main results

* `SeibergWitten.VortexSurface.pathMean_sub_smul_le`: all parts but one.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_pathMean_gradient_le`: the derivatives.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of the product of a function of the time and a function of the space. -/
theorem pathDeriv_time_mul {a : ℝ → ℝ} {b : Y → ℝ} (ha : Differentiable ℝ a)
    (hb : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) b) (t : ℝ) (y : Y) :
    pathDeriv e (fun t y => a t * b y) t y (unit 0) = deriv a t * b y ∧ ∀ i : Fin 3,
      pathDeriv e (fun t y => a t * b y) t y (unit i.succ) = a t * frameDeriv e i b y := by
  refine ⟨?_, fun i => ?_⟩
  · rw [pathDeriv_unit_zero]
    exact deriv_mul_const (ha t) _
  · rw [pathDeriv_unit_succ]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ (a t)) (hb y)

/-- The product with a cut-off function. -/
theorem IsTestField.smul_of_tsupport {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω Ω' : Set (ℝ × Y)} {q : ℝ → Y → ℝ} {U : ℝ → Y → W} (hU : IsTestField Ω U)
    (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => q p.1 p.2)
    (hqΩ : tsupport (fun p : ℝ × Y => q p.1 p.2) ⊆ Ω') :
    IsTestField Ω' fun t y => q t y • U t y :=
  ⟨hq.smul hU.1, hU.2.1.smul_left, (tsupport_smul_subset_left _ _).trans hqΩ⟩

/-- The gradient of a function that completes a sum to one. -/
theorem norm_pathGradient_one_sub_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → ℝ}
    (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f i p.1 p.2) (t : ℝ)
    (y : Y) : ‖pathGradient e (fun t y => 1 - ∑ i, f i t y) t y‖ ≤
      ∑ i, ‖pathGradient e (f i) t y‖ := by
  have h1 (x : ι → ℝ) : HasFDerivAt (fun x : ι → ℝ => 1 - ∑ i, x i)
      (-∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x :=
    (HasFDerivAt.fun_sum fun i _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ)
      i).hasFDerivAt).const_sub 1
  have h2 (h : ℍ[ℝ]) : pathDeriv e (fun t y => 1 - ∑ i, f i t y) t y h =
      -∑ i, pathDeriv e (f i) t y h := by
    have h3 := pathDeriv_comp (e := e) (f := fun t y i => f i t y)
      ((contMDiff_pi_space.2 hf).mdifferentiableAt (x := (t, y)) (by simp))
      (h1 _).differentiableAt h
    rw [(h1 _).fderiv, pathDeriv_pi hf] at h3
    simpa using h3
  simp only [pathGradient, h2, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib, norm_neg]
  rw [Finset.sum_comm]
  exact norm_sum_le _ _

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Functions that vanish outside a set and are bounded there. -/
theorem IsTestField.pathMean_le_indicator
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W W' : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] {Ω s : Set (ℝ × Y)}
    {V : ℝ → Y → W} {F : ℝ → Y → W'} (hV : IsTestField Ω V) (hs : MeasurableSet s)
    (h : ∀ p ∈ s, ‖F p.1 p.2‖ ≤ ‖V p.1 p.2‖) (h0 : ∀ p ∉ s, F p.1 p.2 = 0) :
    pathMean e F ≤ pathMean e fun t y => {t | (t, y) ∈ s}.indicator (V · y) t := by
  have h1 (p : ℝ × Y) : ‖{t | (t, p.2) ∈ s}.indicator (V · p.2) p.1‖ ^ 2 =
      s.indicator (fun p => ‖V p.1 p.2‖ ^ 2) p := by
    by_cases hp : p ∈ s
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (s := {t | (t, p.2) ∈ s}) hp]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (s := {t | (t, p.2) ∈ s}) hp,
        norm_zero, zero_pow two_ne_zero]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((hV.integrable_norm_sq he).indicator hs).congr (.of_forall fun p => (h1 p).symm))
    (.of_forall fun p => ?_))
  simp only [h1]
  by_cases hp : p ∈ s
  · rw [Set.indicator_of_mem hp]
    exact pow_le_pow_left₀ (norm_nonneg _) (h p hp) 2
  · rw [Set.indicator_of_notMem hp, h0 p hp, norm_zero, zero_pow two_ne_zero]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Variations in parts**: if the linearised equations bound all parts but one, then they bound
the difference to this part. -/
theorem pathMean_sub_smul_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {ι : Type*} [Fintype ι]
    {q : ι → ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair} {s K δ G : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hq : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => q j p.1 p.2)
    (hq0 : ∀ j t y, 0 ≤ q j t y) (hq1 : ∀ t y, ∑ j, q j t y ≤ 1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField Set.univ U) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hG : ∀ j, pathMean e (fun t y => ‖pathGradient e (q j) t y‖ • U t y) ≤ G)
    (h : ∀ j, q j = 0 ∨ pathMean e (fun t y => q j t y • U t y) ≤
      K * (pathMean e (pathHessian he u s A φ fun t y => q j t y • U t y) +
        δ * pathMean e fun t y => q j t y • U t y)) :
    pathMean e (fun t y => U t y - (1 - ∑ j, q j t y) • U t y) ≤ Fintype.card ι *
        (K * (pathMean e (fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator
          (pathHessian he u s A φ U · y) t) + G + δ * pathMean e U)) ∧
      pathMean e (fun t y => pathHessian he u s A φ (fun t y => (1 - ∑ j, q j t y) • U t y) t y -
        (1 - ∑ j, q j t y) • pathHessian he u s A φ U t y) ≤ Fintype.card ι * G := by
  have hV := hU.pathHessian (he := he) hu hu0 hA hφ s
  have hUc := hU.isCompactPath
  have hqU (j : ι) : IsCompactPath fun t y => q j t y • U t y :=
    hUc.of_eq_zero ((hq j).continuous.smul hUc.1) fun t y h => by rw [h, smul_zero]
  have hqV (j : ι) : IsCompactPath fun t y => q j t y • pathHessian he u s A φ U t y :=
    hV.isCompactPath.of_eq_zero ((hq j).continuous.smul hV.1.continuous) fun t y h => by
      rw [h, smul_zero]
  have hgU (j : ι) : IsCompactPath fun t y => ‖pathGradient e (q j) t y‖ • U t y :=
    hUc.of_eq_zero ((contMDiff_pathGradient he (hq j)).continuous.norm.smul hUc.1) fun t y h => by
      rw [h, smul_zero]
  have hj1 (j : ι) (t : ℝ) (y : Y) : q j t y ≤ ∑ j, q j t y :=
    Finset.single_le_sum (f := fun j => q j t y) (fun j _ => hq0 j t y) (Finset.mem_univ j)
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => 1 - ∑ j, q j p.1 p.2 :=
    contMDiff_const.sub (contMDiff_finsetSum fun j _ => hq j)
  constructor
  · have h1 : (fun t y => U t y - (1 - ∑ j, q j t y) • U t y) =
        fun t y => ∑ j, q j t y • U t y := by
      funext t y
      rw [sub_smul, one_smul, sub_sub_cancel, Finset.sum_smul]
    have hJ (j : ι) : pathMean e (fun t y => q j t y • pathHessian he u s A φ U t y) ≤
        pathMean e fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator
          (pathHessian he u s A φ U · y) t := by
      refine IsTestField.pathMean_le_indicator he hV (s := {p | 1 - ∑ j, q j p.1 p.2 ≠ 1})
        (hβ.continuous.measurable (measurableSet_singleton 1).compl) (fun p _ => ?_) fun p hp => ?_
      · rw [norm_smul, Real.norm_of_nonneg (hq0 _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((hj1 j _ _).trans (hq1 _ _))
      · have h2 : 1 - ∑ j, q j p.1 p.2 = 1 := not_not.1 hp
        rw [le_antisymm ((hj1 j _ _).trans (by linarith)) (hq0 j p.1 p.2), zero_smul]
    have hJ0 := pathMean_nonneg (e := e) fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator
      (pathHessian he u s A φ U · y) t
    generalize pathMean e (fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator
      (pathHessian he u s A φ U · y) t) = J at *
    rw [h1]
    refine (IsCompactPath.pathMean_sum_le he Finset.univ fun j _ => hqU j).trans
      ((Finset.sum_le_card_nsmul _ _ (K * (J + G + δ * pathMean e U)) fun j _ => ?_).trans_eq
        (by simp [nsmul_eq_mul]))
    have h2 := (pathMean_nonneg _).trans (hG j)
    have h3 := pathMean_nonneg (e := e) U
    rcases h j with h0 | h0
    · have h4 : pathMean e (fun t y => q j t y • U t y) = 0 := by
        simp [pathMean, h0]
      rw [h4]
      positivity
    · refine h0.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hδ))
        hK)
      · refine ((hqV j).norm_le_add he (hgU j) zero_le_one zero_le_one fun t y => ?_).1.trans
          (by linarith [hJ j, hG j])
        rw [pathHessian_smul ((hq j).mdifferentiableAt (by simp))
          (hU.1.mdifferentiableAt (by simp)), one_mul, one_mul, norm_smul ‖_‖, norm_norm,
          ← norm_pathSymbol hs]
        exact norm_add_le _ _
      · refine (hUc.pathMean_le_mul he zero_le_one fun t y => ?_).trans_eq (one_mul _)
        rw [norm_smul, Real.norm_of_nonneg (hq0 _ _ _)]
        exact mul_le_mul_of_nonneg_right ((hj1 j _ _).trans (hq1 _ _)) (norm_nonneg _)
  · have h1 (j : ι) : IsCompactPath fun t y => ‖‖pathGradient e (q j) t y‖ • U t y‖ :=
      (hgU j).of_eq_zero (hgU j).1.norm fun t y h => by rw [h, norm_zero]
    have h2 := IsCompactPath.pathMean_sum_le he Finset.univ fun j _ => h1 j
    refine (((IsCompactPath.sum Finset.univ fun j _ => h1 j).pathMean_le_mul he zero_le_one
      fun t y => ?_).trans_eq (one_mul _)).trans (h2.trans ((Finset.sum_le_card_nsmul _ _ G
        fun j _ => ?_).trans_eq (by simp [nsmul_eq_mul])))
    · rw [pathHessian_smul (hβ.mdifferentiableAt (by simp)) (hU.1.mdifferentiableAt (by simp)),
        add_sub_cancel_left, norm_pathSymbol hs, one_mul]
      refine le_trans ?_ (le_abs_self _)
      simp only [norm_smul, norm_norm, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_pathGradient_one_sub_sum_le hq t y) (norm_nonneg _)
    · refine Eq.trans_le ?_ (hG j)
      simp only [pathMean, norm_norm]

variable [T2Space Y]

omit [T2Space Y] in
/-- The derivatives of a cut-off function that changes slowly in the time. -/
theorem IsTestField.pathMean_gradient_mul_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : ℝ → Y → W} (hU : IsTestField Set.univ U)
    {a : ℝ → ℝ} {b : Y → ℝ} {s : ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (has : ∀ t, |deriv a t| ≤ s) (hb1 : ∀ y, |b y| ≤ 1) :
    pathMean e (fun t y => ‖pathGradient e (fun t y => a t * b y) t y‖ • U t y) ≤
      s * pathMean e U + ∑ i, pathMean e fun t y => (a t * frameDeriv e i b y) • U t y := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (has 0)
  have had := ha.differentiable (by simp)
  have hg (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i b) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hb
  have hUc := hU.isCompactPath
  have hp (i : Fin 3) : IsCompactPath fun t y => (a t * frameDeriv e i b y) • U t y :=
    hUc.of_eq_zero (((ha.continuous.comp continuous_fst).mul
      ((hg i).continuous.comp continuous_snd)).smul hUc.1) fun t y h => by rw [h, smul_zero]
  have hn1 {V : ℝ → Y → W} (hV : IsCompactPath V) : IsCompactPath fun t y => ‖V t y‖ :=
    hV.of_eq_zero hV.1.norm fun t y h => by rw [h, norm_zero]
  have hn2 (V : ℝ → Y → W) : pathMean e (fun t y => ‖V t y‖) = pathMean e V := by
    simp only [pathMean, norm_norm]
  have hsU : IsCompactPath fun t y => s * ‖U t y‖ :=
    (hn1 hUc).of_eq_zero ((hn1 hUc).1.const_mul s) fun t y h => by rw [h, mul_zero]
  have h4 := (hsU.pathMean_add_le he (.sum Finset.univ fun i _ => hn1 (hp i))).trans (add_le_add
    ((hn1 hUc).pathMean_le_mul he hs fun t y => by rw [norm_mul, Real.norm_of_nonneg hs])
    (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => hn1 (hp i)))
  simp only [hn2] at h4
  refine ((IsCompactPath.pathMean_le_mul he (hsU.add (.sum Finset.univ fun i _ => hn1 (hp i)))
    zero_le_one fun t y => ?_).trans_eq (one_mul _)).trans h4
  obtain ⟨d1, d2⟩ := pathDeriv_time_mul (e := e) had (hb.mdifferentiable (by simp)) t y
  rw [one_mul, norm_smul, norm_norm]
  refine le_trans ?_ (le_abs_self _)
  simp only [norm_smul, ← Finset.sum_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_smul, norm_unit, mul_one, Fin.sum_univ_succ (n := 3), d1, d2]
  refine add_le_add ?_ le_rfl
  rw [norm_mul]
  exact (mul_le_mul (has t) (hb1 y) (abs_nonneg _) hs).trans_eq (mul_one s)

/-- The derivatives of a cut-off function that changes slowly in the time, and in the space only
where the normal section is large. -/
theorem IsNormalSection.exists_pathMean_gradient_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {κ c s : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {a : ℝ → ℝ} {b : Y → ℝ} (hf : IsProfile κ f) (hκ : 0 < κ) (hc : 0 < c)
    (hσ : IsNormalSection he u v Ω σ P B) (ha : ContDiff ℝ ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (ha1 : ∀ t, |a t| ≤ 1 ∧ |deriv a t| ≤ s) (hb1 : ∀ y, |b y| ≤ 1)
    (hab : ∀ t y i, a t ≠ 0 → frameDeriv e i b y ≠ 0 → c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y i, a t ≠ 0 → frameDeriv e i b y ≠ 0 →
        ‖A t y - vortexForm he u v f ρ P σ t y‖ ≤ 1 ∧
          ‖φ t y - vortexSpinor κ f ρ σ B t y‖ ≤ 1) → IsTestField Set.univ U →
        pathMean e (fun t y => ‖pathGradient e (fun t y => a t * b y) t y‖ • U t y) ≤
          s * pathMean e U + C / ρ * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have hs : 0 ≤ s := (abs_nonneg _).trans (ha1 0).2
  have had := ha.differentiable (by simp)
  have hg (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i b) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hb
  have h1 (i : Fin 3) : ∃ K : ℝ, ∀ t y, |a t * frameDeriv e i b y| ≤ K ∧
      ∀ k, |pathDeriv e (fun t y => a t * frameDeriv e i b y) t y (unit k)| ≤ K := by
    obtain ⟨K₁, hK₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hg i).continuous.continuousOn
    obtain ⟨K₂, hK₂, h2⟩ := exists_norm_pathDeriv_le he (hg i)
    refine ⟨(1 + s) * |K₁| + K₂, fun t y => ?_⟩
    have h3 : |frameDeriv e i b y| ≤ |K₁| := (hK₁ y trivial).trans (le_abs_self _)
    have h4 := mul_le_mul (ha1 t).1 h3 (abs_nonneg _) zero_le_one
    have h5 := mul_le_mul (ha1 t).2 h3 (abs_nonneg _) hs
    have h6 : 0 ≤ s * |K₁| := by positivity
    obtain ⟨d1, d2⟩ := pathDeriv_time_mul (e := e) had ((hg i).mdifferentiable (by simp)) t y
    refine ⟨by rw [abs_mul]; linarith, fun k => ?_⟩
    cases k using Fin.cases with
    | zero =>
      rw [d1, abs_mul]
      linarith [abs_nonneg K₁]
    | succ k =>
      have h7 := h2 k.succ t y
      rw [pathDeriv_unit_succ] at h7
      have h8 := mul_le_mul (ha1 t).1 h7 (norm_nonneg _) zero_le_one
      rw [d2, abs_mul]
      rw [Real.norm_eq_abs] at h8
      linarith [abs_nonneg K₁]
  choose K hK using h1
  have h2 (i : Fin 3) := hσ.exists_pathMean_smul_le hu hu0 hv hvl hv1 hf hκ hc
    (χ := fun t y => a t * frameDeriv e i b y)
    ((ha.contMDiff.comp contMDiff_fst).mul ((hg i).comp contMDiff_snd)) (hK i)
    fun t y h => hab t y i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
  choose C ρ₀ h2 using h2
  refine ⟨∑ i, C i, 1 + ∑ i, |ρ₀ i|, fun ρ A φ U hρ hA hφ hn hU => ?_⟩
  have hρi (i : Fin 3) : ρ₀ i ≤ ρ := (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |ρ₀ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (by linarith))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h3 (i : Fin 3) := h2 i ρ A φ U (hρi i) hA hφ
    (fun t y h => hn t y i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)) hU
  refine (hU.pathMean_gradient_mul_le he ha hb (fun t => (ha1 t).2) hb1).trans
    (add_le_add_right ?_ _)
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ0, mul_comm]
  exact h3 i

end SeibergWitten.VortexSurface
