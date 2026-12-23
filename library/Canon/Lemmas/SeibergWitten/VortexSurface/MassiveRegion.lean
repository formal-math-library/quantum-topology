/-
Variations of fields on the product are tiny over regions with a large spinor.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.PathProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# Variations over regions with a large spinor

Let the sum of a pair and a small variation nearly solve the Seiberg-Witten equations on the product
of the line with a closed three-manifold, and let its spinor have the size `ρ` over a region. Then
the variation is tiny inside of the region: the linearised equations bound it with the factor `ρ⁻¹`
on smaller and smaller regions.

## Main result

* `SeibergWitten.VortexSurface.exists_windowMean_smul_le_of_massive`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Over `B` the variation `V` of the pair `(A, φ)` is small, the sum has a large spinor, and it
solves the equations up to the error `E`. -/
private structure IsMassiveSum
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (B : Set Y) (c K δ ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair) (E : ℝ → Y → ℝ) : Prop where
  form : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2
  spinor : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2
  variation : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2
  error : Continuous fun p : ℝ × Y => E p.1 p.2
  le (t : ℝ) (y : Y) (hy : y ∈ B) :
    let A' (t : ℝ) (y : Y) := A t y - 2 * star (V t y).fst
    let φ' (t : ℝ) (y : Y) := φ t y + (V t y).snd
    ‖V t y‖ ≤ δ * ρ ∧ ‖φ' t y‖ ≤ K * ρ ∧
    c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u A' φ' t y (unit k)‖ ≤ ‖φ' t y‖ ^ 2 ∧
    ‖pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤ E t y

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] in
/-- Functions that are small on intervals of length one are so on longer ones. -/
private theorem pathMean_mul_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {F : ℝ → Y → ℝ} (hF : Continuous fun p : ℝ × Y => F p.1 p.2) {M : ℝ}
    (hM : ∀ s, windowMean e F s ≤ M) (s : ℝ) :
    IsCompactPath (fun t y => max 0 (min 1 (3 - |t - s|)) * F t y) ∧
      pathMean e (fun t y => max 0 (min 1 (3 - |t - s|)) * F t y) ≤ 3 * M := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0)
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun t => max 0 (min 1 (3 - |t - s|)) := ⟨_, rfl⟩
  have hb1 (t : ℝ) : b t ∈ Icc 0 1 := by
    rw [hb]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hb0 (t : ℝ) (ht : 3 ≤ |t - s|) : b t = 0 := by
    rw [hb]
    exact max_eq_left (min_le_iff.2 (.inr (sub_nonpos.2 ht)))
  have hbF : Continuous fun p : ℝ × Y => b p.1 * F p.1 p.2 :=
    ((hb ▸ by fun_prop : Continuous b).comp continuous_fst).mul hF
  change IsCompactPath (fun t y => (fun t => max 0 (min 1 (3 - |t - s|))) t * F t y) ∧
    pathMean e (fun t y => (fun t => max 0 (min 1 (3 - |t - s|))) t * F t y) ≤ 3 * M
  rw [← hb]
  refine ⟨⟨hbF, .intro' ((isCompact_closedBall s 3).prod isCompact_univ)
    (Metric.isClosed_closedBall.prod isClosed_univ) fun p hp => mul_eq_zero_of_left (hb0 _
      (not_lt.1 fun h => hp ⟨h.le, trivial⟩)) _⟩, ?_⟩
  rw [← pathMean_comp_add he s fun t y => b t * F t y]
  refine (pathMean_le_of_windowMean_le he (f := fun t y => b (s + t) * F (s + t) y) (n := 3)
    (hbF.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)) (fun t y ht => ?_)
    (B := M) fun x => ?_).trans (mul_le_mul_of_nonneg_right ?_ hM0)
  · exact mul_eq_zero_of_left (hb0 _ (by rw [add_sub_cancel_left]; exact_mod_cast ht.le)) _
  · rw [windowMean_comp_add he s (fun t y => b t * F t y) x]
    refine (windowMean_le_add he hF hF hbF zero_le_one le_rfl (fun t y => ?_) (s + x)).trans ?_
    · rw [norm_mul, zero_mul, add_zero, Real.norm_of_nonneg (hb1 t).1]
      exact mul_le_mul_of_nonneg_right (hb1 t).2 (norm_nonneg _)
    · linarith [hM (s + x)]
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **One step**: on a smaller region the variation is smaller by the factor `ρ⁻¹`. -/
private theorem exists_windowMean_smul_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (B : Set Y) {c : ℝ}
    (hc : 0 < c) (K : ℝ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ χ χ' : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ →
      Continuous χ' → tsupport χ ⊆ B → (∀ y ∈ tsupport χ, χ' y = 1) → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ρ κ M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (E : ℝ → Y → ℝ), ρ₀ ≤ ρ →
          IsMassiveSum he u B c K (√c / 24) ρ A φ V E → (∀ s, windowMean e E s ≤ κ) →
          (∀ s, windowMean e (fun t y => χ' y • V t y) s ≤ M) →
          ∀ s, windowMean e (fun t y => χ y • V t y) s ≤ C * ((κ + M) / ρ) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C₁, h1⟩ := exists_integral_massive_le (he := he) hu hu0
  refine ⟨max 1 (2 * |C₁| * |K| / c), le_max_left _ _, fun χ χ' hχ hχ' hχB h2 => ?_⟩
  -- a function that is one on an interval
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Y → ℝ, f = fun t y => b t * χ y := ⟨_, rfl⟩
  have hf0 (t : ℝ) (y : Y) (h : ¬ (|t| ≤ 2 ∧ y ∈ tsupport χ)) : f t y = 0 := by
    rw [hf]
    by_cases ht : |t| ≤ 2
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hy => h ⟨ht, hy⟩)
    · exact mul_eq_zero_of_left (b.zero_of_le_dist (by simpa using (not_le.1 ht).le)) _
  have hfT : IsTestField univ f := by
    refine ⟨hf ▸ (b.contDiff.contMDiff.comp contMDiff_fst).mul (hχ.comp contMDiff_snd),
      .intro ((isCompact_Icc (a := -2) (b := 2)).prod isCompact_univ) fun p hp => hf0 _ _ fun h =>
        hp ⟨abs_le.1 h.1, trivial⟩, subset_univ _⟩
  obtain ⟨D₀, hD₀⟩ := hfT.2.1.exists_bound_of_continuous hfT.1.continuous
  choose D₁ hD₁ using fun k => (hfT.pathDeriv he (unit k)).2.1.exists_bound_of_continuous
    (hfT.pathDeriv he (unit k)).1.continuous
  obtain ⟨D, hD, hDf, hDg⟩ : ∃ D, 0 ≤ D ∧ (∀ t y, ‖f t y‖ ≤ D) ∧
      ∀ t y, ‖pathGradient e f t y‖ ≤ D := by
    have h3 (t : ℝ) (y : Y) : ‖pathGradient e f t y‖ ≤ ∑ k, |D₁ k| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, norm_unit, mul_one]
      exact (hD₁ k (t, y)).trans (le_abs_self _)
    have h4 : 0 ≤ ∑ k, |D₁ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    refine ⟨|D₀| + ∑ k, |D₁ k|, by positivity, fun t y => ?_, fun t y => ?_⟩
    · exact ((hD₀ (t, y)).trans (le_abs_self _)).trans (le_add_of_nonneg_right h4)
    · exact (h3 t y).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hc0 := Real.sqrt_pos.2 hc
  refine ⟨12 * D / √c, by positivity, fun ρ κ M A φ V E hρ h hκ hM s => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨A', hA⟩ : ∃ A' : ℝ → Y → ℍ[ℝ], A' = fun t y => A t y - 2 * star (V t y).fst := ⟨_, rfl⟩
  obtain ⟨φ', hφ⟩ : ∃ φ' : ℝ → Y → ℍ[ℝ], φ' = fun t y => φ t y + (V t y).snd := ⟨_, rfl⟩
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2 := by
    rw [hA]
    exact contMDiff_sub_two_mul_star_fst h.form h.variation
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2 := by
    rw [hφ]
    exact contMDiff_add_snd h.spinor h.variation
  have hB (t : ℝ) (y : Y) (hy : y ∈ tsupport χ) : ‖V t y‖ ≤ √c / 24 * ρ ∧ ‖φ' t y‖ ≤ K * ρ ∧
      c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u A' φ' t y (unit k)‖ ≤ ‖φ' t y‖ ^ 2 ∧
      ‖pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤
        E t y := by
    rw [hA, hφ]
    exact h.le t y (hχB hy)
  -- the variation, cut off
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Y → ℝ, g = fun t => f (-s + t) := ⟨_, rfl⟩
  have hgT : IsTestField univ g := hg ▸ hfT.comp_add (-s)
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Y → SpinorPair, W = fun t y => g t y • V t y := ⟨_, rfl⟩
  have hWT : IsTestField (Metric.closedBall s 2 ×ˢ tsupport χ) W := by
    have h3 : IsCompact (Metric.closedBall s 2 ×ˢ tsupport χ) :=
      (isCompact_closedBall s 2).prod (isClosed_tsupport χ).isCompact
    have h4 (p : ℝ × Y) (hp : p ∉ Metric.closedBall s 2 ×ˢ tsupport χ) : W p.1 p.2 = 0 := by
      rw [hW, hg]
      exact smul_eq_zero_of_left (hf0 _ _ fun h5 => hp ⟨by
        rw [Metric.mem_closedBall, Real.dist_eq, ← neg_add_eq_sub]
        exact h5.1, h5.2⟩) _
    exact ⟨hW ▸ hgT.1.smul h.variation, .intro h3 h4,
      closure_minimal (fun p hp => by_contra fun h5 => hp (h4 p h5)) h3.isClosed⟩
  have hLT := IsTestField.pathHessian (he := he) hu hu0 hA' hφ' hWT 1
  have h3 : (√c / 2 * ρ * pathMean e W) ^ 2 ≤ pathMean e (pathHessian he u 1 A' φ' W) ^ 2 := by
    refine le_trans ?_ (h1 A' φ' W 1 hA' hφ' ⟨hWT.1, hWT.2.1, subset_univ _⟩ (.inl rfl))
    rw [mul_pow, pathMean_sq, ← integral_const_mul]
    refine integral_mono ((hWT.integrable_norm_sq he).const_mul _) (hWT.integrable_mul_norm_sq he
      (((hφ'.continuous.norm.pow 2).sub (continuous_finsetSum _ fun k _ =>
        (contMDiff_spinorDeriv hn hA' hφ' (unit k)).continuous.norm)).sub
          (continuous_const.mul hφ'.continuous.norm))) fun p => ?_
    by_cases hp : W p.1 p.2 = 0
    · simp [hp]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨-, h5, h6, -⟩ := hB p.1 p.2 (hWT.2.2 (subset_tsupport _ hp)).2
      have h7 : C₁ * ‖φ' p.1 p.2‖ ≤ |C₁| * (|K| * ρ) :=
        mul_le_mul (le_abs_self _) (h5.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0.le))
          (norm_nonneg _) (abs_nonneg _)
      rw [div_le_iff₀ hc] at hρ2
      have h8 := mul_le_mul_of_nonneg_right hρ2 hρ0.le
      rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
      have h9 : 0 ≤ c * ρ ^ 2 := by positivity
      linarith
  have h4 (t : ℝ) (y : Y) : ‖pathHessian he u 1 A' φ' W t y‖ ≤
      D * ‖max 0 (min 1 (3 - |t - s|)) * (‖E t y‖ + ‖χ' y • V t y‖)‖ + √c / 4 * ρ * ‖W t y‖ := by
    by_cases hp : (t, y) ∈ Metric.closedBall s 2 ×ˢ tsupport χ
    · have h5 : |t - s| ≤ 2 := hp.1
      obtain ⟨h6, -, -, h7⟩ := hB t y hp.2
      have h8 : pathHessian he u 1 A' φ' W t y = g t y • (pathHessian he u 1 A φ V t y +
          pathQuadratic (direction he u y) (V t y) (V t y)) +
            (g t y • (shiftTerm (direction he u y) (V t y) (V t y) -
              pathQuadratic (direction he u y) (V t y) (V t y)) +
                pathSymbol 1 (pathGradient e g t y) (V t y)) := by
        rw [hW, pathHessian_smul (hgT.1.mdifferentiableAt (by simp))
          (h.variation.mdifferentiableAt (by simp)), pathHessian_eq_add A φ, hA, hφ,
          sub_sub_cancel_left, add_sub_cancel_left, fieldTerm_eq_shiftTerm, ← add_assoc,
          ← smul_add, add_add_sub_cancel]
      have h9 : ‖shiftTerm (direction he u y) (V t y) (V t y) -
          pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤ √c / 4 * ρ * ‖V t y‖ := by
        have h10 := norm_shiftTerm_le (hn1 y) (V t y) (V t y)
        have h11 := norm_pathQuadratic_le_mul (hn1 y) (V t y) (V t y)
        have h12 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (V t y))
        linarith [norm_sub_le (shiftTerm (direction he u y) (V t y) (V t y))
          (pathQuadratic (direction he u y) (V t y) (V t y))]
      have h10 : ‖pathGradient e g t y‖ ≤ D := by
        simp only [pathGradient, hg, pathDeriv_comp_add]
        exact hDg _ _
      have h11 : ‖g t y‖ ≤ D := hg ▸ hDf _ _
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul, h2 y hp.2, one_smul,
        Real.norm_of_nonneg (by positivity), h8, hW, norm_smul (g t y) (V t y)]
      refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
      rw [norm_smul, norm_smul, norm_pathSymbol (.inl rfl)]
      have h12 := mul_le_mul h11 (h7.trans (le_abs_self _)) (norm_nonneg _) hD
      have h13 := mul_le_mul_of_nonneg_left h9 (norm_nonneg (g t y))
      have h14 := mul_le_mul_of_nonneg_right h10 (norm_nonneg (V t y))
      rw [Real.norm_eq_abs (E t y)]
      linarith
    · rw [show pathHessian he u 1 A' φ' W t y = 0 from
        by_contra fun h0 => hp (hLT.2.2 (subset_tsupport _ h0)), norm_zero]
      positivity
  have hV : Continuous fun p : ℝ × Y => χ' p.2 • V p.1 p.2 :=
    (hχ'.comp continuous_snd).smul h.variation.continuous
  have hF : Continuous fun p : ℝ × Y => ‖E p.1 p.2‖ + ‖χ' p.2 • V p.1 p.2‖ :=
    h.error.norm.add hV.norm
  obtain ⟨h5, h6⟩ := pathMean_mul_le he (F := fun t y => ‖E t y‖ + ‖χ' y • V t y‖) hF
    (M := κ + M) (fun s => by
      refine (windowMean_le_add he (g := fun t y => χ' y • V t y) h.error hV hF zero_le_one
        zero_le_one (fun t y => ?_) s).trans ?_
      · rw [Real.norm_of_nonneg (by positivity), one_mul, one_mul]
      · linarith [hκ s, hM s]) s
  have h7 := (h5.norm_le_add he hWT.isCompactPath hD (by positivity) h4).1
  have h8 := (sq_le_sq₀ (mul_nonneg (by positivity) (pathMean_nonneg _)) (pathMean_nonneg _)).1 h3
  have h9 : windowMean e (fun t y => χ y • V t y) s = windowMean e W s := by
    refine congrArg Real.sqrt (setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => ?_)
    have h10 : b (-s + p.1) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, neg_add_eq_sub, abs_le]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    simp only [hW, hg, hf, h10, one_mul]
  rw [h9]
  refine (windowMean_le_pathMean (hWT.integrable_norm_sq he) s).trans ?_
  have h10 := mul_le_mul_of_nonneg_left h6 hD
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

/-- On smaller and smaller regions. -/
private theorem exists_windowMean_smul_le_pow
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (B : Set Y) {c : ℝ}
    (hc : 0 < c) (K : ℝ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ (n : ℕ) (χ : Y → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ interior B → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (ρ κ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (E : ℝ → Y → ℝ), ρ₀ ≤ ρ →
          IsMassiveSum he u B c K (√c / 24) ρ A φ V E → (∀ s, windowMean e E s ≤ κ) →
          ∀ s, windowMean e (fun t y => χ y • V t y) s ≤ C * (κ / ρ + ρ * ρ⁻¹ ^ n) := by
  obtain ⟨ρ₀, hρ₀, h1⟩ := exists_windowMean_smul_le hu hu0 he B hc K
  refine ⟨ρ₀, hρ₀, fun n => ?_⟩
  induction n with
  | zero =>
    intro χ hχ hχB
    obtain ⟨X, hX⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuous.continuousOn
    obtain ⟨v, hv⟩ : ∃ v, v = windowMean e (fun _ (_ : Y) => (1 : ℝ)) 0 := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := hv ▸ Real.sqrt_nonneg _
    refine ⟨|X| * (√c / 24) * v, by positivity, fun ρ κ A φ V E hρ h hκ s => ?_⟩
    have hρ0 : 0 < ρ := (zero_lt_one.trans_le hρ₀).trans_le hρ
    have hκ0 : 0 ≤ κ := (Real.sqrt_nonneg _).trans (hκ 0)
    have h2 := windowMean_le_add (e := e) he (f := fun _ _ => (1 : ℝ)) (g := fun _ _ => (1 : ℝ))
      (h := fun t y => χ y • V t y) continuous_const continuous_const
      ((hχ.continuous.comp continuous_snd).smul h.variation.continuous)
      (b := |X| * (√c / 24 * ρ)) (by positivity) le_rfl (fun t y => by
        rw [norm_smul, norm_one, mul_one, zero_mul, add_zero]
        by_cases hy : y ∈ tsupport χ
        · exact mul_le_mul ((hX y trivial).trans (le_abs_self X))
            (h.le t y (interior_subset (hχB hy))).1 (norm_nonneg _) (abs_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul]
          positivity) s
    have h3 := windowMean_comp_add he s (fun _ _ => (1 : ℝ)) 0
    rw [add_zero] at h3
    rw [← h3, ← hv, zero_mul, add_zero] at h2
    refine h2.trans ?_
    have h4 : 0 ≤ |X| * (√c / 24) * v * (κ / ρ) := by positivity
    rw [pow_zero, mul_one]
    linarith
  | succ n ih =>
    intro χ hχ hχB
    obtain ⟨O, hO, hχO, hOB⟩ :=
      normal_exists_closure_subset (isClosed_tsupport χ) isOpen_interior hχB
    obtain ⟨χ', h2, h3, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3)
      (isClosed_tsupport χ) (hχO.trans hO.interior_eq.ge)
    obtain ⟨C', hC', h4⟩ := ih χ' χ'.contMDiff
      ((closure_mono fun y (hy : χ' y ≠ 0) => by_contra fun h => hy (h3 y h)).trans hOB)
    obtain ⟨C, hC, h5⟩ := h1 χ χ' hχ χ'.contMDiff.continuous (hχB.trans interior_subset)
      fun y hy => h2.self_of_nhdsSet y hy
    refine ⟨C * (1 + C'), by positivity, fun ρ κ A φ V E hρ h hκ s => ?_⟩
    have hρ1 := hρ₀.trans hρ
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
    have hκ0 : 0 ≤ κ := (Real.sqrt_nonneg _).trans (hκ 0)
    refine (h5 ρ κ _ A φ V E hρ h hκ (h4 ρ κ A φ V E hρ h hκ) s).trans ?_
    have h6 : κ / ρ / ρ ≤ κ / ρ := div_le_self (by positivity) hρ1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h7 : ρ * ρ⁻¹ ^ (n + 1) = ρ⁻¹ ^ n := by
      rw [pow_succ', mul_inv_cancel_left₀ hρ0.ne']
    have h8 : (κ + C' * (κ / ρ + ρ * ρ⁻¹ ^ n)) / ρ = κ / ρ + C' * (κ / ρ / ρ + ρ⁻¹ ^ n) := by
      field_simp
    have h9 : 0 ≤ ρ⁻¹ ^ n := by positivity
    rw [h7, h8]
    linarith [mul_le_mul_of_nonneg_left h6 hC']

/-- **A variation is tiny where the spinor is large**, if the sum solves the equations up to a small
error. -/
theorem exists_windowMean_smul_le_of_massive {B : Set Y} {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hχB : tsupport χ ⊆ interior B) {c : ℝ} (hc : 0 < c)
    (K : ℝ) : ∃ δ C ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ κ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)
      (E : ℝ → Y → ℝ), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) →
      Continuous (fun p : ℝ × Y => E p.1 p.2) → (∀ s, windowMean e E s ≤ κ) →
      (∀ t, ∀ y ∈ B,
        let A' (t : ℝ) (y : Y) := A t y - 2 * star (V t y).fst
        let φ' (t : ℝ) (y : Y) := φ t y + (V t y).snd
        ‖V t y‖ ≤ δ * ρ ∧ ‖φ' t y‖ ≤ K * ρ ∧
        c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u A' φ' t y (unit k)‖ ≤ ‖φ' t y‖ ^ 2 ∧
        ‖pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y)‖ ≤
          E t y) →
      ∀ s, windowMean e (fun t y => χ y • V t y) s ≤ C * (κ / ρ + ρ⁻¹ ^ 3) := by
  obtain ⟨ρ₀, hρ₀, h1⟩ := exists_windowMean_smul_le_pow hu hu0 he B hc K
  obtain ⟨C, -, h2⟩ := h1 4 χ hχ hχB
  refine ⟨√c / 24, C, ρ₀, by positivity, fun ρ κ A φ V E hρ hA hφ hV hE hκ h s => ?_⟩
  refine (h2 ρ κ A φ V E hρ ⟨hA, hφ, hV, hE, h⟩ hκ s).trans_eq ?_
  rw [pow_succ' _ 3, mul_inv_cancel_left₀ ((zero_lt_one.trans_le hρ₀).trans_le hρ).ne']

end SeibergWitten.VortexSurface
