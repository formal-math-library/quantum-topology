/-
The size of what an exchange of two three-manifolds adds to the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedVariations
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedForms

/-!
# The size of the rest of an exchange

The fields over two copies of a three-manifold with holomorphic curves are exchanged by a complex
structure. It nearly anticommutes with the linearised Seiberg-Witten equations. Here we estimate the
rest. It is bounded and concentrated on the curve. Near the curve it is small in the mean square, as
the exchange changes slowly there, and elsewhere it is small as a form.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_isConcentratedField_rest`: the rest is
  concentrated on the curve.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_pathMean_smul_rest_le`: it is small
  near the curve.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_rest_le`: **the size of the rest.**
-/

open Filter Manifold Matrix MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Products with functions of both factors. -/
theorem HasCommonCores.mixedField_smul {Y Y' : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y']
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
    {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {v : ℝ → Y → Fin 3 → ℝ}
    {v' : ℝ → Y' → Fin 3 → ℝ} {B : Matrix ι ι ℝ} {H : ι → OpenPartialHomeomorph X Y}
    {H' : ι → OpenPartialHomeomorph X Y'} {c d : Y → ℝ} {c' d' : Y' → ℝ}
    (h : HasCommonCores he he' u u' v v' B H H' c d c' d') (F : ℝ → ℝ) (V' : ℝ → Y' → SpinorPair)
    (t : ℝ) (y : Y) : mixedField B H H' (fun t z => F (c' z * d' z) • V' t z) t y =
      F (c y * d y) • mixedField B H H' V' t y := by
  by_cases hy : ∃ i, y ∈ (H i).target
  · obtain ⟨i, hy⟩ := hy
    rw [mixedField_of_mem h.disjoint _ t hy, mixedField_of_mem h.disjoint V' t hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : B i k = 0
    · simp only [h0, zero_smul, smul_zero]
    · obtain ⟨h1, h2⟩ := h.factor_eq h0 ((H i).map_target hy)
      rw [(H i).right_inv hy] at h1 h2
      rw [h1, h2, neg_mul_neg, smul_comm]
  · rw [mixedField_of_notMem _ t (not_exists.1 hy), mixedField_of_notMem V' t (not_exists.1 hy),
      smul_zero]

namespace CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {P P' : CurveCopy Y g}
  {Z : StripSize g} {f : ℂ → ℝ} {m m' : ℕ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

/-- Functions that are bounded by a continuous one and by another one. -/
private theorem pathMean_le_add [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → Y → E} {h : ℝ → Y → F}
    (hf : IsCompactPath f) (hh : IsCompactPath h) :
    pathMean e f ≤ pathMean e h + pathMean e fun t y => max (‖f t y‖ - ‖h t y‖) 0 := by
  have h1 : IsCompactPath fun t y => ‖h t y‖ :=
    hh.of_eq_zero hh.1.norm fun t y h => by rw [h, norm_zero]
  have h2 : IsCompactPath fun t y => max (‖f t y‖ - ‖h t y‖) 0 :=
    hf.of_eq_zero ((hf.1.norm.sub hh.1.norm).max continuous_const) fun t y h0 => by
      rw [h0, norm_zero, zero_sub, max_eq_right (neg_nonpos.2 (norm_nonneg _))]
  have h3 := ((h1.add h2).pathMean_le_mul he zero_le_one fun t y => ?_ :
    pathMean e f ≤ 1 * pathMean e _)
  · rw [one_mul] at h3
    refine (h3.trans (h1.pathMean_add_le he h2)).trans_eq ?_
    simp [pathMean]
  · rw [one_mul]
    refine le_trans ?_ (le_abs_self _)
    linarith [le_max_left (‖f t y‖ - ‖h t y‖) 0]

/-- **Near the curve the terms that are not complex linear are small**, where the fields are turned,
also in the norms of the pairs between both copies. -/
theorem IsExchangeable.eventually_pathMean_antilinearTerm_le [CompactSpace Y]
    (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hθ : Continuous fun p : ℝ × Y => P.weight p.1 p.2) (hθ1 : ∀ t y, |P.weight t y| ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V, IsTestField univ V →
      pathMean P.frame (fun t y => P.weight t y • (2 * P.sine y ^ 2) •
        antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V t y) ≤
          2 * (Z.exchange / (8 * Z.r)) * pathMean P.frame (fun t y => P.weight t y • V t y) +
            ε * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V)) := by
  obtain ⟨Z₀, b, Start, C, h1, -, -, h2, h3⟩ := hP.exists_start
  obtain ⟨δ, ρ₀, hδ, h4⟩ := h2.exists_pathMean_le (χ := fun y => 2 * P.sine y ^ 2)
    (contMDiff_const.mul (hP.contMDiff_sine.pow 2)) (fun y hy => by simp [hy]) (half_pos hε)
  have hq : 0 ≤ Z.exchange / (8 * Z.r) := (abs_nonneg _).trans (hP.abs_deriv_le 0).1
  filter_upwards [h3, hP.eventually_norm_sub_le (half_pos hε), eventually_ge_atTop ρ₀,
    eventually_ge_atTop (C / δ), eventually_gt_atTop 0,
    hP.eventually_isCompactPath_antilinearTerm hX] with ρ h5 h6 h7 h8 h9 h10 r hr V hV
  have h11 := h4 ρ _ _ V h7 (h1.mono (h5 r hr) ((div_le_comm₀ h9 hδ).2 h8)) hV
  have h12 := h10 r hr V hV
  have h13 := h10 0 (by norm_num) V hV
  rw [mixedForm_zero, mixedSpinor_zero] at h13
  have hs (y : Y) : 2 * P.sine y ^ 2 ≤ 2 := by
    nlinarith [hP.sq_add_sq y, sq_nonneg (P.cosine y)]
  have hs' : Continuous fun p : ℝ × Y => 2 * P.sine p.2 ^ 2 :=
    continuous_const.mul ((hP.contMDiff_sine.continuous.comp continuous_snd).pow 2)
  refine (pathMean_le_add P.isFrame (h13.of_eq_zero (hθ.smul (hs'.smul h13.1)) fun t y h0 => by
    rw [h0, smul_zero, smul_zero]) (h12.of_eq_zero ((hθ.mul hs').smul h12.1) fun t y h0 => by
      rw [h0, smul_zero])).trans ((add_le_add h11 (hV.isCompactPath.pathMean_le_mul P.isFrame
        (half_pos hε).le fun t y => ?_)).trans ?_)
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (mul_nonneg (half_pos hε).le (norm_nonneg _))
    by_cases hy : P.sine y = 0
    · rw [hy, zero_pow two_ne_zero, mul_zero, zero_smul, smul_zero, norm_zero, zero_sub]
      exact (neg_nonpos.2 (norm_nonneg _)).trans (mul_nonneg (half_pos hε).le (norm_nonneg _))
    have k1 := norm_antilinearTerm_sub_le (he := P.isFrame) hX.isCurveSetting.contMDiff_field
      hX.isCurveSetting.field_ne_zero (hP.dotProduct_self hy t).2 (-1) (P.form ρ) (P.spinor ρ)
        (P.mixedForm r ρ) (P.mixedSpinor r ρ) V
    have k2 : 2 * P.sine y ^ 2 * ‖P.spinor ρ t y - P.mixedSpinor r ρ t y‖ ≤ ε / 2 := by
      have k3 : 2 * P.sine y ^ 2 * ‖P.spinor ρ t y - P.mixedSpinor r ρ t y‖ =
          2 * r * (P.cosine y * P.sine y) ^ 2 * ‖P.spinor' ρ t y - P.spinor ρ t y‖ := by
        rw [mixedSpinor, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hr.1 (sq_nonneg _))]
        ring
      rw [k3]
      by_cases h0 : P.cosine y * P.sine y = 0
      · rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul]
        exact (half_pos hε).le
      · refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (by linarith [hr.2])
          (sq_nonneg _) ?_)).trans (h6 t y (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)).2
        nlinarith [sq_nonneg (P.sine y ^ 2 - P.cosine y ^ 2), hP.sq_add_sq y]
    rw [← smul_assoc, smul_eq_mul]
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← smul_sub, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) (hθ1 t y)).trans ?_
    exact (mul_le_mul_of_nonneg_left k1 (by positivity)).trans ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right k2 (norm_nonneg _)))
  · have k1 : pathMean P.frame (fun t y => (P.weight t y * (2 * P.sine y ^ 2)) • V t y) ≤
        2 * pathMean P.frame fun t y => P.weight t y • V t y := by
      refine (hV.isCompactPath.of_eq_zero (hθ.smul hV.1.continuous) fun t y h0 => by
        rw [h0, smul_zero]).pathMean_le_mul P.isFrame zero_le_two fun t y => ?_
      rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * P.sine y ^ 2 by
        positivity), mul_right_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (hs y) (by positivity)
    have k2 := mul_le_mul_of_nonneg_left k1 hq
    have k3 := mul_nonneg (half_pos hε).le
      (pathMean_nonneg (e := P.frame) (f := P.hessian (-1) r ρ V))
    change _ + ε / 2 * (_ + pathMean P.frame (P.hessian (-1) r ρ V)) + _ ≤ _
    linarith

/-- Functions that are bounded by finite sums. -/
private theorem pathMean_le_sum [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ι → ℝ → Y → E}
    (hf : ∀ i, IsCompactPath (f i)) {h : ℝ → Y → F} {C : ℝ} (hC : 0 ≤ C)
    (hh : ∀ t y, ‖h t y‖ ≤ C * ∑ i, ‖f i t y‖) :
    pathMean e h ≤ C * ∑ i, pathMean e (f i) := by
  have h1 (i : ι) : IsCompactPath fun t y => ‖f i t y‖ :=
    (hf i).of_eq_zero (hf i).1.norm fun t y h => by rw [h, norm_zero]
  have h2 := IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h1 i
  refine ((IsCompactPath.sum Finset.univ fun i _ => h1 i).pathMean_le_mul he hC fun t y =>
    (hh t y).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)).trans
      (mul_le_mul_of_nonneg_left (h2.trans_eq ?_) hC)
  simp [pathMean]

/-- Larger bounds of fields that are concentrated on a curve. -/
private theorem _root_.SeibergWitten.VortexSurface.IsConcentratedField.mono
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {S : Set (ℝ × Y)}
    {D : (ℝ → Y → ℝ) → ℝ} {ρ n n' : ℝ} {X : ℝ → Y → SpinorPair}
    (hX : IsConcentratedField e σ S D ρ n X) (hn : n ≤ n') :
    IsConcentratedField e σ S (fun χ => |D χ|) ρ n' X :=
  ⟨hX.isTestField, hX.pathMean_le.trans hn, fun χ hχ h0 =>
    (hX.mul_pathMean_smul_le χ hχ h0).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      ((pathMean_nonneg X).trans hX.pathMean_le)).trans
        (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))⟩

/-- Fields that are bounded by finitely many fields which are concentrated on a curve. -/
private theorem isConcentratedField_of_norm_le [CompactSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : ℝ → Y → ℍ[ℝ]}
    {S : Set (ℝ × Y)} {D : (ℝ → Y → ℝ) → ℝ} {ρ n K : ℝ} {ι : Type*} [Fintype ι]
    {θ : ℝ → Y → ℝ} (hθ : HasBoundedDerivs e θ) {X : ι → ℝ → Y → SpinorPair} (hρ : 0 ≤ ρ)
    (hX : ∀ a, IsConcentratedField e σ S D ρ n fun t y => θ t y • X a t y)
    {T : ℝ → Y → SpinorPair} (hT : IsTestField univ T) (hK : 0 ≤ K)
    (h : ∀ t y, ‖T t y‖ ≤ K * ∑ a, ‖X a t y‖) :
    IsConcentratedField e σ S D ρ (K * (Fintype.card ι * n)) fun t y => θ t y • T t y := by
  have h1 {x : ℝ} {V : ι → SpinorPair} {U : SpinorPair} (hU : ‖U‖ ≤ K * ∑ a, ‖V a‖) :
      ‖x • U‖ ≤ K * ∑ a, ‖x • V a‖ := by
    simp only [norm_smul, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hU (norm_nonneg _)
  refine ⟨hT.smul_of_tsupport hθ.contMDiff (subset_univ _), ?_, fun χ hχ h0 => ?_⟩
  · refine (pathMean_le_sum he (fun a => (hX a).isTestField.isCompactPath) hK
      fun t y => h1 (h t y)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hX a).pathMean_le).trans_eq (by simp)
  · have h2 := pathMean_le_sum he (f := fun a t y => χ t y • θ t y • X a t y)
      (h := fun t y => χ t y • θ t y • T t y) (fun a =>
        (hX a).isTestField.isCompactPath.of_eq_zero (hχ.contMDiff.continuous.smul
          (hX a).isTestField.1.continuous) fun t y h0 => by rw [h0, smul_zero]) hK
            fun t y => h1 (h1 (h t y))
    refine (mul_le_mul_of_nonneg_left h2 hρ).trans ?_
    rw [mul_left_comm, mul_left_comm (D χ), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      (hX a).mul_pathMean_smul_le χ hχ h0).trans_eq ?_) hK
    simp only [Finset.card_univ, nsmul_eq_mul]
    ring

variable [T2Space Y] [CompactSpace Y]
  (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')

include h hP hP' hX hX'

/-- **The rest of an exchange is concentrated on the curve**, where the weight is not zero. -/
theorem AreExchanged.exists_isConcentratedField_rest (hf : IsProfile (1 / 2) f)
    (hw : ∀ t y, P.weight t y ≠ 0 → 3 ≤ P.curve.w t y) : ∃ (M : ℝ) (D : (ℝ → Y → ℝ) → ℝ),
    ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V →
      IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∃ T₀, IsConcentratedField P.frame P.curve.σ univ D ρ
        (M * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) + pathMean P'.frame V' +
          pathMean P'.frame (P'.hessian (-1) r ρ V'))) T₀ ∧
            ∀ t y, P.weight t y • T₀ t y = P.weight t y • P.rest ρ V F t y := by
  -- the functions in the transition
  let q (a : Option (Fin 4)) (y : Y) : ℝ := a.elim (P.cosine y * P.sine y)
    fun k => ⟪P.angleGradient y, unit k⟫
  have hq (a : Option (Fin 4)) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (q a) := by
    cases a with
    | none => exact hP.contMDiff_cosine.mul hP.contMDiff_sine
    | some k =>
      refine ((innerSL ℝ (unit k)).contMDiff.comp hP.contMDiff_angleGradient).congr fun y => ?_
      exact real_inner_comm _ _
  have hq0 (a : Option (Fin 4)) (y : Y) (h0 : P.cosine y * P.sine y = 0) : q a y = 0 := by
    cases a with
    | none => exact h0
    | some k =>
      change ⟪P.angleGradient y, unit k⟫ = 0
      rw [hP.angleGradient_eq_zero h0, inner_zero_left]
  have hq1 (y : Y) : P.cosine y * P.sine y + ‖P.angleGradient y‖ ≤ ∑ a, |q a y| := by
    rw [Fintype.sum_option]
    refine add_le_add (le_abs_self _) ?_
    conv_lhs => rw [← sum_inner_smul_unit (P.angleGradient y)]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [norm_smul, norm_unit, mul_one, Real.norm_eq_abs]
    rfl
  -- the cut-off function near the curve
  let θ (t : ℝ) (y : Y) := Real.smoothTransition (P.curve.w t y - 2)
  have hθ : HasBoundedDerivs P.frame θ := hX.weight.comp P.isFrame
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hθ1 (t : ℝ) (y : Y) : |θ t y| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  obtain ⟨C₀, D₀, h1⟩ := hX.exists_isConcentratedField hf one_half_pos hθ fun t y h0 => by
    by_contra h2
    exact h0 (Real.smoothTransition.zero_of_nonpos (by linarith))
  obtain ⟨C₁, hC₁, h2⟩ := hP.exists_norm_antilinearTerm_le
  obtain ⟨C₂, hC₂, h3⟩ := h.exists_norm_rest_sub_le hP hP' hX hX'
  choose C₃ h4 using fun a => h.exists_pathMean_smul_le hP hP' hX hX' (hq a) (hq0 a)
  obtain ⟨Z₀, b, Start, C, h5, -, -, -, h6⟩ := hP.exists_start
  have hC₃ : 0 ≤ ∑ a, |C₃ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨(2 * C₁ + C₂ + 1) * (6 * (|C₀| * (1 + ∑ a, |C₃ a|))), fun χ => |D₀ χ|, ?_⟩
  filter_upwards [h1, h2, h3, eventually_all.2 h4, h6, eventually_gt_atTop 0,
    eventually_ge_atTop C, h.eventually_isTestField_rest hP hP' hX hX']
    with ρ h1 h2 h3 h4 h6 h8 h9 h10 B hB V V' U U' F hV hV' hU hU' hF r hr
  replace h10 := h10 B hB V V' U U' F hV hV' hU hU' hF
  replace h3 := h3 B hB V V' U U' F hV hV' hU hU' hF
  have hN := h5.isNear (h5.mono (h6 r hr) ((div_le_one h8).2 h9))
  have n1 := pathMean_nonneg (e := P.frame) (f := V)
  have n2 := pathMean_nonneg (e := P.frame) (f := P.hessian (-1) r ρ V)
  have n3 := pathMean_nonneg (e := P'.frame) (f := V')
  have n4 := pathMean_nonneg (e := P'.frame) (f := P'.hessian (-1) r ρ V')
  obtain ⟨n, hn⟩ : ∃ n, n = pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
    pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ add_nonneg (add_nonneg (add_nonneg n1 n2) n3) n4
  rw [← hn]
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + ∑ a, |C₃ a| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  let X (a : Option (Option (Fin 4))) : ℝ → Y → SpinorPair := a.elim V fun a t y =>
    q a y • P.exchangedField P' B V' t y
  have e1 (a : Option (Option (Fin 4))) : IsTestField univ (X a) ∧
      pathMean P.frame (X a) + pathMean P.frame (P.hessian (-1) r ρ (X a)) ≤ K * n := by
    cases a with
    | none =>
      refine ⟨hV, ?_⟩
      change pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) ≤ K * n
      have k1 : 1 * n ≤ K * n := mul_le_mul_of_nonneg_right (by linarith) hn0
      linarith
    | some a =>
      obtain ⟨k1, k2⟩ := h4 a B hB V' hV'
      refine ⟨k1, (k2 r hr r hr).trans ?_⟩
      have k3 : C₃ a ≤ K := ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun a => |C₃ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))).trans (by linarith)
      exact (mul_le_mul_of_nonneg_right k3 (add_nonneg n3 n4)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have e2 (a : Option (Option (Fin 4))) : IsConcentratedField P.frame P.curve.σ univ
      (fun χ => |D₀ χ|) ρ (|C₀| * (K * n)) fun t y => θ t y • X a t y :=
    (h1 _ _ _ hN (e1 a).1).mono ((mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (e1 a).2 (abs_nonneg _)))
  refine ⟨fun t y => θ t y • P.rest ρ V F t y, ?_, fun t y => ?_⟩
  · have e3 := isConcentratedField_of_norm_le P.isFrame hθ h8.le e2 h10
      (K := 2 * C₁ + C₂ + 1) (by positivity) fun t y => ?_
    · have e4 : (2 * C₁ + C₂ + 1) * (6 * (|C₀| * (1 + ∑ a, |C₃ a|))) * n = (2 * C₁ + C₂ + 1) *
          (Fintype.card (Option (Option (Fin 4))) * (|C₀| * (K * n))) := by
        simp only [Fintype.card_option, Fintype.card_fin, ← hK]
        push_cast
        ring
      rw [e4]
      exact e3
    · have e5 : ∑ a, ‖X a t y‖ = ‖V t y‖ + (∑ a, |q a y|) * ‖P.exchangedField P' B V' t y‖ := by
        rw [Fintype.sum_option, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun a _ => norm_smul _ _)
      have e6 : ‖(2 * P.sine y ^ 2) • antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ)
          (P.spinor ρ) V t y‖ ≤ 2 * C₁ * ‖V t y‖ := by
        by_cases h0 : P.sine y = 0
        · rw [h0, zero_pow two_ne_zero, mul_zero, zero_smul, norm_zero]
          exact mul_nonneg (mul_nonneg zero_le_two hC₁) (norm_nonneg _)
        · have k1 := h2 0 (by norm_num) V hV t y h0
          rw [mixedForm_zero, mixedSpinor_zero] at k1
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have k2 : P.sine y ^ 2 ≤ 1 := by nlinarith [hP.sq_add_sq y, sq_nonneg (P.cosine y)]
          nlinarith [mul_le_mul k2 k1 (norm_nonneg _) zero_le_one]
      have e7 := norm_le_norm_add_norm_sub' (P.rest ρ V F t y) ((2 * P.sine y ^ 2) •
        antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V t y)
      have e8 := h3 t y
      have e9 : C₂ * (P.cosine y * P.sine y) + ‖P.angleGradient y‖ ≤ (C₂ + 1) * ∑ a, |q a y| := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hq1 y) (by positivity))
        have k3 := hP.cosine_mul_sine_nonneg y
        have k4 := mul_nonneg hC₂ (norm_nonneg (P.angleGradient y))
        linarith
      have e10 := mul_le_mul_of_nonneg_right e9 (norm_nonneg (P.exchangedField P' B V' t y))
      have e11 := mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun a _ => abs_nonneg (q a y))
        (norm_nonneg (P.exchangedField P' B V' t y))
      have e12 := mul_nonneg hC₂ (norm_nonneg (V t y))
      have e13 := mul_nonneg hC₁ e11
      have e14 := norm_nonneg (V t y)
      rw [e5]
      linarith
  · by_cases h11 : P.weight t y = 0
    · rw [h11, zero_smul, zero_smul]
    · have h12 : θ t y = 1 := Real.smoothTransition.one_of_one_le (by linarith [hw t y h11])
      change P.weight t y • θ t y • P.rest ρ V F t y = _
      rw [h12, one_smul]

section

variable (hθ : Continuous fun p : ℝ × Y => P.weight p.1 p.2) (hθ1 : ∀ t y, |P.weight t y| ≤ 1)
  (hθ' : Continuous fun p : ℝ × Y => P'.weight p.1 p.2)

include hθ hθ1 hθ'

/-- **The terms of the other copy are small near the curve.** -/
private theorem AreExchanged.eventually_pathMean_rest_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V →
      IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), pathMean P.frame (fun t y => P.weight t y • (P.rest ρ V F t y -
        (2 * P.sine y ^ 2) • antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ)
          V t y)) ≤ 5 / 2 * (Z.exchange / (8 * Z.r)) *
            pathMean P'.frame (fun t y => P'.weight t y • V' t y) +
              ε * (pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V')) := by
  have hq : 0 ≤ Z.exchange / (8 * Z.r) := (abs_nonneg _).trans (hP.abs_deriv_le 0).1
  have hag := hP.norm_angleGradient_le
  obtain ⟨C, hC, h1⟩ := h.exists_norm_antilinearTerm_le hP hP' hX hX'
  obtain ⟨Z₀, b, Start, C₂, hS, -, -, h4, h5⟩ := hP.exists_start
  have h4 := fun {χ : Y → ℝ} (hχ) (h0) {ε : ℝ} (hε) =>
    h4.exists_pathMean_le (χ := χ) hχ h0 (ε := ε) hε
  generalize Z.exchange / (8 * Z.r) = q at hq hag h4
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ > 0, ε₁ * (2 * C + 3 + 5 / 2 * q) = ε :=
    ⟨ε / (2 * C + 3 + 5 / 2 * q), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  -- a cut-off function for the transition
  obtain ⟨δ₁, hδ₁, h2⟩ := hP.exists_norm_angleGradient_le hε₁
  obtain ⟨χ, hχ, hχ0, hχ1, hχ2⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 0 ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x, δ₁ ≤ x → χ x = 1 :=
    ⟨fun x => Real.smoothTransition (x / δ₁), Real.smoothTransition.contDiff.comp
      (contDiff_id.div_const _), by simp, fun x => ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩, fun x hx =>
          Real.smoothTransition.one_of_one_le ((one_le_div hδ₁).2 hx)⟩
  have h2 (y : Y) : P.cosine y * P.sine y * (1 - χ (P.cosine y * P.sine y)) ≤ ε₁ ∧
      ‖P.angleGradient y‖ ≤ 3 / 2 * q * χ (P.cosine y * P.sine y) + ε₁ := by
    have k1 := hχ1 (P.cosine y * P.sine y)
    have k2 := hP.cosine_mul_sine_nonneg y
    rcases lt_or_ge (P.cosine y * P.sine y) δ₁ with h0 | h0
    · obtain ⟨k3, k4⟩ := h2 y h0
      exact ⟨(mul_le_of_le_one_right k2 (by linarith)).trans k3, k4.trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) k1.1))⟩
    · rw [hχ2 _ h0, sub_self, mul_zero, mul_one]
      exact ⟨hε₁.le, (hag y).trans (le_add_of_nonneg_right hε₁.le)⟩
  have hχ' {m : ℕ} {P : CurveCopy Y g} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
      (hP : P.IsExchangeable Z f G) :
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => χ (P.cosine y * P.sine y) :=
    hχ.comp_contMDiff (hP.contMDiff_cosine.mul hP.contMDiff_sine)
  obtain ⟨C₁, h3⟩ := h.exists_pathMean_smul_le hP hP' hX hX' (hχ' hP) fun y h0 => by rw [h0, hχ0]
  obtain ⟨δ₂, ρ₀, hδ₂, h6⟩ := h4 (χ := fun y => 2 * (P.cosine y * P.sine y))
    (contMDiff_const.mul (hP.contMDiff_cosine.mul hP.contMDiff_sine)) (fun y h0 => by
      rw [h0, mul_zero, mul_zero]) (ε := ε₁ / (|C₁| + 1)) (by positivity)
  filter_upwards [h1, h3, h5, h.eventually_norm_rest_sub_le hP hP' hX hX' hε₁,
    hP'.eventually_pathMean_le (hχ' hP') (fun y h0 => by rw [h0, hχ0]) hε₁,
    eventually_ge_atTop ρ₀, eventually_ge_atTop (C₂ / δ₂), eventually_gt_atTop 0,
    h.eventually_isTestField_rest hP hP' hX hX', hP.eventually_isCompactPath_antilinearTerm hX]
    with ρ h1 h3 h5 h7 h8 h9 h10 h11 h12 h13 B hB V V' U U' F hV hV' hU hU' hF r hr
  have hc := h.hasCommonCores hP hP' hX hX' hB
  replace h1 := h1 0 (by norm_num) B hB V' hV'
  obtain ⟨h14, h3⟩ := h3 B hB V' hV'
  replace h3 := h3 0 (by norm_num) r hr
  replace h7 := h7 B hB V V' U U' F hV hV' hU hU' hF
  replace h8 := h8 r hr V' hV'
  replace h12 := h12 B hB V V' U U' F hV hV' hU hU' hF
  have h15 := h13 0 (by norm_num) V hV
  have h16 := h13 0 (by norm_num) _ h14
  replace h6 := h6 ρ _ _ _ h9 (hS.mono (h5 0 (by norm_num)) ((div_le_comm₀ h11 hδ₂).2 h10)) h14
  rw [mixedForm_zero, mixedSpinor_zero] at h1 h6 h15 h16
  rw [hessian, mixedForm_zero, mixedSpinor_zero] at h3
  have n1 := pathMean_nonneg (e := P'.frame) (f := V')
  have n2 := pathMean_nonneg (e := P'.frame) (f := P'.hessian (-1) r ρ V')
  generalize pathMean P'.frame (P'.hessian (-1) r ρ V') = N at h3 h8 n2
  -- the exchanged fields where both copies are mixed
  have h17 : IsCompactPath fun t z => χ (P'.cosine z * P'.sine z) • V' t z :=
    hV'.isCompactPath.of_eq_zero (((hχ' hP').continuous.comp continuous_snd).smul hV'.1.continuous)
      fun t y h0 => by rw [h0, smul_zero]
  have h18 : pathMean P'.frame (fun t z => χ (P'.cosine z * P'.sine z) • V' t z) ≤
      pathMean P'.frame (fun t y => P'.weight t y • V' t y) + ε₁ * (pathMean P'.frame V' + N) := by
    have k1 : IsCompactPath fun t z => P'.weight t z • V' t z :=
      hV'.isCompactPath.of_eq_zero (hθ'.smul hV'.1.continuous) fun t y h0 => by rw [h0, smul_zero]
    have k2 := pathMean_le_add P'.isFrame h17 k1
    refine k2.trans (add_le_add le_rfl (le_trans ?_ h8))
    refine ((hV'.isCompactPath.of_eq_zero (((continuous_const.sub hθ').mul
      ((hχ' hP').continuous.comp continuous_snd)).smul hV'.1.continuous) fun t y h0 => by
        rw [h0, smul_zero]).pathMean_le_mul P'.isFrame zero_le_one fun t y => ?_).trans_eq
          (one_mul _)
    have k3 := hχ1 (P'.cosine y * P'.sine y)
    rw [Real.norm_of_nonneg (le_max_right _ _), one_mul]
    refine max_le ?_ (norm_nonneg _)
    rw [norm_smul, norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg k3.1, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [le_abs_self (1 - P'.weight t y), le_abs_self (P'.weight t y),
      abs_nonneg (P'.weight t y)]
  have h19 : pathMean P.frame (fun t y => (P.weight t y * (2 * (P.cosine y * P.sine y))) •
      χ (P.cosine y * P.sine y) • P.exchangedField P' B V' t y) ≤
        pathMean P'.frame (fun t z => χ (P'.cosine z * P'.sine z) • V' t z) := by
    refine (hc.pathMean_le_mul h17 zero_le_one fun t y => ?_).trans_eq (one_mul _)
    rw [hc.mixedField_smul χ V' t y, one_mul, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have k1 := hP.cosine_mul_sine_nonneg y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine mul_le_one₀ (hθ1 t y) (by positivity) ?_
    nlinarith [sq_nonneg (P.cosine y - P.sine y), hP.sq_add_sq y]
  have hs : Continuous fun p : ℝ × Y => P.cosine p.2 * P.sine p.2 :=
    (hP.contMDiff_cosine.continuous.mul hP.contMDiff_sine.continuous).comp continuous_snd
  have h20 : IsCompactPath fun t y => P.weight t y • (P.rest ρ V F t y - (2 * P.sine y ^ 2) •
      antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V t y) := by
    have k1 : IsCompactPath fun t y => (2 * P.sine y ^ 2) • antilinearTerm P.isFrame P.field
        P.turn (-1) (P.form ρ) (P.spinor ρ) V t y :=
      h15.of_eq_zero ((continuous_const.mul ((hP.contMDiff_sine.continuous.comp
        continuous_snd).pow 2)).smul h15.1) fun t y h0 => by rw [h0, smul_zero]
    have k2 := h12.isCompactPath.sub k1
    exact k2.of_eq_zero (hθ.smul k2.1) fun t y h0 => by rw [h0, smul_zero]
  refine (pathMean_le_add P.isFrame h20 (h16.of_eq_zero ((hθ.mul (continuous_const.mul hs)).smul
    h16.1) fun t y h0 => by rw [h0, smul_zero])).trans ((add_le_add h6
      (hc.pathMean_le_mul (V' := fun t z => (3 / 2 * q * χ (P'.cosine z * P'.sine z) +
        (2 * C + 2) * ε₁) • V' t z) ?_ zero_le_one fun t y => ?_)).trans ?_)
  · exact hV'.isCompactPath.of_eq_zero (((continuous_const.mul ((hχ' hP').continuous.comp
      continuous_snd)).add continuous_const).smul hV'.1.continuous) fun t y h0 => by
        rw [h0, smul_zero]
  · have k0 := hc.mixedField_smul (fun x => 3 / 2 * q * χ x + (2 * C + 2) * ε₁) V' t y
    have k1 := hχ1 (P.cosine y * P.sine y)
    have k2 := hP.cosine_mul_sine_nonneg y
    have k3 : 0 ≤ 3 / 2 * q * χ (P.cosine y * P.sine y) + (2 * C + 2) * ε₁ :=
      add_nonneg (mul_nonneg (by positivity) k1.1) (by positivity)
    have k4 : ‖mixedField (blockDiagonal B) (fun a : Fin g × Bool => P.handle a.1 a.2)
        (fun a => P'.handle a.1 a.2) (fun t z => (3 / 2 * q * χ (P'.cosine z * P'.sine z) +
          (2 * C + 2) * ε₁) • V' t z) t y‖ = (3 / 2 * q * χ (P.cosine y * P.sine y) +
            (2 * C + 2) * ε₁) * ‖P.exchangedField P' B V' t y‖ := by
      rw [k0, norm_smul, Real.norm_of_nonneg k3]
      rfl
    rw [k4, Real.norm_of_nonneg (le_max_right _ _), one_mul]
    refine max_le ?_ (mul_nonneg k3 (norm_nonneg _))
    have k5 := h7 t y
    dsimp only at k5
    rw [sub_sub_eq_add_sub, add_sub_right_comm] at k5
    replace k5 := (norm_le_add_norm_add _ _).trans (add_le_add_left k5 _)
    obtain ⟨k6, k7⟩ := h2 y
    have k8 := norm_nonneg (P.exchangedField P' B V' t y)
    by_cases h0 : P.cosine y * P.sine y = 0
    · rw [hP.angleGradient_eq_zero h0, h0, norm_zero, mul_zero, mul_zero, add_zero, zero_mul,
        zero_smul, norm_zero, add_zero] at k5
      rw [norm_smul, le_antisymm k5 (norm_nonneg _), mul_zero]
      exact (sub_nonpos.2 (norm_nonneg _)).trans (mul_nonneg k3 k8)
    · have k9 := h1 t y h0
      rw [norm_smul, norm_turnPair (hc.dotProduct_self t (right_ne_zero_of_mul h0))
        (dotProduct_direction_self P.isFrame P.field (hc.field_ne_zero y)),
        Real.norm_of_nonneg (mul_nonneg zero_le_two k2)] at k5
      rw [h.antilinearTerm_smul hP hP' hX hX' hB hV' (hχ' hP) h0, norm_smul, norm_smul, norm_smul,
        norm_mul, Real.norm_of_nonneg (mul_nonneg zero_le_two k2), Real.norm_of_nonneg k1.1,
        mul_assoc, ← mul_sub]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
        (mul_le_of_le_one_left (mul_nonneg k3 k8) (hθ1 t y))
      have k10 := mul_le_mul k6 k9 (norm_nonneg _) hε₁.le
      have k11 : ε₁ * (P.cosine y * P.sine y) + ‖P.angleGradient y‖ ≤
          3 / 2 * q * χ (P.cosine y * P.sine y) + 2 * ε₁ := by
        have k12 : P.cosine y * P.sine y ≤ 1 := by
          nlinarith [sq_nonneg (P.cosine y - P.sine y), hP.sq_add_sq y]
        linarith [mul_le_of_le_one_right hε₁.le k12]
      have k12 := mul_le_mul_of_nonneg_right k11 k8
      linarith
  · have k1 : pathMean P'.frame (fun t z => (3 / 2 * q * χ (P'.cosine z * P'.sine z) +
        (2 * C + 2) * ε₁) • V' t z) ≤
          3 / 2 * q * pathMean P'.frame (fun t z => χ (P'.cosine z * P'.sine z) • V' t z) +
            (2 * C + 2) * ε₁ * pathMean P'.frame V' := by
      have k1 (c : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (hc : 0 ≤ c) :
          IsCompactPath (fun t z => c • V t z) ∧
            pathMean P'.frame (fun t z => c • V t z) ≤ c * pathMean P'.frame V :=
        ⟨hV.of_eq_zero (hV.1.const_smul c) fun t y h0 => by rw [h0, smul_zero],
          hV.pathMean_le_mul P'.isFrame hc fun t y => by
            rw [norm_smul, Real.norm_of_nonneg hc]⟩
      obtain ⟨k2, k3⟩ := k1 (3 / 2 * q) h17 (by positivity)
      obtain ⟨k4, k5⟩ := k1 ((2 * C + 2) * ε₁) hV'.isCompactPath (by positivity)
      simp only [add_smul, mul_smul (3 / 2 * q)]
      exact (k2.pathMean_add_le P'.isFrame k4).trans (add_le_add k3 k5)
    have k2 : ε₁ / (|C₁| + 1) * (C₁ * (pathMean P'.frame V' + N)) ≤
        ε₁ * (pathMean P'.frame V' + N) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg n1 n2)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hε₁.le
    have k3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε₁ / (|C₁| + 1) by positivity)
    have k4 := mul_le_mul_of_nonneg_left h19 hq
    have k5 := mul_le_mul_of_nonneg_left h18 (show 0 ≤ 5 / 2 * q by positivity)
    have k6 := mul_nonneg (show 0 ≤ (2 * C + 2) * ε₁ by positivity) n2
    rw [← hε₁', one_mul]
    linarith

/-- **Near the curve the rest of an exchange is small.** -/
theorem AreExchanged.eventually_pathMean_smul_rest_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop,
    ∀ B, P.Mixes B → ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), pathMean P.frame (fun t y => P.weight t y • P.rest ρ V F t y) ≤
        Z.exchange / Z.r * (pathMean P.frame (fun t y => P.weight t y • V t y) +
          pathMean P'.frame fun t y => P'.weight t y • V' t y) +
            ε * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
              pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V')) := by
  filter_upwards [hP.eventually_pathMean_antilinearTerm_le hX hθ hθ1 hε,
    h.eventually_pathMean_rest_sub_le hP hP' hX hX' hθ hθ1 hθ' hε,
    h.eventually_isTestField_rest hP hP' hX hX', hP.eventually_isCompactPath_antilinearTerm hX]
    with ρ h1 h2 h3 h4 B hB V V' U U' F hV hV' hU hU' hF r hr
  replace h1 := h1 r hr V hV
  replace h2 := h2 B hB V V' U U' F hV hV' hU hU' hF r hr
  replace h3 := h3 B hB V V' U U' F hV hV' hU hU' hF
  replace h4 := h4 0 (by norm_num) V hV
  rw [mixedForm_zero, mixedSpinor_zero] at h4
  have h5 : IsCompactPath fun t y => (2 * P.sine y ^ 2) • antilinearTerm P.isFrame P.field
      P.turn (-1) (P.form ρ) (P.spinor ρ) V t y :=
    h4.of_eq_zero ((continuous_const.mul ((hP.contMDiff_sine.continuous.comp
      continuous_snd).pow 2)).smul h4.1) fun t y h0 => by rw [h0, smul_zero]
  have h6 {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) :
      IsCompactPath fun t y => P.weight t y • V t y :=
    hV.of_eq_zero (hθ.smul hV.1) fun t y h0 => by rw [h0, smul_zero]
  have h7 := (h6 h5).pathMean_add_le P.isFrame (h6 (h3.isCompactPath.sub h5))
  simp only [← smul_add, add_sub_cancel] at h7
  have hq : 0 ≤ Z.exchange / (8 * Z.r) := (abs_nonneg _).trans (hP.abs_deriv_le 0).1
  have hq' : Z.exchange / Z.r = 8 * (Z.exchange / (8 * Z.r)) := by ring
  have h8 := mul_nonneg hq (pathMean_nonneg (e := P.frame) (f := fun t y => P.weight t y • V t y))
  have h9 := mul_nonneg hq
    (pathMean_nonneg (e := P'.frame) (f := fun t y => P'.weight t y • V' t y))
  rw [hq']
  linarith

end

/-- **The size of the rest of an exchange** of two copies of a three-manifold. -/
theorem AreExchanged.exists_rest_le (hf : IsProfile (1 / 2) f) {E E' : Fin g → Set ℂ} {K : ℝ}
    (hθ : P.curve.IsInner P.isFrame P.field K E P.weight)
    (hθ' : P'.curve.IsInner P'.isFrame P'.field K E' P'.weight) :
    ∃ (M : ℝ) (D : (ℝ → Y → ℝ) → ℝ), ∀ ε > 0, ∀ᶠ ρ in atTop, ∀ B, P.Mixes B →
      let B' s := (B s)ᵀ
      ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) → (∀ t, P'.Turns P B' t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      let T := P.rest ρ V F
      IsTestField univ T ∧ pathMean P.frame T ≤ M * (pathMean P.frame V + pathMean P'.frame V') ∧
      ∀ r ∈ Icc (0 : ℝ) (1 / 2),
        let W := pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
          pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V')
        (∃ T₀, IsConcentratedField P.frame P.curve.σ univ D ρ (M * W) T₀ ∧
          ∀ t y, P.weight t y • T₀ t y = P.weight t y • T t y) ∧
        pathMean P.frame (fun t y => P.weight t y • T t y) ≤ Z.exchange / Z.r *
          (pathMean P.frame (fun t y => P.weight t y • V t y) +
            pathMean P'.frame fun t y => P'.weight t y • V' t y) + ε * W ∧
        ∀ X, IsTestField univ X →
          |∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * ⟪T p.1 p.2, X p.1 p.2⟫
              ∂(volume.prod (frameVolume P.frame))| ≤
            ε * W * (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X)) := by
  obtain ⟨M, hM, h1⟩ := h.exists_pathMean_rest_le hP hP' hX hX'
  obtain ⟨M', D, h2⟩ := h.exists_isConcentratedField_rest hP hP' hX hX' hf fun t y =>
    hθ.le_weight
  refine ⟨max M M', fun χ => |D χ|, fun ε hε => ?_⟩
  filter_upwards [h1, h2, h.eventually_isTestField_rest hP hP' hX hX',
    h.eventually_pathMean_smul_rest_le hP hP' hX hX' hθ.hasBoundedDerivs.contMDiff.continuous
      (fun t y => abs_le.2 ⟨by linarith [(hθ.mem_Icc t y).1], (hθ.mem_Icc t y).2⟩)
        hθ'.hasBoundedDerivs.contMDiff.continuous hε,
    h.eventually_abs_integral_rest_le hP hP' hX hX' hθ hε]
    with ρ h1 h2 h3 h4 h5 B hB B' V V' U U' F hV hV' hU hU' hF T
  refine ⟨h3 B hB V V' U U' F hV hV' hU hU' hF, (h1 B hB V V' U U' F hV hV' hU hU' hF).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))), fun r hr => ?_⟩
  intro W
  refine ⟨?_, h4 B hB V V' U U' F hV hV' hU hU' hF r hr, h5 B hB V V' U U' F hV hV' hU hU' hF r hr⟩
  obtain ⟨T₀, h6, h7⟩ := h2 B hB V V' U U' F hV hV' hU hU' hF r hr
  exact ⟨T₀, h6.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (add_nonneg
    (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) (pathMean_nonneg _))
      (pathMean_nonneg _))), h7⟩

end CurveCopy

end SeibergWitten.VortexSurface
