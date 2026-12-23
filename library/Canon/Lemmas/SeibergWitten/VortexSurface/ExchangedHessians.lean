/-
The linearised Seiberg-Witten equations along a curve for exchanged fields.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangeRest

/-!
# The equations along a curve for exchanged fields

The fields over two copies of a three-manifold with holomorphic curves are exchanged by a complex
structure. The pairs of both copies are near each other along the curves. So the linearised
Seiberg-Witten equations for exchanged fields are bounded there by the equations for the fields
themselves, at any pair between those of both copies.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_pathMean_turns_le`: **the equations
  along a curve**, for fields and for exchanged fields.
-/

open Filter Manifold Matrix FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- Fields turned by a steady field are bounded. -/
theorem IsSteady.exists_norm_turnPair_le (hv : IsSteady e v)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hu0 : ∀ x, u x ≠ 0) :
    ∃ D, 0 ≤ D ∧ ∀ t y V, ‖turnPair (v t y) (direction he u y) V‖ ≤ D * ‖V‖ := by
  obtain ⟨C, hC⟩ := hv.exists_norm_le []
  refine ⟨1 + ‖imQCLM‖ * |C|, by positivity, fun t y V => ?_⟩
  have h1 : ‖imQ (v t y)‖ ≤ 1 + ‖imQCLM‖ * |C| :=
    ((imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hC t y).trans (le_abs_self C))
      (norm_nonneg _))).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : 1 ≤ 1 + ‖imQCLM‖ * |C| := le_add_of_nonneg_right (by positivity)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow,
    ← mul_pow]
  change ‖V.fst * imQ (v t y)‖ ^ 2 + ‖V.snd * imQ (direction he u y)‖ ^ 2 ≤ _
  rw [norm_mul, norm_mul, norm_imQ (dotProduct_direction_self he u (hu0 y)), mul_comm,
    mul_comm ‖V.snd‖]
  gcongr

end Turn

namespace CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {m m' : ℕ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}
  {P P' : CurveCopy Y g}

omit [T2Space Y] [CompactSpace Y] in
private theorem IsExchangeable.abs_le_one (hP : P.IsExchangeable Z f G) (y : Y) :
    |P.cosine y| ≤ 1 ∧ |P.sine y| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← sq_le_one_iff_abs_le_one]
  constructor <;> linarith [hP.sq_add_sq y, sq_nonneg (P.sine y), sq_nonneg (P.cosine y)]

omit [T2Space Y] [CompactSpace Y] in
/-- The pairs between those of both copies are near each other along the curve. -/
private theorem IsExchangeable.eventually_norm_sub_le_one (hP : P.IsExchangeable Z f G) :
    ∀ᶠ ρ in atTop, ∀ t y, (t, y) ∈ P.curve.Ω →
      |P.cosine y| * ‖P.form' ρ t y - P.form ρ t y‖ ≤ 1 ∧
        |P.cosine y| * ‖P.spinor' ρ t y - P.spinor ρ t y‖ ≤ 1 := by
  obtain ⟨Z₀, b, Start, C, hS, -, -, -, h1⟩ := hP.exists_start
  have h2 : ∀ᶠ ρ in atTop, C / ρ ≤ 1 / 4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by norm_num)
  filter_upwards [h1, h2, hP.eventually_norm_sub_le zero_lt_one] with ρ h1 h2 h3 t y hy
  have hc := (hP.abs_le_one y).1
  by_cases hs : P.sine y = 0
  · have h4 := (hS.isNear (h1 0 (by norm_num))).norm_sub_le (t, y) hy
    have h5 := (hS.isNear (h1 (1 / 2) (by norm_num))).norm_sub_le (t, y) hy
    have h6 := hP.sq_add_sq y
    rw [hs, zero_pow two_ne_zero, add_zero] at h6
    have h7 : |P.cosine y| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h6, one_pow]
    rw [h7, one_mul, one_mul]
    have h8 (a b q : ℍ[ℝ]) (h4 : ‖a - q‖ ≤ C / ρ)
        (h5 : ‖a + (1 / 2 * P.cosine y ^ 2) • b - q‖ ≤ C / ρ) : ‖b‖ ≤ 1 := by
      have h9 : b = (2 : ℝ) • ((a + (1 / 2 * P.cosine y ^ 2) • b - q) - (a - q)) := by
        rw [h6]
        module
      rw [h9, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [norm_sub_le (a + (1 / 2 * P.cosine y ^ 2) • b - q) (a - q)]
    simp only [mixedForm, mixedSpinor, zero_mul, zero_smul, add_zero] at h4 h5
    exact ⟨h8 _ _ _ h4.1 h5.1, h8 _ _ _ h4.2 h5.2⟩
  · by_cases h0 : P.cosine y = 0
    · simp [h0]
    · exact ⟨mul_le_one₀ hc (norm_nonneg _) (h3 t y h0 hs).1,
        mul_le_one₀ hc (norm_nonneg _) (h3 t y h0 hs).2⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The linearised equations at the pairs between those of both copies, along the curve. -/
theorem IsExchangeable.eventually_norm_hessian_le (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
    ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V t y, (t, y) ∈ P.curve.Ω →
      ‖P.hessian (-1) 0 ρ V t y‖ ≤ ‖P.hessian (-1) r ρ V t y‖ + ‖V t y‖ := by
  filter_upwards [hP.eventually_norm_sub_le_one] with ρ h1 r hr V t y hy
  have hc := (hP.abs_le_one y).1
  have h2 := norm_pathHessian_sub_le (he := P.isFrame) (A := P.mixedForm 0 ρ)
    (φ := P.mixedSpinor 0 ρ) hX.isCurveSetting.field_ne_zero (.inr rfl) (P.mixedForm r ρ)
      (P.mixedSpinor r ρ) V t y
  have h3 (a b : ℍ[ℝ]) (h : |P.cosine y| * ‖b‖ ≤ 1) :
      ‖a + (0 * P.cosine y ^ 2) • b - (a + (r * P.cosine y ^ 2) • b)‖ ≤ 1 / 2 := by
    have h4 : a + (0 * P.cosine y ^ 2) • b - (a + (r * P.cosine y ^ 2) • b) =
        -((r * P.cosine y ^ 2) • b) := by module
    rw [h4, norm_neg, norm_smul, norm_mul, Real.norm_of_nonneg hr.1, norm_pow, Real.norm_eq_abs,
      sq, mul_assoc, mul_assoc]
    have h5 := mul_le_one₀ hc (by positivity) h
    have h6 : 0 ≤ |P.cosine y| * (|P.cosine y| * ‖b‖) := by positivity
    nlinarith [hr.1, hr.2]
  have h4 := h3 (P.form ρ t y) _ (h1 t y hy).1
  have h5 := h3 (P.spinor ρ t y) _ (h1 t y hy).2
  have h6 : (‖P.mixedSpinor 0 ρ t y - P.mixedSpinor r ρ t y‖ +
      ‖P.mixedForm 0 ρ t y - P.mixedForm r ρ t y‖) * ‖V t y‖ ≤ 1 * ‖V t y‖ := by
    gcongr
    exact (add_le_add h5 h4).trans_eq (by norm_num)
  have h7 := norm_sub_norm_le (P.hessian (-1) 0 ρ V t y) (P.hessian (-1) r ρ V t y)
  rw [one_mul] at h6
  exact sub_le_iff_le_add'.1 (h7.trans (h2.trans h6))

variable {B : Bool → Matrix (Fin g) (Fin g) ℝ}

/-- **Turned fields.** -/
theorem IsExchangeable.exists_pathMean_turn_le (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {χ : ℝ → Y → ℝ} (hχ : ∀ t y, χ t y ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ t y, (t, y) ∉ P.curve.Ω → χ t y = 0) : ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop,
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V, IsTestField univ V →
        pathMean P.frame (fun t y => χ t y • P.hessian (-1) 0 ρ (fun t y => P.sine y •
          turnPair (P.turn t y) (direction P.isFrame P.field y) (V t y)) t y) ≤
            pathMean P.frame (P.hessian (-1) r ρ V) + C * pathMean P.frame V := by
  obtain ⟨C, hC, h1⟩ := hP.exists_norm_antilinearTerm_le
  obtain ⟨D, hD, h2⟩ := hP.isSteady_turn.exists_norm_turnPair_le P.isFrame
    hX.isCurveSetting.field_ne_zero
  refine ⟨1 + 2 * C + |Z.exchange / (8 * Z.r)| * D, by positivity, ?_⟩
  filter_upwards [h1, hP.eventually_norm_hessian_le hX, hP.eventually_isTestField_hessian hX]
    with ρ h1 h3 h4 r hr V hV
  rw [← one_mul (pathMean P.frame (P.hessian _ _ _ _))]
  refine (h4 r hr (-1) V hV).pathMean_le_add P.isFrame hV zero_le_one (by positivity) fun t y => ?_
  by_cases hy : (t, y) ∈ P.curve.Ω
  · have hs := (hP.abs_le_one y).2
    have h5 := pathHessian_smul (he := P.isFrame) (u := P.field) (s := -1) (A := P.mixedForm 0 ρ)
      (φ := P.mixedSpinor 0 ρ) (f := fun _ => P.sine) (V := fun t y => turnPair (P.turn t y)
        (direction P.isFrame P.field y) (V t y))
      ((hP.contMDiff_sine.comp contMDiff_snd).mdifferentiable (by simp) (t, y))
      (mdifferentiableAt_turnPair hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero
        hP.isSteady_turn.contMDiff (hV.1.mdifferentiable (by simp) (t, y)))
    have h6 : pathGradient P.frame (fun _ => P.sine) t y =
        pathGradient P.frame (fun _ => P.sine) 0 y := by
      simp only [pathGradient, pathDeriv, deriv_const]
    have h7 : |P.sine y| * ‖pathHessian P.isFrame P.field (-1) (P.mixedForm 0 ρ)
        (P.mixedSpinor 0 ρ) (fun t y => turnPair (P.turn t y) (direction P.isFrame P.field y)
          (V t y)) t y‖ ≤ 2 * (C * ‖V t y‖) + ‖P.hessian (-1) 0 ρ V t y‖ := by
      by_cases hy0 : P.sine y = 0
      · rw [hy0, abs_zero, zero_mul]
        positivity
      · exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans
          ((norm_pathHessian_turnPair_le hX.isCurveSetting.field_ne_zero
            (hP.dotProduct_self hy0 t).2 _ _ V).trans (add_le_add
              (mul_le_mul_of_nonneg_left (h1 0 (by norm_num) V hV t y hy0) zero_le_two) le_rfl))
    have h8 := mul_le_mul ((hP.norm_gradient_le y).2.trans (le_abs_self _)) (h2 t y (V t y))
      (norm_nonneg _) (abs_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg (hχ t y).1, one_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ t y).2).trans ?_
    change ‖pathHessian _ _ _ _ _ _ _ _‖ ≤ _
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_pathSymbol (.inr rfl), h6, Real.norm_eq_abs]
    linarith [h3 r hr V t y hy]
  · rw [hχ0 t y hy, zero_smul, norm_zero]
    positivity

/-- **Exchanged fields.** -/
theorem AreExchanged.exists_pathMean_exchange_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {χ : ℝ → Y → ℝ} (hχs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχ : ∀ t y, χ t y ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ t y, (t, y) ∉ P.curve.Ω → χ t y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ B, P.Mixes B → ∀ V',
      IsTestField univ V' → pathMean P.frame (fun t y => χ t y • P.hessian (-1) 0 ρ
        (fun t y => P.cosine y • P.exchangedField P' B V' t y) t y) ≤
          pathMean P'.frame (P'.hessian (-1) r ρ V') + C * pathMean P'.frame V' := by
  refine ⟨2 + |Z.exchange / (8 * Z.r)|, by positivity, ?_⟩
  filter_upwards [hP.eventually_norm_sub_le_one, hP.eventually_isTestField_hessian hX,
    hP'.eventually_isTestField_hessian hX'] with ρ h1 h2 h3 r hr B hB V' hV'
  have hc := h.hasCommonCores hP hP' hX hX' hB
  -- the pairs of the second copy in the cores of the first one
  let a (A A' : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) := A' t y + (r * P.cosine y ^ 2) • (A t y - A' t y)
  have hab {i k : Fin g × Bool} (hik : blockDiagonal B i k ≠ 0) (t : ℝ)
      (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ (P.handle i.1 i.2).source)
      (h0 : P.cosine (P.handle i.1 i.2 p) ≠ 0) : P'.mixedForm r ρ t (P'.handle k.1 k.2 p) =
        a (P.form ρ) (P.form' ρ) t (P.handle i.1 i.2 p) ∧
      P'.mixedSpinor r ρ t (P'.handle k.1 k.2 p) =
        a (P.spinor ρ) (P.spinor' ρ) t (P.handle i.1 i.2 p) := by
    rw [blockDiagonal_apply] at hik
    obtain ⟨hs, hik⟩ := ite_ne_right_iff.1 hik
    obtain ⟨-, h4, -, -, h5⟩ := h.eq (hB.mixed hik) hp
    obtain ⟨h5, h6, h7, h8⟩ := h5 h0 ρ t
    rw [← hs]
    simp only [mixedForm, mixedSpinor, a, h4, h5, h6, h7, h8, neg_sq, and_self]
  let W := P.exchangedField P' B V'
  let F := P.exchangedField P' B (P'.hessian (-1) r ρ V')
  have i1 : IsTestField univ fun t y => P.cosine y • W t y :=
    hc.isTestField_smul_mixedField hV' hP.contMDiff_cosine hc.tsupport_subset
  have i2 : IsTestField univ fun t y => P.cosine y • F t y :=
    hc.isTestField_smul_mixedField (h3 r hr (-1) V' hV') hP.contMDiff_cosine hc.tsupport_subset
  have i3 := h2 0 (by norm_num) (-1) _ i1
  have i4 : IsTestField univ fun t y => χ t y • (P.hessian (-1) 0 ρ
      (fun t y => P.cosine y • W t y) t y - P.cosine y • F t y) :=
    (i3.sub i2).of_eq_zero (hχs.smul (i3.sub i2).1) fun t y h => by rw [h, smul_zero]
  have h4 : pathMean P.frame (fun t y => P.cosine y • F t y) ≤
      1 * pathMean P'.frame (P'.hessian (-1) r ρ V') :=
    hc.pathMean_le_mul (h3 r hr (-1) V' hV').isCompactPath zero_le_one fun t y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hP.abs_le_one y).1 (norm_nonneg _)
  have h5 : pathMean P.frame (fun t y => χ t y • (P.hessian (-1) 0 ρ
      (fun t y => P.cosine y • W t y) t y - P.cosine y • F t y)) ≤
        (2 + |Z.exchange / (8 * Z.r)|) * pathMean P'.frame V' :=
    hc.pathMean_le_mul hV'.isCompactPath (by positivity) fun t y => by
      change _ ≤ _ * ‖W t y‖
      by_cases hy : (t, y) ∈ P.curve.Ω
      · rw [norm_smul, Real.norm_of_nonneg (hχ t y).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hχ t y).2).trans ?_
        by_cases hy' : y ∈ tsupport P.cosine
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.tsupport_subset hy')
          have h5 := pathHessian_smul (he := P.isFrame) (u := P.field) (s := -1)
            (A := P.mixedForm 0 ρ) (φ := P.mixedSpinor 0 ρ) (f := fun _ => P.cosine) (V := W)
            ((hP.contMDiff_cosine.comp contMDiff_snd).mdifferentiable (by simp) (t, y))
            ((hc.contMDiffAt_mixedField hV'.1 t hi).mdifferentiableAt (by simp))
          have h6 : P.cosine y • pathHessian P.isFrame P.field (-1) (a (P.form ρ) (P.form' ρ))
              (a (P.spinor ρ) (P.spinor' ρ)) W t y = P.cosine y • F t y := by
            by_cases h0 : P.cosine y = 0
            · rw [h0, zero_smul, zero_smul]
            · exact congrArg (P.cosine y • ·) (hc.pathHessian_mixedField hab (-1) t (U := V')
                (fun k z _ => hV'.1.mdifferentiable (by simp) (t, z)) hi h0)
          have h7 := norm_pathHessian_sub_le (he := P.isFrame) (A := P.mixedForm 0 ρ)
            (φ := P.mixedSpinor 0 ρ) hX.isCurveSetting.field_ne_zero (.inr rfl)
            (a (P.form ρ) (P.form' ρ)) (a (P.spinor ρ) (P.spinor' ρ)) W t y
          have h8 : pathGradient P.frame (fun _ => P.cosine) t y =
              pathGradient P.frame (fun _ => P.cosine) 0 y := by
            simp only [pathGradient, pathDeriv, deriv_const]
          have h9 := (hP.norm_gradient_le y).1.trans (le_abs_self _)
          have h10 (A A' : ℍ[ℝ]) (h : |P.cosine y| * ‖A' - A‖ ≤ 1) : |P.cosine y| *
              ‖A + (0 * P.cosine y ^ 2) • (A' - A) - (A' + (r * P.cosine y ^ 2) • (A - A'))‖ ≤
                1 := by
            have h11 : A + (0 * P.cosine y ^ 2) • (A' - A) - (A' + (r * P.cosine y ^ 2) •
                (A - A')) = (r * P.cosine y ^ 2 - 1) • (A' - A) := by module
            rw [h11, norm_smul, mul_left_comm]
            refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) (by positivity) h <;>
              nlinarith [hr.1, hr.2, hP.sq_add_sq y, sq_nonneg (P.sine y), sq_nonneg (P.cosine y)]
          have h11 := h10 _ _ (h1 t y hy).1
          have h12 := h10 _ _ (h1 t y hy).2
          have h13 : P.hessian (-1) 0 ρ (fun t y => P.cosine y • W t y) t y - P.cosine y • F t y =
              P.cosine y • (pathHessian P.isFrame P.field (-1) (P.mixedForm 0 ρ)
                (P.mixedSpinor 0 ρ) W t y - pathHessian P.isFrame P.field (-1)
                  (a (P.form ρ) (P.form' ρ)) (a (P.spinor ρ) (P.spinor' ρ)) W t y) +
              pathSymbol (-1) (pathGradient P.frame (fun _ => P.cosine) 0 y) (W t y) := by
            rw [smul_sub, ← h8]
            refine (congrArg₂ (· - ·) h5 h6.symm).trans ?_
            exact add_sub_right_comm _ _ _
          rw [h13]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_pathSymbol (.inr rfl), Real.norm_eq_abs, add_mul]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))
          refine (mul_le_mul_of_nonneg_left h7 (abs_nonneg _)).trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [mul_add]
          exact (add_le_add h12 h11).trans_eq one_add_one_eq_two
        · have h4 := notMem_tsupport_iff_eventuallyEq.1 hy'
          have h5 : P.hessian (-1) 0 ρ (fun t y => P.cosine y • W t y) t y =
              P.hessian (-1) 0 ρ (fun _ _ => 0) t y := pathHessian_congr <| by
            filter_upwards [continuous_snd.continuousAt.eventually h4] with p hp
            rw [hp, Pi.zero_apply, zero_smul]
          have h6 := pathHessian_sub (he := P.isFrame) (u := P.field) (s := -1)
            (A := P.mixedForm 0 ρ) (φ := P.mixedSpinor 0 ρ) (V := fun _ _ => (0 : SpinorPair))
            (W := fun _ _ => 0) (t := t) (y := y) mdifferentiableAt_const mdifferentiableAt_const
          simp only [sub_self] at h6
          rw [h5, h4.self_of_nhds, Pi.zero_apply, zero_smul, sub_zero]
          refine (congrArg norm h6).trans_le ?_
          rw [norm_zero]
          positivity
      · rw [hχ0 t y hy, zero_smul, norm_zero]
        positivity
  have h6 := i2.pathMean_le_add P.isFrame i4 zero_le_one zero_le_one (F := fun t y => χ t y •
      P.hessian (-1) 0 ρ (fun t y => P.cosine y • W t y) t y) fun t y => by
    rw [one_mul, one_mul]
    have h7 : χ t y • P.hessian (-1) 0 ρ (fun t y => P.cosine y • W t y) t y =
        χ t y • P.cosine y • F t y + χ t y • (P.hessian (-1) 0 ρ
          (fun t y => P.cosine y • W t y) t y - P.cosine y • F t y) := by
      rw [← smul_add, add_sub_cancel]
    rw [h7]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, Real.norm_of_nonneg (hχ t y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ t y).2
  linarith

/-- **The linearised equations along the curve**, for fields and for exchanged fields. -/
theorem AreExchanged.exists_pathMean_turns_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {χ : ℝ → Y → ℝ} (hχs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχ : ∀ t y, χ t y ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ t y, (t, y) ∉ P.curve.Ω → χ t y = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ B, P.Mixes B → ∀ V V' U,
      IsTestField univ V → IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
        pathMean P.frame (fun t y => χ t y • P.hessian (-1) 0 ρ V t y) ≤
          pathMean P.frame (P.hessian (-1) r ρ V) + pathMean P.frame V ∧
        pathMean P.frame (fun t y => χ t y • P.hessian (-1) 0 ρ U t y) ≤
          pathMean P.frame (P.hessian (-1) r ρ V) + pathMean P'.frame (P'.hessian (-1) r ρ V') +
            C * (pathMean P.frame V + pathMean P'.frame V') := by
  obtain ⟨C, hC, h1⟩ := hP.exists_pathMean_turn_le hX hχ hχ0
  obtain ⟨C', hC', h2⟩ := h.exists_pathMean_exchange_le hP hP' hX hX' hχs hχ hχ0
  refine ⟨max C C', by positivity, ?_⟩
  filter_upwards [h1, h2, hP.eventually_norm_hessian_le hX, hP.eventually_isTestField_hessian hX]
    with ρ h1 h2 h3 h4 r hr B hB V V' U hV hV' hU
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hc := h.hasCommonCores hP hP' hX hX' hB
  constructor
  · rw [← one_mul (pathMean P.frame (P.hessian _ _ _ _)), ← one_mul (pathMean P.frame V)]
    refine (h4 r hr (-1) V hV).pathMean_le_add P.isFrame hV zero_le_one zero_le_one fun t y => ?_
    rw [one_mul, one_mul]
    by_cases hy : (t, y) ∈ P.curve.Ω
    · rw [norm_smul, Real.norm_of_nonneg (hχ t y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ t y).2).trans (h3 r hr V t y hy)
    · rw [hχ0 t y hy, zero_smul, norm_zero]
      positivity
  · let U₁ (t : ℝ) (y : Y) := P.sine y • turnPair (P.turn t y) (direction P.isFrame P.field y)
      (V t y)
    let U₂ (t : ℝ) (y : Y) := P.cosine y • P.exchangedField P' B V' t y
    have h5 : U = fun t y => U₁ t y - U₂ t y := funext₂ fun t y => hP.turns_iff.1 (hU t) y
    have i2 : IsTestField univ U₂ :=
      hc.isTestField_smul_mixedField hV' hP.contMDiff_cosine hc.tsupport_subset
    have i1 : IsTestField univ U₁ := by
      convert (h.isTestField_of_turns hP hP' hX hX' hB hV hV' hU).sub (i2.smul (-1)) using 3
      rw [h5]
      module
    have i3 {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
        IsTestField univ fun t y => χ t y • P.hessian (-1) 0 ρ U t y :=
      (h4 0 h0 (-1) U hU).of_eq_zero (hχs.smul (h4 0 h0 (-1) U hU).1) fun t y h => by
        rw [h, smul_zero]
    have h6 := (i3 i1).pathMean_le_add P.isFrame (i3 i2) zero_le_one zero_le_one
      (F := fun t y => χ t y • P.hessian (-1) 0 ρ U t y) fun t y => by
        have h6 := pathHessian_sub (he := P.isFrame) (u := P.field) (s := -1)
          (A := P.mixedForm 0 ρ) (φ := P.mixedSpinor 0 ρ) (V := U₁) (W := U₂)
          (i1.1.mdifferentiable (by simp) (t, y)) (i2.1.mdifferentiable (by simp) (t, y))
        rw [one_mul, one_mul, h5]
        refine (congrArg (fun x => ‖χ t y • x‖) h6).trans_le ?_
        rw [smul_sub]
        exact norm_sub_le _ _
    have h7 := mul_le_mul_of_nonneg_right (le_max_left C C') (pathMean_nonneg (e := P.frame) V)
    have h8 := mul_le_mul_of_nonneg_right (le_max_right C C') (pathMean_nonneg (e := P'.frame) V')
    linarith [h1 r hr V hV, h2 r hr B hB V' hV']

end CurveCopy

end SeibergWitten.VortexSurface
