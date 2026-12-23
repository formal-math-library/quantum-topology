/-
What an exchange of two three-manifolds adds to the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedNorms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTests
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoefficients

/-!
# The rest of an exchange

The fields over two copies of a three-manifold with holomorphic curves are exchanged by a complex
structure. It nearly anticommutes with the linearised Seiberg-Witten equations. Here we compute the
rest: it consists of the terms that are not complex linear, and of terms of the other copy where
both copies are mixed.

## Main definitions

* `SeibergWitten.VortexSurface.CurveCopy.angleGradient`: the derivative of the angle by which the
  fields are exchanged.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.rest_eq`: **the rest of an exchange.**
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_pathMean_rest_le`: it is bounded.
-/

open Filter Manifold Matrix FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open private turnPair_add turnPair_smul from Canon.Lemmas.SeibergWitten.VortexSurface.PairTurn
open private fieldTerm_smul_smul from
  Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTests

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The terms that are not complex linear are of order zero. -/
theorem antilinearTerm_smul {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2) {s t : ℝ}
    {y : Y} (hv1 : v t y ⬝ᵥ v t y = 1) {A φ : ℝ → Y → ℍ[ℝ]} {f : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y)) : antilinearTerm he u v s A φ (fun t y => f t y • V t y) t y =
        f t y • antilinearTerm he u v s A φ V t y := by
  have h1 (q : ℍ[ℝ]) (V : SpinorPair) : pathSymbol s q (turnPair (v t y) (direction he u y) V) =
    turnPair (v t y) (direction he u y) (pathSymbol s q V) :=
    pair_ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
  rw [antilinearTerm, antilinearTerm, pathHessian_smul hf hV]
  simp only [turnPair_smul]
  rw [pathHessian_smul hf (mdifferentiableAt_turnPair hu hu0 hv hV), turnPair_add, turnPair_smul,
    h1, turnPair_turnPair hv1 (dotProduct_direction_self he u (hu0 y))]
  module

end

namespace CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {P P' : CurveCopy Y g}
  {Z : StripSize g} {f : ℂ → ℝ} {m m' : ℕ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem mixedForm_zero (P : CurveCopy Y g) (ρ : ℝ) : P.mixedForm 0 ρ = P.form ρ := by
  ext t y : 2
  simp [mixedForm]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem mixedSpinor_zero (P : CurveCopy Y g) (ρ : ℝ) : P.mixedSpinor 0 ρ = P.spinor ρ := by
  ext t y : 2
  simp [mixedSpinor]

/-- The derivative of the angle by which the fields of both copies are exchanged. -/
def angleGradient (P : CurveCopy Y g) (y : Y) : ℍ[ℝ] :=
  P.cosine y • pathGradient P.frame (fun _ => P.sine) 0 y -
    P.sine y • pathGradient P.frame (fun _ => P.cosine) 0 y

/-- The angle does not change where only one copy counts. -/
theorem IsExchangeable.angleGradient_eq_zero (hP : P.IsExchangeable Z f G) {y : Y}
    (h0 : P.cosine y * P.sine y = 0) : P.angleGradient y = 0 := by
  have h1 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.2) (0, y) :=
    (hf.comp contMDiff_snd).mdifferentiable (by simp) _
  have h2 := pathGradient_mul (e := P.frame) (f := fun _ => P.cosine) (g := fun _ => P.sine)
    (h1 hP.contMDiff_cosine) (h1 hP.contMDiff_sine)
  have h3 : IsLocalMin (fun y => P.cosine y * P.sine y) y :=
    .of_forall fun z => h0.trans_le (hP.cosine_mul_sine_nonneg z)
  have h4 : pathGradient P.frame (fun _ y => P.cosine y * P.sine y) 0 y = 0 := by
    have h5 (i : Fin 3) : frameDeriv P.frame i (fun y => P.cosine y * P.sine y) y = 0 := by
      rw [frameDeriv, h3.mfderiv_eq_zero', _root_.zero_apply]
      rfl
    simp only [pathGradient_eq, h5, deriv_const]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h4] at h2
  rcases mul_eq_zero.1 h0 with h5 | h5
  · rw [h5, zero_smul, zero_add] at h2
    rw [angleGradient, h5, zero_smul, ← h2, sub_zero]
  · rw [h5, zero_smul, add_zero] at h2
    rw [angleGradient, h5, zero_smul, ← h2, sub_zero]

/-- The angle is smooth. -/
theorem IsExchangeable.contMDiff_angleGradient (hP : P.IsExchangeable Z f G) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P.angleGradient := by
  have h1 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => pathGradient P.frame (fun _ => f) 0 y := by
    have h2 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
      contMDiff_const.prodMk contMDiff_id
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.2 :=
      hf.comp contMDiff_snd
    have h4 := contMDiff_pathGradient (c := fun _ => f) P.isFrame h3
    have h5 := h4.comp h2
    exact h5
  have h2 := contMDiff_bilin (.lsmul ℝ ℝ) hP.contMDiff_cosine (h1 hP.contMDiff_sine)
  have h3 := contMDiff_bilin (.lsmul ℝ ℝ) hP.contMDiff_sine (h1 hP.contMDiff_cosine)
  exact h2.sub h3

/-- The angle changes slowly. -/
theorem IsExchangeable.norm_angleGradient_le (hP : P.IsExchangeable Z f G) (y : Y) :
    ‖P.angleGradient y‖ ≤ 3 / 2 * (Z.exchange / (8 * Z.r)) := by
  obtain ⟨h1, h2⟩ := hP.norm_gradient_le y
  have h3 := hP.sq_add_sq y
  have h4 : |P.cosine y| + |P.sine y| ≤ 3 / 2 := by
    rw [← sq_abs, ← sq_abs (P.sine y)] at h3
    nlinarith [sq_nonneg (|P.cosine y| - |P.sine y|), abs_nonneg (P.cosine y),
      abs_nonneg (P.sine y)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h5 := (norm_nonneg _).trans h1
  nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (P.cosine y)),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (P.sine y)), mul_le_mul_of_nonneg_right h4 h5]

/-- Where the product of the factors is small, the angle nearly does not change. -/
theorem IsExchangeable.exists_norm_angleGradient_le [CompactSpace Y] (hP : P.IsExchangeable Z f G)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y, P.cosine y * P.sine y < δ →
      P.cosine y * P.sine y ≤ ε ∧ ‖P.angleGradient y‖ ≤ ε := by
  have h1 : IsCompact {y | ε ≤ ‖P.angleGradient y‖} :=
    (isClosed_le continuous_const hP.contMDiff_angleGradient.continuous.norm).isCompact
  have h2 : ContinuousOn (fun y => P.cosine y * P.sine y) {y | ε ≤ ‖P.angleGradient y‖} :=
    (hP.contMDiff_cosine.continuous.mul hP.contMDiff_sine.continuous).continuousOn
  obtain ⟨δ, hδ, h3⟩ := h1.exists_forall_le' h2 (a := 0) fun y hy =>
    (hP.cosine_mul_sine_nonneg y).lt_of_ne' fun h0 => by
      rw [mem_ofPred, hP.angleGradient_eq_zero h0, norm_zero] at hy
      exact hε.not_ge hy
  refine ⟨min ε δ, lt_min hε hδ, fun y hy => ⟨(hy.trans_le (min_le_left _ _)).le, ?_⟩⟩
  by_contra h4
  exact (hy.trans_le (min_le_right _ _)).not_ge (h3 y (not_le.1 h4).le)

/-- Where the fields are turned, the terms that are not complex linear are bounded. -/
theorem IsExchangeable.exists_norm_antilinearTerm_le (hP : P.IsExchangeable Z f G) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V, IsTestField univ V → ∀ t y,
      P.sine y ≠ 0 → ‖antilinearTerm P.isFrame P.field P.turn (-1) (P.mixedForm r ρ)
        (P.mixedSpinor r ρ) V t y‖ ≤ C * ‖V t y‖ := by
  obtain ⟨Z₀, b, Start, C, h1, -, -, h2, h3⟩ := hP.exists_start
  obtain ⟨K, δ, ρ₀, hδ, h4⟩ := h2.exists_norm_le
  refine ⟨|K|, abs_nonneg _, ?_⟩
  filter_upwards [h3, eventually_ge_atTop ρ₀, eventually_ge_atTop (C / δ), eventually_gt_atTop 0]
    with ρ h3 h5 h6 h7 r hr V hV t y hy
  exact (h4 ρ _ _ V h5 (h1.mono (h3 r hr) ((div_le_comm₀ h7 hδ).2 h6)) hV t y hy).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

variable (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')

include h hP hP' hX hX'

/-- **The rest of an exchange**: the terms that are not complex linear, and terms of the other copy
where both copies are mixed. -/
theorem AreExchanged.rest_eq {B : Bool → Matrix (Fin g) (Fin g) ℝ} (hB : P.Mixes B)
    {V V' U U' F : ℝ → Y → SpinorPair} {ρ : ℝ}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V' p.1 p.2)
    (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t))
    (hU' : ∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t))
    (hF : ∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) (t : ℝ)
    (y : Y) :
    let L := antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ)
    let J := turnPair (P.turn t y) (direction P.isFrame P.field y)
    let W := P.exchangedField P' B V'
    P.rest ρ V F t y = (2 * P.sine y ^ 2) • L V t y +
      ((P.cosine y * P.sine y) • (fieldTerm (-1) (direction P.isFrame P.field y)
        (P.form' ρ t y - P.form ρ t y) (P.spinor' ρ t y - P.spinor ρ t y) (J (W t y)) -
          (2 : ℝ) • J (L W t y)) + pathSymbol (-1) (P.angleGradient y) (J (W t y))) := by
  intro L J W
  have hc := h.hasCommonCores hP hP' hX hX' hB
  have hab {a b : Fin g × Bool} (h0 : blockDiagonal B a b ≠ 0) (t : ℝ)
      (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ (P.handle a.1 a.2).source)
      (hc : P.cosine (P.handle a.1 a.2 x) ≠ 0) :
      P'.form ρ t (P'.handle b.1 b.2 x) = P.form' ρ t (P.handle a.1 a.2 x) ∧
        P'.spinor ρ t (P'.handle b.1 b.2 x) = P.spinor' ρ t (P.handle a.1 a.2 x) := by
    obtain ⟨i, s⟩ := a
    obtain ⟨j, s'⟩ := b
    rw [blockDiagonal_apply'] at h0
    split_ifs at h0 with h1
    · subst h1
      obtain ⟨h2, h3, -⟩ := (h.eq (hB.mixed h0) hx).2.2.2.2 hc ρ t
      exact ⟨h2.symm, h3.symm⟩
    · exact absurd rfl h0
  have h1 (f : Y → ℝ) : pathGradient P.frame (fun _ => f) t y =
      pathGradient P.frame (fun _ => f) 0 y := by
    rw [pathGradient_eq, pathGradient_eq, deriv_const, deriv_const]
  have e2 : U = fun t y => P.sine y • turnPair (P.turn t y) (direction P.isFrame P.field y)
      (V t y) - P.cosine y • W t y := funext₂ fun t y => hP.turns_iff.1 (hU t) y
  have e3 : U' = fun t y => P'.sine y • turnPair (P'.turn t y) (direction P'.isFrame P'.field y)
      (V' t y) - P'.cosine y • mixedField (blockDiagonal B)ᵀ (fun a : Fin g × Bool =>
        P'.handle a.1 a.2) (fun a => P.handle a.1 a.2) V t y := by
    rw [blockDiagonal_transpose]
    exact funext₂ fun t y => hP'.turns_iff.1 (hU' t) y
  have e1 : pathHessian P.isFrame P.field (-1) (P.form ρ) (P.spinor ρ) V t y +
      (P.sine y • J (pathHessian P.isFrame P.field (-1) (P.form ρ) (P.spinor ρ) U t y) -
        P.cosine y • P.exchangedField P' B
          (pathHessian P'.isFrame P'.field (-1) (P'.form ρ) (P'.spinor ρ) U') t y) =
      exchangeDefect P.isFrame P.field P.turn P.cosine P.sine (-1) (P.form ρ) (P.spinor ρ) V W
        t y - P.cosine y • fieldTerm (-1) (direction P.isFrame P.field y)
          (P.form' ρ t y - P.form ρ t y) (P.spinor' ρ t y - P.spinor ρ t y)
            (P.cosine y • V t y - P.sine y • J (W t y)) := by
    rw [e2, e3]
    exact hc.pathHessian_add_exchange hab hV hV' (P.form ρ) (P.spinor ρ) (-1) t y
  have e4 := hP.turns_iff.1 (hF t) y
  rw [rest, e4]
  simp only [hessian, mixedForm_zero, mixedSpinor_zero]
  have e5 (a φ : ℍ[ℝ]) (x x' : ℝ) (X X' : SpinorPair) :=
    (fieldMap (-1) (direction P.isFrame P.field y) a φ).map_sub (x • X) (x' • X')
  have e6 := fieldTerm_smul_smul (-1) (-1) (direction P.isFrame P.field y)
    (P.form' ρ t y - P.form ρ t y) (P.spinor' ρ t y - P.spinor ρ t y) (V t y)
  simp only [map_smul] at e5
  rw [neg_one_smul, neg_one_smul, neg_sub, neg_sub] at e6
  have e7 := e5 (P.form' ρ t y - P.form ρ t y) (P.spinor' ρ t y - P.spinor ρ t y) (P.cosine y)
    (P.sine y) (V t y) (J (W t y))
  change fieldTerm _ _ _ _ _ = _ • fieldTerm _ _ _ _ _ - _ • fieldTerm _ _ _ _ _ at e7
  rw [e7, exchangeDefect, h1, h1] at e1
  rw [e6, angleGradient]
  linear_combination (norm := module) e1

/-- The terms that are not complex linear, for products with exchanged fields. -/
theorem AreExchanged.antilinearTerm_smul {B : Bool → Matrix (Fin g) (Fin g) ℝ} (hB : P.Mixes B)
    {V' : ℝ → Y → SpinorPair} (hV' : IsTestField univ V') {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) {t : ℝ} {y : Y} (h0 : P.cosine y * P.sine y ≠ 0)
    {s : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} : antilinearTerm P.isFrame P.field P.turn s A φ
      (fun t y => χ y • P.exchangedField P' B V' t y) t y =
        χ y • antilinearTerm P.isFrame P.field P.turn s A φ (P.exchangedField P' B V') t y := by
  have hc := h.hasCommonCores hP hP' hX hX' hB
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul h0)))
  exact VortexSurface.antilinearTerm_smul hc.contMDiff_field hc.field_ne_zero hc.contMDiff_unit
    (hc.dotProduct_self t (right_ne_zero_of_mul h0)) (f := fun _ => χ)
      ((hχ.comp contMDiff_snd).mdifferentiable (by simp) _)
        ((hc.contMDiffAt_mixedField hV'.1 t ha).mdifferentiableAt (by simp))

/-- **The rest of an exchange**, up to small terms and the derivative of the angle. -/
theorem AreExchanged.eventually_norm_rest_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop,
    ∀ B, P.Mixes B → ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) → ∀ t y,
      let L := antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ)
      let W := P.exchangedField P' B V'
      ‖P.rest ρ V F t y - ((2 * P.sine y ^ 2) • L V t y - (2 * (P.cosine y * P.sine y)) •
        turnPair (P.turn t y) (direction P.isFrame P.field y) (L W t y))‖ ≤
          (ε * (P.cosine y * P.sine y) + ‖P.angleGradient y‖) * ‖W t y‖ := by
  filter_upwards [hP.eventually_norm_sub_le (half_pos hε)]
    with ρ h1 B hB V V' U U' F hV hV' hU hU' hF t y L W
  have hc := h.hasCommonCores hP hP' hX hX' hB
  have h2 := h.rest_eq hP hP' hX hX' hB hV.1 hV'.1 hU hU' hF t y
  set J := turnPair (P.turn t y) (direction P.isFrame P.field y) with hJ
  set T := fieldTerm (-1) (direction P.isFrame P.field y) (P.form' ρ t y - P.form ρ t y)
    (P.spinor' ρ t y - P.spinor ρ t y) (J (W t y)) with hT
  have h3 : P.rest ρ V F t y - ((2 * P.sine y ^ 2) • L V t y - (2 * (P.cosine y * P.sine y)) •
      J (L W t y)) = (P.cosine y * P.sine y) • T +
        pathSymbol (-1) (P.angleGradient y) (J (W t y)) := by
    rw [h2]
    module
  rw [h3]
  have h4 := hP.cosine_mul_sine_nonneg y
  by_cases h0 : P.cosine y * P.sine y = 0
  · rw [hP.angleGradient_eq_zero h0, h0, zero_smul, zero_add, norm_pathSymbol (.inr rfl),
      norm_zero, zero_mul, mul_zero, add_zero, zero_mul]
  · have hn := dotProduct_direction_self P.isFrame P.field (hc.field_ne_zero y)
    have h5 : ‖J (W t y)‖ = ‖W t y‖ :=
      norm_turnPair (hc.dotProduct_self t (right_ne_zero_of_mul h0)) hn _
    have h6 := h1 t y (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    have h7 := norm_fieldTerm_le (.inr rfl) hn (P.form' ρ t y - P.form ρ t y)
      (P.spinor' ρ t y - P.spinor ρ t y) (J (W t y))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h4, norm_pathSymbol (.inr rfl), h5, add_mul]
    rw [h5] at h7
    have h8 : ‖T‖ ≤ ε * ‖W t y‖ := h7.trans (mul_le_mul_of_nonneg_right
      ((add_le_add h6.2 h6.1).trans_eq (add_halves ε)) (norm_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h8 h4]

variable [T2Space Y] [CompactSpace Y]

/-- Where both copies are mixed, the terms that are not complex linear are bounded for exchanged
fields. -/
theorem AreExchanged.exists_norm_antilinearTerm_le : ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop,
    ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ B, P.Mixes B → ∀ V', IsTestField univ V' → ∀ t y,
      P.cosine y * P.sine y ≠ 0 → ‖antilinearTerm P.isFrame P.field P.turn (-1)
        (P.mixedForm r ρ) (P.mixedSpinor r ρ) (P.exchangedField P' B V') t y‖ ≤
          C * ‖P.exchangedField P' B V' t y‖ := by
  obtain ⟨C, hC, h1⟩ := hP.exists_norm_antilinearTerm_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1] with ρ h1 r hr B hB V' hV' t y h0
  have hc := h.hasCommonCores hP hP' hX hX' hB
  have h2 := h1 r hr _ (hc.isTestField_smul_mixedField hV' hP.contMDiff_cosine hc.tsupport_subset) t
    y (right_ne_zero_of_mul h0)
  have h3 := h.antilinearTerm_smul hP hP' hX hX' hB hV' hP.contMDiff_cosine (t := t) h0 (s := -1)
    (A := P.mixedForm r ρ) (φ := P.mixedSpinor r ρ)
  rw [exchangedField] at h3 ⊢
  rw [h3, norm_smul, norm_smul, mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 (norm_pos_iff.2 (left_ne_zero_of_mul h0))

omit h hP' hX' [T2Space Y] [CompactSpace Y] in
/-- The terms that are not complex linear, for test fields. -/
theorem IsExchangeable.eventually_isCompactPath_antilinearTerm : ∀ᶠ ρ in atTop,
    ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V, IsTestField univ V → IsCompactPath (antilinearTerm P.isFrame
      P.field P.turn (-1) (P.mixedForm r ρ) (P.mixedSpinor r ρ) V) := by
  obtain ⟨Z₀, b, Start, C, hS, -, -, -, h1⟩ := hP.exists_start
  filter_upwards [h1] with ρ h1 r hr V hV
  have h2 := hS.isNear (h1 r hr)
  exact isCompactPath_antilinearTerm hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hP.isSteady_turn.contMDiff h2.contMDiff_form
      h2.contMDiff_spinor hV (-1)

/-- **The form of the rest**: the terms that are not complex linear, and terms of the other copy
where both copies are mixed. -/
theorem AreExchanged.exists_norm_rest_sub_le : ∃ C, 0 ≤ C ∧ ∀ᶠ ρ in atTop, ∀ B, P.Mixes B →
    ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) → ∀ t y,
        ‖P.rest ρ V F t y - (2 * P.sine y ^ 2) •
          antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V t y‖ ≤
            (C * (P.cosine y * P.sine y) + ‖P.angleGradient y‖) *
              ‖P.exchangedField P' B V' t y‖ := by
  obtain ⟨C, hC, h1⟩ := h.exists_norm_antilinearTerm_le hP hP' hX hX'
  refine ⟨1 + 2 * C, by positivity, ?_⟩
  filter_upwards [h1, h.eventually_norm_rest_sub_le hP hP' hX hX' one_pos]
    with ρ h1 h2 B hB V V' U U' F hV hV' hU hU' hF t y
  have h3 := h2 B hB V V' U U' F hV hV' hU hU' hF t y
  have h4 := hP.cosine_mul_sine_nonneg y
  have h5 : ‖(2 * (P.cosine y * P.sine y)) • turnPair (P.turn t y)
      (direction P.isFrame P.field y) (antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ)
        (P.spinor ρ) (P.exchangedField P' B V') t y)‖ ≤
          2 * C * (P.cosine y * P.sine y) * ‖P.exchangedField P' B V' t y‖ := by
    by_cases h0 : P.cosine y * P.sine y = 0
    · rw [h0, mul_zero, zero_smul, norm_zero, mul_zero, zero_mul]
    have hc := h.hasCommonCores hP hP' hX hX' hB
    rw [norm_smul, norm_turnPair (hc.dotProduct_self t (right_ne_zero_of_mul h0))
      (dotProduct_direction_self P.isFrame P.field (hc.field_ne_zero y)),
      Real.norm_of_nonneg (by positivity)]
    have h6 := h1 0 (by norm_num) B hB V' hV' t y h0
    simp only [mixedForm_zero, mixedSpinor_zero] at h6
    nlinarith [mul_le_mul_of_nonneg_left h6 h4]
  dsimp only at h3
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at h3
  rw [← add_sub_cancel_right (P.rest ρ V F t y - _) ((2 * (P.cosine y * P.sine y)) • turnPair
    (P.turn t y) (direction P.isFrame P.field y) (antilinearTerm P.isFrame P.field P.turn (-1)
      (P.form ρ) (P.spinor ρ) (P.exchangedField P' B V') t y))]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h5).trans_eq ?_)
  ring

/-- **The rest of an exchange is bounded.** -/
theorem AreExchanged.exists_pathMean_rest_le : ∃ M, 0 ≤ M ∧ ∀ᶠ ρ in atTop, ∀ B, P.Mixes B →
    ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
        pathMean P.frame (P.rest ρ V F) ≤ M * (pathMean P.frame V + pathMean P'.frame V') := by
  obtain ⟨C, hC, h1⟩ := hP.exists_norm_antilinearTerm_le
  obtain ⟨C', hC', h2⟩ := h.exists_norm_rest_sub_le hP hP' hX hX'
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    hP.contMDiff_angleGradient.continuous.continuousOn
  refine ⟨2 * C + (C' + |K|), by positivity, ?_⟩
  filter_upwards [h1, h2, h.eventually_isTestField_rest hP hP' hX hX',
    hP.eventually_isCompactPath_antilinearTerm hX]
    with ρ h1 h2 h3 h4 B hB V V' U U' F hV hV' hU hU' hF
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h3 := h3 B hB V V' U U' F hV hV' hU hU' hF
  have h4 := h4 0 h0 V hV
  have h1 := h1 0 h0 V hV
  simp only [mixedForm_zero, mixedSpinor_zero] at h1 h4
  set L := antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V
  have hs (y : Y) : P.sine y ^ 2 ≤ 1 ∧ P.cosine y * P.sine y ≤ 1 := by
    have h5 := hP.sq_add_sq y
    constructor <;> nlinarith [sq_nonneg (P.cosine y - P.sine y), sq_nonneg (P.cosine y)]
  have h5 : IsCompactPath fun t y => (2 * P.sine y ^ 2) • L t y :=
    h4.of_eq_zero ((continuous_const.mul ((hP.contMDiff_sine.continuous.comp
      continuous_snd).pow 2)).smul h4.1) fun t y h0 => by rw [h0, smul_zero]
  have h6 : pathMean P.frame (fun t y => (2 * P.sine y ^ 2) • L t y) ≤
      2 * C * pathMean P.frame V := by
    refine hV.isCompactPath.pathMean_le_mul P.isFrame (by positivity) fun t y => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases h7 : P.sine y = 0
    · rw [h7, zero_pow two_ne_zero, mul_zero, zero_mul]
      positivity
    · have h8 := h1 t y h7
      nlinarith [mul_le_mul_of_nonneg_right (hs y).1 (norm_nonneg (L t y))]
  have h7 : pathMean P.frame (fun t y => P.rest ρ V F t y - (2 * P.sine y ^ 2) • L t y) ≤
      (C' + |K|) * pathMean P'.frame V' := by
    refine (h.hasCommonCores hP hP' hX hX' hB).pathMean_le_mul hV'.isCompactPath (by positivity)
      fun t y => (h2 B hB V V' U U' F hV hV' hU hU' hF t y).trans (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_of_le_one_right hC' (hs y).2)
          ((hK y (mem_univ _)).trans (le_abs_self K))) (norm_nonneg _))
  have h8 := h5.pathMean_add_le P.isFrame (h3.isCompactPath.sub h5)
  simp only [add_sub_cancel] at h8
  have h9 := pathMean_nonneg (e := P.frame) (f := V)
  have h10 := pathMean_nonneg (e := P'.frame) (f := V')
  refine h8.trans ((add_le_add h6 h7).trans ?_)
  nlinarith [abs_nonneg K, mul_nonneg hC h10, mul_nonneg hC' h9, mul_nonneg (abs_nonneg K) h9]

end CurveCopy

end SeibergWitten.VortexSurface
