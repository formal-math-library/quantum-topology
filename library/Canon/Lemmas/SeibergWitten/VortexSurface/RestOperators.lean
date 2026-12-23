/-
What the exchange of two copies adds to the linearised equations, as a bounded operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TwoCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTests
import Canon.Lemmas.SeibergWitten.VortexSurface.PairCouplings

/-!
# Terms of order zero as operators

The complex structure on the fields over two copies of a three-manifold adds terms of order zero to
the linearised equations. They are known for test fields. We extend them to a bounded operator on
square integrable paths, away from the curves.

## Main results

* `exists_clm_of_relation`: linear relations that are bounded and dense are operators.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_exists_restOperator`: **the
  operator.**
-/

open Filter Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Matrix Quaternion RealInnerProductSpace
open private map_add_sum from Canon.Lemmas.SeibergWitten.VortexSurface.PairCouplings
open private turnPair_add turnPair_smul from Canon.Lemmas.SeibergWitten.VortexSurface.PairTurn

noncomputable section

set_option maxSynthPendingDepth 3

/-- **Linear relations** that are bounded and dense are operators. -/
theorem exists_clm_of_relation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {𝒢 : Set (E × F)}
    (h : ∀ p ∈ 𝒢, ∀ q ∈ 𝒢, ∀ c : ℝ, p + c • q ∈ 𝒢) {C : ℝ}
    (hn : ∀ p ∈ 𝒢, ‖p.2‖ ≤ C * ‖p.1‖) (hd : Dense (Prod.fst '' 𝒢)) :
    ∃ S : E →L[ℝ] F, (∀ x, ‖S x‖ ≤ C * ‖x‖) ∧ ∀ p ∈ 𝒢, S p.1 = p.2 := by
  obtain ⟨_, p₀, hp₀, -⟩ := hd.nonempty
  have h0 : (0 : E × F) ∈ 𝒢 := by simpa using h p₀ hp₀ p₀ hp₀ (-1)
  let 𝒱 : Submodule ℝ (E × F) :=
    { carrier := 𝒢
      add_mem' := fun {p q} hp hq => by simpa using h p hp q hq 1
      zero_mem' := h0
      smul_mem' := fun c p hp => by simpa using h 0 h0 p hp c }
  let D : 𝒱 →ₗ[ℝ] E := .fst ℝ E F ∘ₗ 𝒱.subtype
  let P : 𝒱 →ₗ[ℝ] F := .snd ℝ E F ∘ₗ 𝒱.subtype
  have hD : DenseRange D := hd.mono (Set.image_subset_iff.2 fun p hp => ⟨⟨p, hp⟩, rfl⟩)
  have hP (p : 𝒱) : ‖P p‖ ≤ C * ‖D p‖ := hn p.1 p.2
  exact ⟨P.extendOfNorm D, LinearMap.norm_extendOfNorm_apply_le hD C hP,
    fun p hp => LinearMap.extendOfNorm_eq hD ⟨C, hP⟩ ⟨p, hp⟩⟩

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}

/-- A map with the products of test fields is linear. -/
theorem map_add_smul_of_inner (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) (c : ℝ) :
    ι (fun t y => V t y + c • W t y) = ι V + c • ι W := by
  simpa using map_add_sum he hι hV (G := fun _ : Fin 1 => W) (fun _ => hW) fun _ => c

/-- **Bounded linear relations** between test fields over two copies are operators. -/
theorem exists_clm_of_fields (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (H₁ H₃ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₃]
    [InnerProductSpace ℝ H₃] [CompleteSpace H₁] [CompleteSpace H₃] [CompleteSpace H]
    [CompleteSpace H']
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hι' : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι' V, ι' V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e')))
    (hd : Dense (ι '' {V | IsTestField univ V})) (hd' : Dense (ι' '' {V | IsTestField univ V}))
    {E : (V V' Q Q' : ℝ → Y → SpinorPair) → Prop} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ V V', IsTestField univ V → IsTestField univ V' → ∃ Q Q', E V V' Q Q')
    (hQ : ∀ {V V' Q Q'}, E V V' Q Q' → IsTestField univ V → IsTestField univ V' →
      IsTestField univ Q ∧ IsTestField univ Q' ∧
      pathMean e Q ≤ C * (pathMean e V + pathMean e' V') ∧
      pathMean e' Q' ≤ C * (pathMean e V + pathMean e' V'))
    (hlin : ∀ {V V' Q Q' W W' X X'} (c : ℝ), E V V' Q Q' → E W W' X X' → IsTestField univ V →
      IsTestField univ V' → IsTestField univ W → IsTestField univ W' →
        E (fun t y => V t y + c • W t y) (fun t y => V' t y + c • W' t y)
          (fun t y => Q t y + c • X t y) (fun t y => Q' t y + c • X' t y)) :
    ∃ S : PathOperator (WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₃ × H'))),
      (∀ f, ‖S f‖ ≤ 2 * C * ‖f‖) ∧ ∀ x x' V V' Q Q', IsTestField univ V → IsTestField univ V' →
        E V V' Q Q' → S ((lpPairs H₁ H H₃ H').symm ((x, ι V), x', ι' V')) =
          (lpPairs H₁ H H₃ H').symm ((0, ι Q), 0, ι' Q') := by
  let Φ := lpPairs H₁ H H₃ H'
  have hn {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) := norm_eq_pathMean_of_inner hι hV
  have hn' {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) := norm_eq_pathMean_of_inner hι' hV
  let 𝒢 : Set (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₃ × H'))) ×
      SquarePaths (WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₃ × H')))) :=
    {p | ∃ x x' V V' Q Q', IsTestField univ V ∧ IsTestField univ V' ∧ E V V' Q Q' ∧
      p = (Φ.symm ((x, ι V), x', ι' V'), Φ.symm ((0, ι Q), 0, ι' Q'))}
  have h1 : ∀ p ∈ 𝒢, ∀ q ∈ 𝒢, ∀ c : ℝ, p + c • q ∈ 𝒢 := by
    rintro _ ⟨x, x', V, V', Q, Q', hV, hV', h, rfl⟩ _ ⟨y, y', W, W', X, X', hW, hW', h', rfl⟩ c
    obtain ⟨hQ1, hQ2, -⟩ := hQ h hV hV'
    obtain ⟨hX1, hX2, -⟩ := hQ h' hW hW'
    refine ⟨x + c • y, x' + c • y', _, _, _, _, ?_, ?_, hlin c h h' hV hV' hW hW', ?_⟩
    · simpa using hV.sub (hW.smul (-c))
    · simpa using hV'.sub (hW'.smul (-c))
    · rw [map_add_smul_of_inner he hι hV hW, map_add_smul_of_inner he' hι' hV' hW',
        map_add_smul_of_inner he hι hQ1 hX1, map_add_smul_of_inner he' hι' hQ2 hX2]
      simp only [Prod.smul_mk, Prod.mk_add_mk, ← map_smul, ← map_add, smul_zero, add_zero]
  have h2 : ∀ p ∈ 𝒢, ‖p.2‖ ≤ 2 * C * ‖p.1‖ := by
    rintro _ ⟨x, x', V, V', Q, Q', hV, hV', h, rfl⟩
    obtain ⟨hQ1, hQ2, h2, h3⟩ := hQ h hV hV'
    rw [← hn hQ1, ← hn hV, ← hn' hV'] at h2
    rw [← hn' hQ2, ← hn hV, ← hn' hV'] at h3
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, norm_sq_lpPairs, norm_sq_lpPairs]
    simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, norm_zero]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    nlinarith [sq_nonneg (C * (‖ι V‖ - ‖ι' V'‖)), sq_nonneg (C * ‖x‖), sq_nonneg (C * ‖x'‖)]
  have h3 : Dense (Prod.fst '' 𝒢) := by
    refine (dense_lpPairs (D₁ := (univ : Set (SquarePaths H₁)))
      (D₃ := (univ : Set (SquarePaths H₃))) dense_univ hd dense_univ hd').mono ?_
    rintro f ⟨⟨-, V, hV, h3⟩, -, V', hV', h4⟩
    obtain ⟨Q, Q', h⟩ := hR V V' hV hV'
    refine ⟨_, ⟨(Φ f).1.1, (Φ f).2.1, V, V', Q, Q', hV, hV', h, rfl⟩, ?_⟩
    change Φ.symm _ = f
    rw [Φ.symm_apply_eq, h3, h4]
  obtain ⟨S, hS, h4⟩ := exists_clm_of_relation h1 h2 h3
  exact ⟨S, hS, fun x x' V V' Q Q' hV hV' h =>
    h4 (Φ.symm ((x, ι V), x', ι' V'), _) ⟨x, x', V, V', Q, Q', hV, hV', h, rfl⟩⟩

section Linear

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {ρ : ℝ}

/-- The complex structure on the fields over both copies is linear. -/
private theorem turns_add_smul {E E' : ExchangeSide Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
    {v : Y → Fin 3 → ℝ} {V V' U W W' X : Y → SpinorPair} (h : E.Turns E' B he u v V V' U)
    (h' : E.Turns E' B he u v W W' X) (c : ℝ) :
    E.Turns E' B he u v (fun y => V y + c • W y) (fun y => V' y + c • W' y)
      fun y => U y + c • X y := by
  obtain ⟨T, hT, hU⟩ := h
  obtain ⟨T', hT', hX⟩ := h'
  refine ⟨fun y => T y + c • T' y, fun i s x hx => ?_, fun y => ?_⟩
  · simp only [hT i s x hx, hT' i s x hx, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm c]
  · simp only [hU, hX, turnPair_add, turnPair_smul]
    module

/-- The linearised equations are linear. -/
private theorem hessian_add_smul (P : CurveCopy Y g) {r : ℝ} {V W : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) (hW : IsTestField univ W) (c : ℝ) :
    P.hessian (-1) r ρ (fun t y => V t y + c • W t y) =
      fun t y => P.hessian (-1) r ρ V t y + c • P.hessian (-1) r ρ W t y := by
  refine funext₂ fun t y => ?_
  have h1 {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :=
    hV.1.mdifferentiable (by simp) (t, y)
  have h2 := pathHessian_smul (he := P.isFrame) (u := P.field) (s := -1) (A := P.mixedForm r ρ)
    (φ := P.mixedSpinor r ρ) (f := fun _ _ => c) mdifferentiableAt_const (h1 hW)
  have h3 : pathGradient P.frame (fun _ _ => c) t y = 0 := by
    simp [pathGradient, VortexSurface.pathDeriv_const]
  rw [h3, ← symbolBilin_apply, map_zero, zero_apply, add_zero] at h2
  exact (pathHessian_add (h1 hV) ((mdifferentiableAt_const (c := c)).smul (h1 hW))).trans
    (congrArg _ h2)

/-- The terms of order zero are linear. -/
private theorem rest_add_smul (P : CurveCopy Y g) {V W F X : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) (hW : IsTestField univ W) (c : ℝ) :
    P.rest ρ (fun t y => V t y + c • W t y) (fun t y => F t y + c • X t y) =
      fun t y => P.rest ρ V F t y + c • P.rest ρ W X t y := by
  refine funext₂ fun t y => ?_
  have h1 (V F : ℝ → Y → SpinorPair) : P.rest ρ V F t y = F t y - P.hessian (-1) 0 ρ V t y +
      (2 : ℝ) • P.hessian (-1) (1 / 2) ρ V t y := by
    linear_combination (norm := module) (2 : ℝ) • P.hessian_sub_smul (1 / 2) ρ V F t y
  rw [h1, h1, h1, hessian_add_smul P hV hW, hessian_add_smul P hV hW]
  module

end Linear

/-- **The terms of order zero** away from the curves are a bounded operator on paths of fields over
both copies. -/
theorem CurveCopy.AreExchanged.eventually_exists_restOperator [T2Space Y] {g : ℕ} {Z : StripSize g}
    {f : ℂ → ℝ} {m m' : ℕ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
    {G' : Fin m' → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g} (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {K : ℝ} {E E' : Fin g → Set ℂ} (hθ : P.curve.IsInner P.isFrame P.field K E P.weight)
    (hθ' : P'.curve.IsInner P'.isFrame P'.field K E' P'.weight) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → let B' s := (B s)ᵀ
      (∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
        (∀ t, P.Turns P' B t (V t) (V' t) (U t)) → (∀ t, P'.Turns P B' t (V' t) (V t) (U' t)) →
        (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
          pathMean P.frame (P.rest ρ V F) ≤ M * (pathMean P.frame V + pathMean P'.frame V')) →
      (∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
        (∀ t, P'.Turns P B' t (V t) (V' t) (U t)) → (∀ t, P.Turns P' B t (V' t) (V t) (U' t)) →
        (∀ t, P'.Turns P B' t (P'.hessian (-1) 0 ρ U t) (P.hessian (-1) 0 ρ U' t) (F t)) →
          pathMean P'.frame (P'.rest ρ V F) ≤ M * (pathMean P'.frame V + pathMean P.frame V')) →
      ∀ {H₁ H₃ H H' : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H]
        [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
        [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
        {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame))) →
      (∀ V V', IsTestField univ V → IsTestField univ V' → ⟪ι' V, ι' V'⟫ =
        ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P'.frame))) →
      Dense (ι '' {V | IsTestField univ V}) → Dense (ι' '' {V | IsTestField univ V}) →
      ∃ S : PathOperator (WithLp 2 (WithLp 2 (H₁ × H) × WithLp 2 (H₃ × H'))),
        (∀ f, ‖S f‖ ≤ 2 * M * ‖f‖) ∧ ∀ x x' V V' U U' F F', IsTestField univ V →
          IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
          (∀ t, P'.Turns P B' t (V' t) (V t) (U' t)) →
          (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
          (∀ t, P'.Turns P B' t (P'.hessian (-1) 0 ρ U' t) (P.hessian (-1) 0 ρ U t) (F' t)) →
          S ((lpPairs H₁ H H₃ H').symm ((x, ι V), x', ι' V')) = (lpPairs H₁ H H₃ H').symm
            ((0, ι fun t y => (1 - P.weight t y) • P.rest ρ V F t y),
              0, ι' fun t y => (1 - P'.weight t y) • P'.rest ρ V' F' t y) := by
  have h1 {Q : CurveCopy Y g} {E : Fin g → Set ℂ}
      (hθ : Q.curve.IsInner Q.isFrame Q.field K E Q.weight) {T : ℝ → Y → SpinorPair}
      (hT : IsTestField univ T) : IsTestField univ (fun t y => (1 - Q.weight t y) • T t y) ∧
        pathMean Q.frame (fun t y => (1 - Q.weight t y) • T t y) ≤ pathMean Q.frame T := by
    refine ⟨hT.of_eq_zero ((contMDiff_const.sub hθ.hasBoundedDerivs.contMDiff).smul hT.1)
      fun t y h => by rw [h, smul_zero],
      (hT.isCompactPath.pathMean_le_mul Q.isFrame zero_le_one fun t y => ?_).trans_eq (one_mul _)⟩
    obtain ⟨h2, h3⟩ := hθ.mem_Icc t y
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  filter_upwards [hP.eventually_isTestField_hessian hX, hP'.eventually_isTestField_hessian hX',
    h.eventually_isTestField_rest hP hP' hX hX', h.symm.eventually_isTestField_rest hP' hP hX' hX]
    with ρ a1 a2 a3 a4 B hB B' hT hT' H₁ H₃ H H' _ _ _ _ _ _ _ _ _ _ _ _ ι ι' hι hι' hd hd'
  have hB' : P'.Mixes B' := h.mixes_transpose hB
  have hBB : (fun s => (B' s)ᵀ) = B := rfl
  have a1 {V} := a1 0 (by norm_num) (-1) V
  have a2 {V} := a2 0 (by norm_num) (-1) V
  have l1 {V V' U : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :=
    h.isTestField_of_turns (U := U) hP hP' hX hX' hB hV hV'
  have l2 {V V' U : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :=
    h.symm.isTestField_of_turns (U := U) hP' hP hX' hX hB' hV hV'
  obtain ⟨S, hS, h2⟩ := exists_clm_of_fields P.isFrame P'.isFrame H₁ H₃ hι hι' hd hd'
    (E := fun V V' Q Q' => ∃ U U' F F', (∀ t, P.Turns P' B t (V t) (V' t) (U t)) ∧
      (∀ t, P'.Turns P B' t (V' t) (V t) (U' t)) ∧
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) ∧
      (∀ t, P'.Turns P B' t (P'.hessian (-1) 0 ρ U' t) (P.hessian (-1) 0 ρ U t) (F' t)) ∧
      (Q = fun t y => (1 - P.weight t y) • P.rest ρ V F t y) ∧
      Q' = fun t y => (1 - P'.weight t y) • P'.rest ρ V' F' t y) hM
    (fun V V' hV hV' => by
      obtain ⟨U, h2, h3⟩ := h.exists_turns hP hP' hX hX' hB hV hV'
      obtain ⟨U', h4, h5⟩ := h.symm.exists_turns hP' hP hX' hX hB' hV' hV
      obtain ⟨F, -, h6⟩ := h.exists_turns hP hP' hX hX' hB (a1 h2) (a2 h4)
      obtain ⟨F', -, h7⟩ := h.symm.exists_turns hP' hP hX' hX hB' (a2 h4) (a1 h2)
      exact ⟨_, _, U, U', F, F', h3, h5, h6, h7, rfl, rfl⟩)
    (fun {V V' Q Q'} ⟨U, U', F, F', h2, h3, h4, h5, h6, h7⟩ hV hV' => by
      have h8 := h1 hθ (a3 B hB V V' U U' F hV hV' h2 h3 h4)
      have h9 := h1 hθ' (a4 B' hB' V' V U' U F' hV' hV h3 h2 h5)
      rw [h6, h7]
      exact ⟨h8.1, h9.1, h8.2.trans (hT V V' U U' F hV hV' h2 h3 h4),
        h9.2.trans ((hT' V' V U' U F' hV' hV h3 h2 h5).trans_eq (by rw [add_comm]))⟩)
    (fun {V V' Q Q' W W' X X'} c ⟨U, U', F, F', h2, h3, h4, h5, h6, h7⟩
        ⟨T, T', L, L', k2, k3, k4, k5, k6, k7⟩ hV hV' hW hW' => by
      have m1 := hessian_add_smul (ρ := ρ) (r := 0) P (l1 hV hV' h2) (l1 hW hW' k2) c
      have m2 := hessian_add_smul (ρ := ρ) (r := 0) P' (l2 hV' hV h3) (l2 hW' hW k3) c
      refine ⟨fun t y => U t y + c • T t y, fun t y => U' t y + c • T' t y,
        fun t y => F t y + c • L t y, fun t y => F' t y + c • L' t y,
        fun t => turns_add_smul (h2 t) (k2 t) c, fun t => turns_add_smul (h3 t) (k3 t) c,
        fun t => ?_, fun t => ?_, ?_, ?_⟩
      · rw [m1, m2]
        exact turns_add_smul (h4 t) (k4 t) c
      · rw [m1, m2]
        exact turns_add_smul (h5 t) (k5 t) c
      · rw [h6, k6, rest_add_smul P hV hW]
        exact funext₂ fun t y => by module
      · rw [h7, k7, rest_add_smul P' hV' hW']
        exact funext₂ fun t y => by module)
  exact ⟨S, hS, fun x x' V V' U U' F F' hV hV' h3 h4 h5 h6 =>
    h2 x x' V V' _ _ hV hV' ⟨U, U', F, F', h3, h4, h5, h6, rfl, rfl⟩⟩

end SeibergWitten.VortexSurface
