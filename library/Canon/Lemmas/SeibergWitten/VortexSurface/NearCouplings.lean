/-
Two holomorphic curves with wide strips, coupled with functions on the strips.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Two curves with wide strips

We consider two holomorphic curves, coupled with functions on their wide strips by operators that
are nearly modes, in the time of the manifold. All equations together are bounded below, also with
terms between the two curves and between their strips.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.HasStart`: a class of approximate solutions near a curve.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_le_exchanged`: **two coupled curves are bounded below.**
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Adjoint operators are near if their products are so, on a dense set. -/
private theorem norm_symm_adjoint_sub_le {P H : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : P ≃ₗᵢ[ℝ] P) {N N₀ : P →L[ℝ] H} {v : H} {c : ℝ} (hc : 0 ≤ c) {D : Set P}
    (hD : Dense D) (h : ∀ x ∈ D, |⟪v, N (U x)⟫ - ⟪v, N₀ x⟫| ≤ c * ‖x‖) :
    ‖U.symm (adjoint N v) - adjoint N₀ v‖ ≤ c := by
  set w := U.symm (adjoint N v) - adjoint N₀ v with hw
  have h1 (x : P) : ⟪x, w⟫ = ⟪v, N (U x)⟫ - ⟪v, N₀ x⟫ := by
    rw [hw, inner_sub_right, ← U.inner_map_map, U.apply_symm_apply, adjoint_inner_right,
      adjoint_inner_right, real_inner_comm v, real_inner_comm v]
  have h2 : |⟪w, w⟫| ≤ c * ‖w‖ := hD.induction (P := fun x => |⟪x, w⟫| ≤ c * ‖x‖)
    (fun x hx => (h1 x).symm ▸ h x hx) (isClosed_le (by fun_prop) (by fun_prop)) w
  rcases (norm_nonneg w).eq_or_lt with h3 | h3
  · exact h3 ▸ hc
  · rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h2
    exact le_of_mul_le_mul_right h2 h3

/-- The values of coupled equations in another time. -/
private theorem norm_sub_smul_add {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (U : P ≃ₗᵢ[ℝ] P) {x y z w : P} {k : ℝ} :
    ‖y - k • (x + (U.symm w - x)) + z‖ = ‖U y - k • w + U z‖ := by
  rw [add_sub_cancel, ← U.norm_map, map_add, map_sub, map_smul, U.apply_symm_apply]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {Z : StripSize g} {K₂ : ℝ} {f : ℂ → ℝ}
  {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {Z₀ : Set (ℝ × Y)}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- **Near couplings are exact up to small errors.** The errors are bounded by the linearised
equations at all pairs of the class `Start`. -/
private theorem exists_exactCouplings
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτZ : Disjoint (tsupport τ) X.Z)
    (hS : X.IsStartClass he u (1 / 2) f K₂ Z.r Z.q Z.q' Z₀ G Start) : ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ {ρ ε : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ → 0 ≤ ε →
      Start δ ρ A φ → Start δ ρ A' φ' →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N' →
      ∃ N₀ N₀' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H,
        (∀ a x, IsStripTest Z.α Z.β a → IsPlanePath a x →
          N₀ x = ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a)) ∧
            N₀' x = ι (X.comode he u (1 / 2) f ρ (cutStrip η τ a))) ∧
        ∀ {V v} {a : ℂ → EuclideanSpace ℂ (Fin g)}
          {x y e₁ : SquarePaths (IntervalFunctions g Z.α Z.β)} {e₂ : SquarePaths H} {W : ℝ},
          IsTestField univ V ∧ IsStripTest Z.α Z.β a ∧ IsPlanePath a x ∧
            IsPlanePath (wideOperator X.S X.m X.c a) y →
          ‖ι V‖ + ‖ι (borderedHessian he u A' φ' (fun i => G i ρ) V v)‖ + ‖x‖ + ‖y‖ ≤ W →
          ‖e₁‖ ≤ ε * W → ‖e₂‖ ≤ ε * W →
            ‖(dilatedPath Z.c_pos).symm (adjoint N' (ι V) + e₁) - adjoint N₀' (ι V)‖ ≤ C * ε * W ∧
              ‖N (dilatedPath Z.c_pos x) - N₀ x + e₂‖ ≤ C * ε * W := by
  obtain ⟨_, ρ₁, -, h1⟩ := hX.exists_couplings Z.r_pos hf (by norm_num) hη hτ hτ1 hτZ
  obtain ⟨C, δ, ρ₂, hC, hδ, h2⟩ := hX.exists_pathMean_pathHessian_le hS
  let χ : ℝ → Y → ℝ := fun t y => Real.smoothTransition (X.w t y)
  have hχ : HasBoundedDerivs e χ := hX.weight.comp he Real.smoothTransition.contDiff
  have hχI (t : ℝ) (y : Y) : χ t y ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨C + 6, min δ 1, max ρ₁ ρ₂, by positivity, by positivity, ?_⟩
  intro ρ ε A φ A' φ' H _ _ _ ι N N' hρ hε hA hA' hι hN
  obtain ⟨N₀, N₀', -, -, h3, h4⟩ := h1 ((le_max_left _ _).trans hρ) hι
  refine ⟨N₀, N₀', h3, fun {V v a x y e₁ e₂ W} ⟨hV, ha, hx, hy⟩ hW he₁ he₂ => ?_⟩
  obtain ⟨i1, i2, -, i3⟩ := h2 ρ A' φ' V v ((le_max_right _ _).trans hρ)
    (hS.mono hA' (min_le_left _ _)) hV
  have hn := hS.isNear (hS.mono hA (min_le_right _ _))
  have hn' := hS.isNear (hS.mono hA' (min_le_right _ _))
  have i4 : IsTestField univ (pathHessian he u (-1) A φ V) := hV.pathHessian (he := he)
    hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero hn.contMDiff_form
      hn.contMDiff_spinor (-1)
  have i5 : IsTestField univ fun t y => χ t y • pathHessian he u (-1) A φ V t y :=
    i4.of_eq_zero (hχ.contMDiff.smul i4.1) fun t y h => by rw [h, smul_zero]
  -- both pairs are near the vortices where the curve is seen
  have h5 : pathMean e (fun t y => χ t y • pathHessian he u (-1) A φ V t y) ≤
      1 * pathMean e (pathHessian he u (-1) A' φ' V) + 4 * pathMean e V := by
    refine i1.pathMean_le_add he hV zero_le_one (by norm_num) fun t y => ?_
    by_cases h6 : 0 < X.w t y
    · have h7 := hn.norm_sub_le _ (hX.mem_of_weight_pos t y h6)
      have h8 := hn'.norm_sub_le _ (hX.mem_of_weight_pos t y h6)
      dsimp only at h7 h8
      have h9 := norm_pathHessian_sub_le (he := he) (A := A) (φ := φ)
        hX.isCurveSetting.field_ne_zero (.inr rfl) A' φ' V t y
      have h10 := dist_triangle_right (A t y) (A' t y)
        (vortexForm he u X.v f ρ X.P X.σ t y + strengthForm e X.v X.μ t y)
      have h11 := dist_triangle_right (φ t y) (φ' t y)
        (√(X.μ t y) • vortexSpinor (1 / 2) f ρ X.σ X.B t y)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h10 h11
      have h12 : (‖φ t y - φ' t y‖ + ‖A t y - A' t y‖) * ‖V t y‖ ≤ 4 * ‖V t y‖ := by
        gcongr
        linarith [h7.1, h7.2, h8.1, h8.2]
      rw [norm_smul, Real.norm_of_nonneg (hχI t y).1, one_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχI t y).2).trans ?_
      linarith [norm_sub_norm_le (pathHessian he u (-1) A φ V t y)
        (pathHessian he u (-1) A' φ' V t y)]
    · have h7 : χ t y = 0 := Real.smoothTransition.zero_of_nonpos (not_lt.1 h6)
      rw [h7, zero_smul, norm_zero]
      positivity
  rw [← norm_eq_pathMean_of_inner hι i5, ← norm_eq_pathMean_of_inner hι hV, one_mul] at h5
  rw [← norm_eq_pathMean_of_inner hι i2] at i3
  set L := ι (borderedHessian he u A' φ' (fun i => G i ρ) V v)
  have h6 : ‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖ ≤ (C + 5) * W := by
    have h7 := mul_le_mul_of_nonneg_left hW hC
    have h8 : 0 ≤ C * (‖ι V‖ + ‖x‖ + ‖y‖) := by positivity
    linarith [norm_nonneg x, norm_nonneg y, norm_nonneg L]
  have h7 : ‖(dilatedPath Z.c_pos).symm (adjoint N' (ι V)) - adjoint N₀' (ι V)‖ ≤
      ε * ((C + 5) * W) := by
    refine norm_symm_adjoint_sub_le _ (mul_nonneg hε ((by positivity : (0 : ℝ) ≤ _).trans h6))
      dense_stripPath ?_
    rintro x ⟨b, hb, hx⟩
    have hbη := isStripTest_cutStrip (α := Z.α) (β := Z.β) hη.contDiff (fun j =>
      ⟨hη.eq_zero fun h => by linarith [h.1, (hX.hasBarriers.left j).1, (hX.hasBarriers.left j).2.1,
        Z.r_pos], hη.eq_zero fun h => by linarith [h.2, (hX.hasBarriers.right j).2.2.1,
          (hX.hasBarriers.right j).2.2.2, Z.r_pos]⟩) hτ hb.contDiff hb.hasCompactSupport
    rw [h4 b x V hx hbη.contDiff.continuous hbη.hasCompactSupport hV]
    refine (hN.abs_inner_sub_le hx hbη.contDiff.continuous hbη.hasCompactSupport hV hχ hχI
      fun t y h => Real.smoothTransition.one_of_one_le h).trans ?_
    have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hε (norm_nonneg x))
    linarith
  have h8 := hN.norm_sub_le ha hx hy
  rw [← (h3 a x ha hx).1] at h8
  have h9 : ε * (‖x‖ + ‖y‖) ≤ ε * W := by
    gcongr
    linarith [norm_nonneg (ι V), norm_nonneg L]
  constructor
  · rw [map_add, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith
  · refine (norm_add_le _ _).trans ?_
    have h10 : 0 ≤ (C + 4) * (ε * W) :=
      mul_nonneg (by positivity) ((norm_nonneg _).trans he₁)
    linarith

/-- The pairs of the class `Start` are approximate solutions near the curve `X` with a wide strip.
The fields `G i ρ` are further columns. Where `θ` is not zero, conormal fields along the curve are
functions on the strip, so that there the curve may be exchanged with another one. -/
structure WideCurve.HasStart {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g m : ℕ}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (θ : ℝ → Y → ℝ)
    (G : Fin m → ℝ → ℝ → Y → SpinorPair)
    (Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop) (X : WideCurve Y g) : Prop where
  isWide : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'
  isInner : X.IsInner he u Z.inner
    (fun j => {z : ℂ | z.re ∈ Icc (Z.p₁ j false) (Z.p₁ j true) \ Icc Z.ℓ (1 - Z.ℓ)}) θ
  exists_class : ∃ (Z₀ : Set (ℝ × Y)) (b : ℝ → Y → ℝ),
    X.IsStartClass he u (1 / 2) f Z.K₁ Z.r Z.q Z.q' Z₀ G Start ∧
      X.HasEndBound he u (1 / 2) f Z.ends Z.r Z.p₁ Z.q' b G Start ∧
        ∀ t y, X.σ t y = 0 → θ t y ≠ 0 → (t, y) ∈ Z₀

/-- Families over `Bool`. -/
private abbrev both {F : Bool → Sort*} (x : F true) (y : F false) (i : Bool) : F i :=
  Bool.rec y x i

universe v w

/-- **Two wide curves, coupled with their strips**, are bounded below, also with terms between both
copies of the equations. -/
theorem exists_norm_le_exchanged (g m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z η τ C =>
    ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop} {X : WideCurve Y g}
      -- the second copy
      {Y' : Type v} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [MeasurableSpace Y']
      [BorelSpace Y'] {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
      {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
      {u' : (y : Y') → TangentSpace (𝓡 3) y} {θ' : ℝ → Y' → ℝ}
      {G' : Fin 0 → ℝ → ℝ → Y' → SpinorPair}
      {Start' : ℝ → ℝ → (ℝ → Y' → ℍ[ℝ]) → (ℝ → Y' → ℍ[ℝ]) → Prop} {X' : WideCurve Y' g}
      (M : ℝ) (D : (ℝ → Y → ℝ) → ℝ) (D' : (ℝ → Y' → ℝ) → ℝ), X.Z = C → X'.Z = ∅ →
      X.HasStart he u Z f θ G Start → X'.HasStart he' u' Z f θ' G' Start' →
      ∃ ε C₁ ρ₀ : ℝ, 0 < ε ∧
    -- the solutions and the scale
    ∀ {ρ : ℝ} {A φ A₁ φ₁ : ℝ → Y → ℍ[ℝ]} {A' φ' A₁' φ₁' : ℝ → Y' → ℍ[ℝ]} {H H' : Type w}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
      [InnerProductSpace ℝ H'] [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {ι' : (ℝ → Y' → SpinorPair) → SquarePaths H'}
      {N N₁ : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {N' N₁' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'}, ρ₀ ≤ ρ →
      Start ε ρ A φ → Start ε ρ A₁ φ₁ → Start' ε ρ A' φ' → Start' ε ρ A₁' φ₁' →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι' V, ι' W⟫ = ∫ p : ℝ × Y', ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e'))) →
      X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N₁ →
      X'.IsNearCoupling he' u' Z f η 1 ε ρ A' φ' ι' N' N₁' →
    ∀ {V T : ℝ → Y → SpinorPair} {V' T' : ℝ → Y' → SpinorPair} {v : Fin m → ℝ}
      {a s a' s' : ℂ → EuclideanSpace ℂ (Fin g)}
      {x y z x' y' z' e₁ e₁' : SquarePaths (IntervalFunctions g Z.α Z.β)} {e₀ e₂ : SquarePaths H}
      {e₀' e₂' : SquarePaths H'},
      (IsTestField univ V ∧ IsStripTest Z.α Z.β a ∧ IsPlanePath a x ∧
        IsPlanePath (wideOperator X.S X.m X.c a) y) →
      (IsTestField univ V' ∧ IsStripTest Z.α Z.β a' ∧ IsPlanePath a' x' ∧
        IsPlanePath (wideOperator X'.S X'.m X'.c a') y') →
      let U := dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos
      let k := Z.M / Z.r
      let c := |Z.exchange| / Z.r
      let L := ι (borderedHessian he u A₁ φ₁ (fun j => G j ρ) V v)
      let L' := ι' (pathHessian he' u' (-1) A₁' φ₁' V')
      let W := ‖ι V‖ + ‖v‖ + ‖L‖ + ‖x‖ + ‖y‖ + (‖ι' V'‖ + ‖L'‖ + ‖x'‖ + ‖y'‖)
      -- the terms between the equations along the curves
      let w := pathMean e (fun t y => θ t y • V t y) + pathMean e' (fun t y => θ' t y • V' t y)
      (IsConcentratedField e X.σ univ D ρ (M * W) T ∧
        pathMean e (fun t y => θ t y • T t y) ≤ c * w + ε * W) →
      (IsConcentratedField e' X'.σ univ D' ρ (M * W) T' ∧
        pathMean e' (fun t y => θ' t y • T' t y) ≤ c * w + ε * W) →
      -- the terms between the equations on the strips
      let w₁ := √(∫ ζ, ‖cutStrip η τ a ζ‖ ^ 2) + √(∫ ζ, ‖cutStrip η 1 a' ζ‖ ^ 2)
      (IsPlanePath s z ∧ cutStrip η τ s = s ∧ ‖z‖ ≤ c * w₁) →
      (IsPlanePath s' z' ∧ cutStrip η 1 s' = s' ∧ ‖z'‖ ≤ c * w₁) →
      ‖e₀‖ ≤ ε * W ∧ ‖e₁‖ ≤ ε * W ∧ ‖e₂‖ ≤ ε * W →
      ‖e₀'‖ ≤ ε * W ∧ ‖e₁'‖ ≤ ε * W ∧ ‖e₂'‖ ≤ ε * W →
      W ≤ C₁ * (‖L + e₀ + k • (N (U x) + e₂) + ι (fun t y => θ t y • T t y)‖ +
        ‖U y - k • (adjoint N₁ (ι V) + e₁) + U z‖ +
          (‖L' + e₀' + k • (N' (U x') + e₂') + ι' (fun t y => θ' t y • T' t y)‖ +
            ‖U y' - k • (adjoint N₁' (ι' V') + e₁') + U z'‖)) := by
  obtain ⟨L₀, M₀, hL₀, hM₀, h1⟩ := WideCurve.exists_sum_norm_le_coupled.{v, w} Bool g (A := B.A)
    B.K_pos B.inner_nonneg B.κ_pos
  refine ⟨M₀ * (1 + |B.exchange|), fun M₁ K₂ hM => ?_⟩
  obtain ⟨h₀, r₀, hr₀, h1⟩ := h1 B.ends M₁ B.ends_nonneg
  refine ⟨L₀, h₀, min r₀ 1, hL₀, by positivity,
    fun Z hB hZM hK₂ hα hβ hh hr Z₁ hZ₁ hZℓ η hη => ?_⟩
  subst hB hZM hK₂
  obtain ⟨δ, hδ, h1⟩ := h1 (ℓ := Z.ℓ) (Z := both Z₁ ∅) Z.ℓ_pos
    (both ⟨hZ₁, hZℓ⟩ ⟨finite_empty, fun _ h => h.elim⟩)
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t₀, ht₀, h1⟩ := h1 (τ := both τ 1) (both hτ ⟨contDiff_const, fun _ =>
    right_mem_Icc.2 zero_le_one, fun h => h.elim, fun _ => rfl⟩) Z.K₁ (|Z.exchange| / Z.r) Z.r_pos
    (hr.trans (min_le_left _ _)) (div_nonneg (abs_nonneg _) Z.r_pos.le)
  obtain ⟨t₁, ht₁, hτ₁⟩ := hZ₁.isCompact.exists_thickening_subset_open
    (isClosed_tsupport τ).isOpen_compl fun z hz =>
      notMem_tsupport_iff_eventuallyEq.2 (hτ.eventually_eq_zero hz)
  refine ⟨min t₀ t₁, by positivity, ?_⟩
  intro C hC Y i1 i2 i3 i4 i5 i6 i7 e he u θ G Start X Y' j1 j2 j3 j4 j5 j6 j7 e' he' u' θ' G'
    Start' X' M D D' hXC hX' hS hS'
  subst hXC
  obtain ⟨Z₀, b, s1, s2, s3⟩ := hS.exists_class
  obtain ⟨Z₀', b', s1', s2', s3'⟩ := hS'.exists_class
  obtain ⟨C₂, δ₂, ρ₂, hC₂, hδ₂, h2⟩ := exists_exactCouplings hS.isWide hf hη hτ.contDiff
    hτ.mem_Icc (disjoint_right.2 fun z hz =>
      hτ₁ (Metric.thickening_mono (min_le_right _ _) _ (hC hz))) s1
  obtain ⟨C₃, δ₃, ρ₃, hC₃, hδ₃, h3⟩ := exists_exactCouplings (τ := 1) hS'.isWide hf hη
    contDiff_const (fun _ => right_mem_Icc.2 zero_le_one) (hX' ▸ disjoint_empty _) s1'
  obtain ⟨ε, C₁, ρ₁, hε, h1⟩ := @h1 (both Y Y') (both i1 j1) (both i2 j2) (both i3 j3) (both i4 j4)
    (both i5 j5) (both i6 j6) (both i7 j7) (both e e') (both he he') (both u u') Z.α Z.β (1 / 2) f
    (fun _ => Z.p) (fun _ => Z.p₁) (fun _ => Z.q) (fun _ => Z.q') (both X X') (both θ θ')
    (fun _ => η) (both m 0) (both Z₀ Z₀') (both G G') (both Start Start') (both b b') M (both D D')
    hα hβ hf (by norm_num) (both (hS.isWide.of_le hh) (hS'.isWide.of_le hh))
    (both (hC.trans (Metric.thickening_mono (min_le_left _ _) _))
      (hX'.subset.trans (empty_subset _))) (fun _ => Z.le) (both hS.isInner hS'.isInner)
    (fun _ => hη) (both s1 s1') (both s2 s2') (both s3 s3')
  have hC : 0 < C₂ + C₃ + 2 := by positivity
  obtain ⟨ε₀, hε₀, l1, l2, l3⟩ : ∃ ε₀ > 0, ε₀ ≤ δ₂ ∧ ε₀ ≤ δ₃ ∧ (C₂ + C₃ + 2) * ε₀ ≤ ε :=
    ⟨min (min δ₂ δ₃) (ε / (C₂ + C₃ + 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), by
        rw [← le_div_iff₀' hC]
        exact min_le_right _ _⟩
  have l5 {c : ℝ} (hc : c ≤ C₂ + C₃ + 2) : c * ε₀ ≤ ε :=
    (mul_le_mul_of_nonneg_right hc hε₀.le).trans l3
  have l4 : ε₀ ≤ ε := (one_mul ε₀).symm.trans_le (l5 (by linarith))
  refine ⟨ε₀, C₁, max ρ₁ (max ρ₂ ρ₃), hε₀, ?_⟩
  intro ρ A φ A₁ φ₁ A' φ' A₁' φ₁' H H' _ _ _ _ _ _ ι ι' N N₁ N' N₁' hρ hA hA₁ hA' hA₁' hι hι' hN hN'
    V T V' T' v a s a' s' x y z x' y' z' e₁ e₁' e₀ e₂ e₀' e₂' hV hV' U k c L L' W w hT hT' w₁ hs hs'
    he₀ he₀'
  simp only [max_le_iff] at hρ
  obtain ⟨P, P₁, p1, p2⟩ := h2 hρ.2.1 hε₀.le (s1.mono hA l1) (s1.mono hA₁ l1) hι hN
  obtain ⟨P', P₁', p1', p2'⟩ := h3 hρ.2.2 hε₀.le (s1'.mono hA' l2) (s1'.mono hA₁' l2) hι' hN'
  have hk : M₀ * (1 + |Z.exchange| / Z.r) ≤ k := by
    rw [le_div_iff₀ Z.r_pos, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ Z.r_pos.ne']
    refine le_trans ?_ hM
    gcongr
    exact hr.trans (min_le_right _ _)
  have hB' : borderedHessian he' u' A₁' φ₁' (fun j => G' j ρ) V' 0 =
      pathHessian he' u' (-1) A₁' φ₁' V' := by
    ext t y
    simp [borderedHessian]
  have hW0 : 0 ≤ W := by positivity
  have hεW : ε₀ * W ≤ ε * W := mul_le_mul_of_nonneg_right l4 hW0
  have l6 : C₂ * ε₀ * W ≤ ε * W := mul_le_mul_of_nonneg_right (l5 (by linarith)) hW0
  have l7 : C₃ * ε₀ * W ≤ ε * W := mul_le_mul_of_nonneg_right (l5 (by linarith)) hW0
  obtain ⟨q1, q2⟩ := p2 (v := v) (W := W) hV (by
    have := add_nonneg (norm_nonneg v) (by positivity : 0 ≤ ‖ι' V'‖ + ‖L'‖ + ‖x'‖ + ‖y'‖)
    change ‖ι V‖ + ‖L‖ + ‖x‖ + ‖y‖ ≤ ‖ι V‖ + ‖v‖ + ‖L‖ + ‖x‖ + ‖y‖ + _
    linarith) he₀.2.1 he₀.2.2
  obtain ⟨q1', q2'⟩ := p2' (v := 0) (W := W) hV' (by
    rw [hB']
    exact le_add_of_nonneg_left (by positivity)) he₀'.2.1 he₀'.2.2
  have h5 := @h1 ρ k (both A₁ A₁') (both φ₁ φ₁') (both (SquarePaths H) (SquarePaths H'))
    (both inferInstance inferInstance) (both inferInstance inferInstance)
    (both inferInstance inferInstance) (both ι ι') (both P P') (both P₁ P₁') hρ.1 hk
    (mul_div_cancel₀ _ Z.r_pos.ne').le (both (s1.mono hA₁ l4) (s1'.mono hA₁' l4)) (both hι hι')
    (both p1 p1') (both V V') (both T T') (both v 0) (both a a') (both s s') (both x x') (both y y')
    (both z z') (both (U.symm (adjoint N₁ (ι V) + e₁) - adjoint P₁ (ι V))
      (U.symm (adjoint N₁' (ι' V') + e₁') - adjoint P₁' (ι' V'))) (both e₀ e₀')
    (both (N (U x) - P x + e₂) (N' (U x') - P' x' + e₂')) (both hV hV')
  simp only [Fintype.sum_bool] at h5
  dsimp only [both] at h5
  rw [hB', norm_zero, add_zero] at h5
  have h6 := h5 (both ⟨hT.1, hT.2.trans (add_le_add_right hεW _)⟩
    ⟨hT'.1, hT'.2.trans (add_le_add_right hεW _)⟩) (both hs hs')
    (both ⟨he₀.1.trans hεW, q1.trans l6, q2.trans l6⟩
      ⟨he₀'.1.trans hεW, q1'.trans l7, q2'.trans l7⟩)
  rw [norm_sub_smul_add U, norm_sub_smul_add U, ← add_assoc (P x), add_sub_cancel,
    ← add_assoc (P' x'), add_sub_cancel] at h6
  exact h6

end SeibergWitten.VortexSurface
