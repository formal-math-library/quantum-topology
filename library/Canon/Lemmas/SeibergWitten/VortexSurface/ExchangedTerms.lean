/-
The terms of the equations near two exchanged curves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangeSizes
import Canon.Lemmas.SeibergWitten.VortexSurface.PairRanges

/-!
# The terms of the equations near exchanged curves

Two copies of a three-manifold with holomorphic curves and wide strips have a complex structure
which exchanges them in the cores. On smooth functions and test fields we collect the terms of the
linearised equations on the way to their complex linear part.

## Main result

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_hasLinearTerms`: **the terms** of the
  equations for both copies.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Functions that are smaller than the sum of two others. -/
private theorem norm_le_mul_add_of_ae_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : Lp E 2 μ} {u v : Lp F 2 μ} {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ k * (‖u t‖ + ‖v t‖)) : ‖f‖ ≤ k * (‖u‖ + ‖v‖) := by
  have h1 (u : Lp F 2 μ) : ∃ w : Lp ℝ 2 μ, w =ᵐ[μ] (fun t => ‖u t‖) ∧ ‖w‖ = ‖u‖ :=
    ⟨(Lp.memLp u).norm.toLp _, MemLp.coeFn_toLp _, by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]⟩
  obtain ⟨w, hw, hw'⟩ := h1 u
  obtain ⟨w', hw₁, hw₁'⟩ := h1 v
  rw [← hw', ← hw₁']
  refine (Lp.norm_le_norm_of_ae_le (g := k • (w + w')) ?_).trans ?_
  · filter_upwards [h, hw, hw₁, Lp.coeFn_smul k (w + w'), Lp.coeFn_add w w'] with t h1 h2 h3 h4 h5
    rw [h4, Pi.smul_apply, h5, Pi.add_apply, h2, h3, norm_smul, Real.norm_of_nonneg hk,
      Real.norm_of_nonneg (by positivity)]
    exact h1
  · rw [norm_smul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hk

/-- Paths of functions that are smaller than the sum of two others. -/
private theorem norm_le_mul_add_of_isPlanePath {d : ℕ} {α β : ℝ}
    {s a a' : ℂ → EuclideanSpace ℂ (Fin d)} {z x x' : SquarePaths (IntervalFunctions d α β)}
    (hz : IsPlanePath s z) (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ z, ‖s z‖ ≤ k * (‖a z‖ + ‖a' z‖)) : ‖z‖ ≤ k * (‖x‖ + ‖x'‖) := by
  refine norm_le_mul_add_of_ae_le hk ?_
  filter_upwards [hz, hx, hx'] with t h1 h2 h3
  refine norm_le_mul_add_of_ae_le hk ?_
  filter_upwards [h1, h2, h3] with s h1 h2 h3
  rw [h1, h2, h3]
  exact h _

/-- Products of bounds. -/
private theorem le_mul_of_le_mul {t δ ε W s w : ℝ} (hδ : 0 ≤ δ) (hε : 4 * δ ≤ ε) (hW : W ≤ 2 * s)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (h : t ≤ 2 * δ * W * w) : t ≤ ε * (s * w) := by
  have h1 := mul_le_mul_of_nonneg_left hW (mul_nonneg zero_le_two hδ)
  rw [← mul_assoc ε]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hε hs]) hw)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g m m' : ℕ} {Z : StripSize g} {H H' : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-! ### Paths -/

section Paths

variable {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)} {v w : SquarePaths H}
  {v' w' : SquarePaths H'}

/-- The components of a path. -/
theorem StripSize.lpPairs_paths : lpPairs _ H _ H' (Z.paths x v x' v') =
    ((dilatedPath Z.c_pos x, v), dilatedPath Z.c_pos x', v') :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The norms of the components. -/
private theorem norm_le_paths : ‖x‖ ≤ ‖Z.paths x v x' v'‖ ∧ ‖v‖ ≤ ‖Z.paths x v x' v'‖ ∧
    ‖x'‖ ≤ ‖Z.paths x v x' v'‖ ∧ ‖v'‖ ≤ ‖Z.paths x v x' v'‖ := by
  have h1 := norm_lpPairs_le (Z.paths x v x' v')
  rw [StripSize.lpPairs_paths] at h1
  simpa only [LinearIsometryEquiv.norm_map] using h1

/-- The norm of a path. -/
private theorem norm_paths_le : ‖Z.paths x v x' v'‖ ≤ ‖x‖ + ‖v‖ + (‖x'‖ + ‖v'‖) := by
  have h1 := norm_le_lpPairs (Z.paths x v x' v')
  rw [StripSize.lpPairs_paths] at h1
  simpa only [LinearIsometryEquiv.norm_map] using h1

/-- The products of a path. -/
private theorem inner_paths (q : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))) : ⟪Z.paths x v x' v', q⟫ =
    ⟪dilatedPath Z.c_pos x, (lpPairs _ H _ H' q).1.1⟫ + ⟪v, (lpPairs _ H _ H' q).1.2⟫ +
      (⟪dilatedPath Z.c_pos x', (lpPairs _ H _ H' q).2.1⟫ + ⟪v', (lpPairs _ H _ H' q).2.2⟫) := by
  have h1 := inner_lpPairs (Z.paths x v x' v') q
  rwa [StripSize.lpPairs_paths] at h1

/-- Sums of paths. -/
private theorem paths_add : Z.paths x v x' v' + Z.paths y w y' w' =
    Z.paths (x + y) (v + w) (x' + y') (v' + w') := by
  simp only [StripSize.paths, ← map_add, Prod.mk_add_mk]

/-- The components of the adjoint of the inverse operators. -/
private theorem lpPairs_adjoint_greens [CompleteSpace H] [CompleteSpace H'] (R : PathOperator H)
    (R' : PathOperator H') (q : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))) :
    lpPairs _ H _ H' (adjoint (Z.greens R R') q) =
      ((adjoint Z.green (lpPairs _ H _ H' q).1.1, R (lpPairs _ H _ H' q).1.2),
        adjoint Z.green (lpPairs _ H _ H' q).2.1, R' (lpPairs _ H _ H' q).2.2) := by
  rw [StripSize.greens, adjoint_greenSum, adjoint_greenSum, adjoint_greenSum,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
  exact lpPairs_greenSum _ _ _ _ q

end Paths

/-! ### Fields -/

section Fields

variable {θ : ℝ → Y → ℝ} {T : ℝ → Y → SpinorPair}
  (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
  (hT : IsTestField univ T)
include hθ hT

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Both parts of a test field. -/
private theorem isTestField_parts : IsTestField univ (fun t y => θ t y • T t y) ∧
    IsTestField univ (fun t y => (1 - θ t y) • T t y) :=
  ⟨hT.of_eq_zero (hθ.smul hT.1) fun t y h => by rw [h, smul_zero],
    hT.of_eq_zero ((contMDiff_const.sub hθ).smul hT.1) fun t y h => by rw [h, smul_zero]⟩

/-- A test field is the sum of its parts. -/
private theorem map_eq_add_of_inner [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) :
    ι T = ι (fun t y => θ t y • T t y) + ι fun t y => (1 - θ t y) • T t y := by
  obtain ⟨h1, h2⟩ := isTestField_parts hθ hT
  have h3 := map_add_smul_of_inner he hι h1 h2 1
  rw [one_smul] at h3
  rw [← h3]
  exact congrArg ι (funext₂ fun t y => by module)

end Fields

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℂ → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {G' : Fin m' → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ}

/-- The size of the change of a core. -/
theorem CurveCopy.IsExchangeable.exchange_div_nonneg (hP : P.IsExchangeable Z f G) :
    0 ≤ Z.exchange / Z.r := by
  have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((abs_nonneg _).trans (hP.abs_deriv_le 0).1)
  have h2 := Z.r_pos
  rwa [show 8 * (Z.exchange / (8 * Z.r)) = Z.exchange / Z.r by field_simp] at h1

/-- The formal adjoint of the linearised equations. -/
private theorem eventually_integral_eq [T2Space Y] [CompactSpace Y]
    (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') :
    ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V T : ℝ → Y → SpinorPair, IsTestField univ V →
      IsTestField univ T → ∫ p : ℝ × Y, ⟪P.hessian (-1) r ρ V p.1 p.2, T p.1 p.2⟫
        ∂(volume.prod (frameVolume P.frame)) = ∫ p : ℝ × Y, ⟪V p.1 p.2, P.hessian 1 r ρ T p.1 p.2⟫
          ∂(volume.prod (frameVolume P.frame)) := by
  obtain ⟨Z₀, b, Start, C, hS, -, -, -, h1⟩ := hP.exists_start
  filter_upwards [h1] with ρ h1 r hr V T hV hT
  have h2 := hS.isNear (h1 r hr)
  have h3 := integral_inner_pathHessian (he := P.isFrame) hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero h2.contMDiff_form h2.contMDiff_spinor hV hT (-1)
  rwa [neg_neg] at h3

/-- **The term `T` of the equations for the fields `V` and `V'`** over both copies is bounded. Away
from the curve, it is small against the adjoint equations. -/
private structure IsSmallRest (P P' : CurveCopy Y g) (M δ r ρ : ℝ) (V V' T : ℝ → Y → SpinorPair) :
    Prop where
  isTestField : IsTestField univ T
  pathMean_le : pathMean P.frame T ≤ M * (pathMean P.frame V + pathMean P'.frame V')
  abs_integral_le {X : ℝ → Y → SpinorPair} (hX : IsTestField univ X) :
    |∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * ⟪T p.1 p.2, X p.1 p.2⟫
      ∂(volume.prod (frameVolume P.frame))| ≤
        δ * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) + pathMean P'.frame V' +
          pathMean P'.frame (P'.hessian (-1) r ρ V')) *
            (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X))

/-- The size of what is added to the equations on the strip. -/
private theorem norm_stripRest_le (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hB : P.Mixes B)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest Z.α Z.β a)
    (ha' : IsStripTest Z.α Z.β a') {x x' z : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (hx : IsPlanePath a x) (hx' : IsPlanePath a' x')
    (hz : IsPlanePath (P.stripRest P' B a a') z) :
    ‖z‖ ≤ Z.exchange / Z.r * (‖x‖ + ‖x'‖) := by
  have h2 := norm_cutStrip_le hη.mem_Icc (τ := 1) fun _ => ⟨zero_le_one, le_rfl⟩
  exact norm_le_mul_add_of_isPlanePath hz hx hx' hP.exchange_div_nonneg fun w =>
    ((h.cutStrip_turnStrip hP hX hη hB ha ha').2.2 w).trans
      (mul_le_mul_of_nonneg_left (add_le_add (h2 a w) (h2 a' w)) hP.exchange_div_nonneg)

section Terms

variable [CompleteSpace H] [CompleteSpace H'] {ρ r M δ : ℝ} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
  {V V' U U' F F' X X' : ℝ → Y → SpinorPair}
  {x x' y y' z z' : SquarePaths (IntervalFunctions g Z.α Z.β)}
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
  {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {b' : ℝ →ᵇ H' →L[ℝ] H'}
  {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}
  {p q w : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
    WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The equations and the adjoint equations for both copies. -/
private theorem inner_adjoint_greens_eq (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (ha : P.curve.IsTest Z a V x y) (ha' : P'.curve.IsTest Z a' V' x' y')
    (hp : Z.greens R R' p = Z.paths x (ι V) x' (ι' V'))
    (hq : R (lpPairs _ H _ H' q).1.2 = ι X) (hq' : R' (lpPairs _ H _ H' q).2.2 = ι' X')
    (h1 : ⟪ι (P.hessian (-1) r ρ V), ι X⟫ = ⟪ι V, ι (P.hessian 1 r ρ X)⟫)
    (h2 : ⟪ι' (P'.hessian (-1) r ρ V'), ι' X'⟫ = ⟪ι' V', ι' (P'.hessian 1 r ρ X')⟫) :
    ⟪Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')),
        adjoint (Z.greens R R') q⟫ =
      ⟪Z.greens R R' p, (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β)
        H').symm ((greenOperator (adjoint Z.green) (adjointTerm (P.curve.stripTerm Z))
          (lpPairs _ H _ H' q).1.1, ι (P.hessian 1 r ρ X)),
            greenOperator (adjoint Z.green) (adjointTerm (P'.curve.stripTerm Z))
              (lpPairs _ H _ H' q).2.1, ι' (P'.hessian 1 r ρ X'))⟫ := by
  have h3 : lpPairs _ H _ H' (Z.greens R R' p) = ((dilatedPath Z.c_pos x, ι V),
      dilatedPath Z.c_pos x', ι' V') := by rw [hp, StripSize.lpPairs_paths]
  have h4 : lpPairs _ H _ H' (Z.greens R R' p) =
      ((Z.green (lpPairs _ H _ H' p).1.1, adjoint R (lpPairs _ H _ H' p).1.2),
        Z.green (lpPairs _ H _ H' p).2.1, adjoint R' (lpPairs _ H _ H' p).2.2) :=
    lpPairs_greenSum _ _ _ _ p
  have h5 := inner_greenOperator_adjoint Z.green (P.curve.stripTerm Z) (lpPairs _ H _ H' p).1.1
    (lpPairs _ H _ H' q).1.1
  have h6 := inner_greenOperator_adjoint Z.green (P'.curve.stripTerm Z) (lpPairs _ H _ H' p).2.1
    (lpPairs _ H _ H' q).2.1
  rw [h3] at h4
  have h7 : Z.green (lpPairs _ H _ H' p).1.1 = dilatedPath Z.c_pos x := congrArg (·.1.1) h4.symm
  have h8 : Z.green (lpPairs _ H _ H' p).2.1 = dilatedPath Z.c_pos x' := congrArg (·.2.1) h4.symm
  rw [P.curve.greenOperator_stripTerm hα hβ ha.isStripTest ha.isPlanePath
    ha.isPlanePath_wideOperator h7, h7] at h5
  rw [P'.curve.greenOperator_stripTerm hα hβ ha'.isStripTest ha'.isPlanePath
    ha'.isPlanePath_wideOperator h8, h8] at h6
  rw [hp, inner_paths, inner_paths, lpPairs_adjoint_greens, ContinuousLinearEquiv.apply_symm_apply]
  simp only [hq, hq', h1, h2, h5, h6]

variable [CompactSpace Y] (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C) {K₀ K₀' : ℝ}
  {E₀ E₀' : Fin g → Set ℂ} (hθ : P.curve.IsInner P.isFrame P.field K₀ E₀ P.weight)
  (hθ' : P'.curve.IsInner P'.isFrame P'.field K₀' E₀' P'.weight)
  (h1 : IsSmallRest P P' M δ r ρ V V' F) (h2 : IsSmallRest P' P M δ r ρ V' V F')
include hρ hθ hθ' h1 h2

/-- The terms near the curves and away from the curves. -/
private theorem paths_eq_add : Z.paths z (ι F) z' (ι' F') =
    Z.paths z (ι fun t y => P.weight t y • F t y) z' (ι' fun t y => P'.weight t y • F' t y) +
      Z.paths 0 (ι fun t y => (1 - P.weight t y) • F t y) 0
        (ι' fun t y => (1 - P'.weight t y) • F' t y) := by
  rw [paths_add, add_zero, add_zero, ← map_eq_add_of_inner hθ.hasBoundedDerivs.contMDiff
    h1.isTestField P.isFrame hρ.inner_eq, ← map_eq_add_of_inner hθ'.hasBoundedDerivs.contMDiff
      h2.isTestField P'.isFrame hρ.inner_eq']

omit [CompactSpace Y] in
/-- The terms away from the curves are small against the adjoint equations. -/
private theorem abs_inner_le (hδ : 0 ≤ δ) (hr : r ∈ Icc (0 : ℝ) (1 / 2)) {W : ℝ} (hW : 0 ≤ W)
    (hW' : W = pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
      pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V'))
    (hX : IsTestField univ X) (hX' : IsTestField univ X') (hq : R (lpPairs _ H _ H' q).1.2 = ι X)
    (hq' : R' (lpPairs _ H _ H' q).2.2 = ι' X') (hw : (lpPairs _ H _ H' w).1.2 =
      ι (P.hessian 1 r ρ X)) (hw' : (lpPairs _ H _ H' w).2.2 = ι' (P'.hessian 1 r ρ X')) :
    |⟪Z.paths 0 (ι fun t y => (1 - P.weight t y) • F t y) 0
        (ι' fun t y => (1 - P'.weight t y) • F' t y), adjoint (Z.greens R R') q⟫| ≤
      2 * δ * W * (‖adjoint (Z.greens R R') q‖ + ‖w - firstPaths w‖) := by
  obtain ⟨-, h3, -, h4⟩ := norm_lpPairs_le (adjoint (Z.greens R R') q)
  obtain ⟨h5, h6⟩ := norm_le_sub_firstPaths w
  have h7 := h1.abs_integral_le hX
  have h8 := h2.abs_integral_le hX'
  rw [← hW'] at h7
  rw [show pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') +
    pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) = W by rw [hW']; ring] at h8
  rw [lpPairs_adjoint_greens] at h3 h4
  dsimp only at h3 h4
  rw [hq, norm_eq_pathMean_of_inner hρ.inner_eq hX] at h3
  rw [hq', norm_eq_pathMean_of_inner hρ.inner_eq' hX'] at h4
  rw [hw, norm_eq_pathMean_of_inner hρ.inner_eq (hρ.isTestField hr 1 hX)] at h5
  rw [hw', norm_eq_pathMean_of_inner hρ.inner_eq' (hρ.isTestField' hr 1 hX')] at h6
  rw [inner_paths, lpPairs_adjoint_greens, map_zero, inner_zero_left, zero_add, inner_zero_left,
    zero_add]
  dsimp only
  rw [hq, hq', hρ.inner_eq _ _ (isTestField_parts hθ.hasBoundedDerivs.contMDiff
    h1.isTestField).2 hX, hρ.inner_eq' _ _ (isTestField_parts hθ'.hasBoundedDerivs.contMDiff
      h2.isTestField).2 hX']
  simp only [real_inner_smul_left]
  refine (abs_add_le _ _).trans ((add_le_add h7 h8).trans ?_)
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (b := _) (c := 2 * (‖adjoint (Z.greens R R') q‖ +
    ‖w - firstPaths w‖)) (by linarith) (mul_nonneg hδ hW)).trans_eq (by ring)

/-- The size of the terms near the curves. -/
private theorem norm_paths_parts_le {k : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M) (hV : IsTestField univ V)
    (hV' : IsTestField univ V') (hz : ‖z‖ ≤ k * (‖x‖ + ‖x'‖)) (hz' : ‖z'‖ ≤ k * (‖x'‖ + ‖x‖)) :
    ‖Z.paths z (ι fun t y => P.weight t y • F t y) z' (ι' fun t y => P'.weight t y • F' t y)‖ ≤
      4 * (k + M) * ‖Z.paths x (ι V) x' (ι' V')‖ := by
  have key {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ : ℝ → Y → ℝ}
      {T : ℝ → Y → SpinorPair} (hT : IsTestField univ T) (hθ1 : ∀ t y, θ t y ∈ Icc (0 : ℝ) 1) :
      pathMean e (fun t y => θ t y • T t y) ≤ pathMean e T :=
    (hT.isCompactPath.pathMean_le_mul he zero_le_one fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (hθ1 t y).1]
      exact mul_le_mul_of_nonneg_right (hθ1 t y).2 (norm_nonneg _)).trans_eq (one_mul _)
  obtain ⟨h3, h4, h5, h6⟩ := norm_le_paths (Z := Z) (x := x) (v := ι V) (x' := x') (v' := ι' V')
  have h7 := (key P.isFrame h1.isTestField hθ.mem_Icc).trans h1.pathMean_le
  have h8 := (key P'.isFrame h2.isTestField hθ'.mem_Icc).trans h2.pathMean_le
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq
    (isTestField_parts hθ.hasBoundedDerivs.contMDiff h1.isTestField).1] at h7
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq'
    (isTestField_parts hθ'.hasBoundedDerivs.contMDiff h2.isTestField).1] at h8
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq hV, ← norm_eq_pathMean_of_inner hρ.inner_eq' hV']
    at h7 h8
  refine norm_paths_le.trans ?_
  linarith [mul_le_mul_of_nonneg_left h3 hk, mul_le_mul_of_nonneg_left h5 hk,
    mul_le_mul_of_nonneg_left h4 hM, mul_le_mul_of_nonneg_left h6 hM]

omit hρ h1 h2 in
variable [T2Space Y] in
/-- The terms of the equations, if the rest is small. -/
private theorem exists_hasLinearTerms_of_isSmallRest
    (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C) (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h1 : ∀ V X : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ X →
      ∫ p : ℝ × Y, ⟪P.hessian (-1) r ρ V p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)) =
        ∫ p : ℝ × Y, ⟪V p.1 p.2, P.hessian 1 r ρ X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)))
    (h2 : ∀ V X : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ X →
      ∫ p : ℝ × Y, ⟪P'.hessian (-1) r ρ V p.1 p.2, X p.1 p.2⟫
        ∂(volume.prod (frameVolume P'.frame)) =
          ∫ p : ℝ × Y, ⟪V p.1 p.2, P'.hessian 1 r ρ X p.1 p.2⟫
            ∂(volume.prod (frameVolume P'.frame))) :
    ∃ 𝒯 v, Dense 𝒯 ∧ ∀ {κ K C₁ ε : ℝ} {S E : PathOperator (WithLp 2 (WithLp 2
        (IntervalFunctions g Z.α Z.β × H) × WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {m₀ : ℕ}
      {c : Fin m₀ → SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {a a' V V' U U' F F' x x' y y' z z' q u d},
      P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z' →
      IsSmallRest P P' M δ r ρ V V' (P.rest ρ V F) →
      IsSmallRest P' P M δ r ρ V' V (P'.rest ρ V' F') →
      Z.greens R R' q = Z.paths x (ι V) x' (ι' V') →
      u = Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')) →
      d = Z.paths z (ι fun t y => P.weight t y • P.rest ρ V F t y) z'
        (ι' fun t y => P'.weight t y • P'.rest ρ V' F' t y) →
      S (Z.greens R R' q) = Z.paths 0 (ι fun t y => (1 - P.weight t y) • P.rest ρ V F t y) 0
        (ι' fun t y => (1 - P'.weight t y) • P'.rest ρ V' F' t y) →
      Z.exchange / Z.r + M ≤ C₁ → 4 * δ ≤ ε →
      ‖E (Z.greens R R' q)‖ ≤ 4 * C₁ * (‖Z.greens R R' q‖ + ‖firstPaths u‖) →
      ‖E (Z.greens R R' q) + J.compLpL 2 volume (E (J.compLpL 2 volume (Z.greens R R' q)))‖ ≤
        ε * (‖Z.greens R R' q‖ + ‖u‖) →
      (∀ y : Fin m₀ → ℝ, ‖Z.greens R R' q‖ + ‖y‖ ≤
        K * ‖u - r • d + κ • E (Z.greens R R' q) + ∑ i, y i • c i‖) →
      HasLinearTerms κ K (4 * C₁) ε r (Z.greens R R')
        (greenSum (greenSum (greenOperator Z.green (P.curve.stripTerm Z))
            (greenOperator (adjoint R) (adjointTerm b)))
          (greenSum (greenOperator Z.green (P'.curve.stripTerm Z))
            (greenOperator (adjoint R') (adjointTerm b'))))
        E firstPaths (J.compLpL 2 volume) (onUnknowns (Z.greens R R') J C) S c 𝒯 v q u d := by
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = {p | ∃ X X', IsTestField univ X ∧ IsTestField univ X' ∧
    R (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H' p).1.2 = ι X ∧
      R' (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H' p).2.2 =
        ι' X'} := ⟨_, rfl⟩
  have h3 : ∀ p ∈ 𝒯, ∃ X X', IsTestField univ X ∧ IsTestField univ X' ∧
    R (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H' p).1.2 = ι X ∧
      R' (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H' p).2.2 =
        ι' X' := fun p hp => by rwa [h𝒯] at hp
  choose! X X' h3 h4 h5 h6 using h3
  refine ⟨𝒯, fun p => (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β)
    H').symm ((greenOperator (adjoint Z.green) (adjointTerm (P.curve.stripTerm Z))
      (lpPairs _ H _ H' p).1.1, ι (P.hessian 1 r ρ (X p))),
        greenOperator (adjoint Z.green) (adjointTerm (P'.curve.stripTerm Z))
          (lpPairs _ H _ H' p).2.1, ι' (P'.hessian 1 r ρ (X' p))), ?_, ?_⟩
  · rw [h𝒯]
    refine (dense_lpPairs dense_univ hρ.isPairOperator.dense dense_univ
      hρ.isPairOperator'.dense).mono ?_
    rintro p ⟨⟨-, X, h7, h8⟩, -, X', h9, h10⟩
    exact ⟨X, X', h7, h9, h8, h10⟩
  intro κ K C₁ ε S E m₀ c a a' V V' U U' F F' x x' y y' z z' q u d ht hF hF' hq hu hd hS hC₁ hε h7
    h8 h9
  have hV := ht.isTest.isTestField
  have hV' := ht.isTest'.isTestField
  obtain ⟨W, hW⟩ : ∃ W, W = pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
    pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') := ⟨_, rfl⟩
  have hW0 : 0 ≤ W ∧ W ≤ 2 * (‖Z.greens R R' q‖ + ‖u‖) := by
    obtain ⟨-, h9, -, h10⟩ := norm_le_paths (Z := Z) (x := x) (v := ι V) (x' := x') (v' := ι' V')
    obtain ⟨-, h11, -, h12⟩ := norm_le_paths (Z := Z) (x := y)
      (v := ι (P.hessian (-1) r ρ V)) (x' := y') (v' := ι' (P'.hessian (-1) r ρ V'))
    rw [hW, ← norm_eq_pathMean_of_inner hρ.inner_eq hV,
      ← norm_eq_pathMean_of_inner hρ.inner_eq' hV',
      ← norm_eq_pathMean_of_inner hρ.inner_eq (hρ.isTestField hr (-1) hV),
      ← norm_eq_pathMean_of_inner hρ.inner_eq' (hρ.isTestField' hr (-1) hV'), hq, hu]
    exact ⟨by positivity, by linarith⟩
  refine ⟨?_, ?_, h7, h8, h9, fun {p} hp => ?_, fun {p} hp => ?_⟩
  · rw [ht.sub_smul_eq h hP hP' hX hX' hα hβ hη hρ hq rfl hr, hu, hd, hS,
      paths_eq_add hρ hθ hθ' hF hF']
  · have h10 := norm_stripRest_le h hP hX hη hρ.mixes ht.isTest.isStripTest ht.isTest'.isStripTest
      ht.isTest.isPlanePath ht.isTest'.isPlanePath ht.isPlanePath
    have h11 := norm_stripRest_le h.symm hP' hX' hη (h.mixes_transpose hρ.mixes)
      ht.isTest'.isStripTest ht.isTest.isStripTest ht.isTest'.isPlanePath ht.isTest.isPlanePath
      ht.isPlanePath'
    rw [hd, hq]
    refine (norm_paths_parts_le hρ hθ hθ' hF hF' hP.exchange_div_nonneg hM hV hV' h10 h11).trans ?_
    gcongr
  · rw [hu]
    refine inner_adjoint_greens_eq hα hβ ht.isTest ht.isTest' hq (h5 p hp) (h6 p hp) ?_ ?_
    · rw [hρ.inner_eq _ _ (hρ.isTestField hr (-1) hV) (h3 p hp),
        hρ.inner_eq _ _ hV (hρ.isTestField hr 1 (h3 p hp)), h1 _ _ hV (h3 p hp)]
    · rw [hρ.inner_eq' _ _ (hρ.isTestField' hr (-1) hV') (h4 p hp),
        hρ.inner_eq' _ _ hV' (hρ.isTestField' hr 1 (h4 p hp)), h2 _ _ hV' (h4 p hp)]
  · rw [hS]
    refine le_mul_of_le_mul hδ hε hW0.2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_inner_le hρ hθ hθ' hF hF' hδ hr hW0.1 hW
        (h3 p hp) (h4 p hp) (h5 p hp) (h6 p hp) ?_ ?_)
    · exact congrArg (·.1.2) ((lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β)
        H').apply_symm_apply _)
    · exact congrArg (·.2.2) ((lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β)
        H').apply_symm_apply _)

end Terms

/-- **The terms of the equations** for both copies, on smooth functions and test fields. The
solutions of the adjoint equations are dense, and the bound `M` does not depend on the scale `ρ`. -/
theorem CurveCopy.AreExchanged.exists_hasLinearTerms [T2Space Y] [CompactSpace Y]
    (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hf : IsProfile (1 / 2) f) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ}
    (hη : IsEdgeCutoff Z.p₁ Z.q η) {K₀ : ℝ} {E₀ E₀' : Fin g → Set ℂ}
    (hθ : P.curve.IsInner P.isFrame P.field K₀ E₀ P.weight)
    (hθ' : P'.curve.IsInner P'.isFrame P'.field K₀ E₀' P'.weight) :
    ∃ M, 0 ≤ M ∧ ∀ ε > 0, ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {b : ℝ →ᵇ H →L[ℝ] H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {b' : ℝ →ᵇ H' →L[ℝ] H'} {B J C}, P.HasOperators Z P' B ρ ι R b ι' R' b' J C →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∃ S 𝒯 v, ‖S‖ ≤ 2 * M ∧ Dense 𝒯 ∧ ∀ {a a' V V' x x' y y' q u},
        P.curve.IsTest Z a V x y → P'.curve.IsTest Z a' V' x' y' →
        Z.greens R R' q = Z.paths x (ι V) x' (ι' V') →
        u = Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')) →
        ∃ U U' F F' z z', P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z' ∧
          ∀ {κ K C₁ : ℝ} {E : PathOperator (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
            WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {m₀ : ℕ} {c : Fin m₀ → SquarePaths
              (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
                WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {d},
          d = Z.paths z (ι fun t y => P.weight t y • P.rest ρ V F t y) z'
            (ι' fun t y => P'.weight t y • P'.rest ρ V' F' t y) → Z.exchange / Z.r + M ≤ C₁ →
          ‖E (Z.greens R R' q)‖ ≤ 4 * C₁ * (‖Z.greens R R' q‖ + ‖firstPaths u‖) →
          ‖E (Z.greens R R' q) + J.compLpL 2 volume (E (J.compLpL 2 volume (Z.greens R R' q)))‖ ≤
            ε * (‖Z.greens R R' q‖ + ‖u‖) →
          (∀ y : Fin m₀ → ℝ, ‖Z.greens R R' q‖ + ‖y‖ ≤
            K * ‖u - r • d + κ • E (Z.greens R R' q) + ∑ i, y i • c i‖) →
          HasLinearTerms κ K (4 * C₁) ε r (Z.greens R R')
            (greenSum (greenSum (greenOperator Z.green (P.curve.stripTerm Z))
                (greenOperator (adjoint R) (adjointTerm b)))
              (greenSum (greenOperator Z.green (P'.curve.stripTerm Z))
                (greenOperator (adjoint R') (adjointTerm b'))))
            E firstPaths (J.compLpL 2 volume) (onUnknowns (Z.greens R R') J C) S c 𝒯 v q u d := by
  obtain ⟨M, D, hM⟩ := h.exists_rest_le hP hP' hX hX' hf hθ hθ'
  obtain ⟨M', D', hM'⟩ := h.symm.exists_rest_le hP' hP hX' hX hf hθ' hθ
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = max |M| |M'| := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M₁ := hM₁ ▸ (abs_nonneg M).trans (le_max_left _ _)
  have hmax (M₀ : ℝ) (h : |M₀| ≤ M₁) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      M₀ * (s + t) ≤ M₁ * (s + t) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (add_nonneg hs ht)
  refine ⟨M₁, hM₀, fun ε hε => ?_⟩
  filter_upwards [hM (ε / 4) (by positivity), hM' (ε / 4) (by positivity),
    eventually_integral_eq hP hX, eventually_integral_eq hP' hX',
    h.eventually_exists_isTestPair hP hP' hX hX' hη hα hβ,
    h.eventually_exists_restOperator.{_, 0, 0, 0, 0} hP hP' hX hX' hθ hθ' hM₀] with ρ
    hM hM' h1 h2 h3 h4 H H' _ _ _ _ _ _ ι R b ι' R' b' B J C hρ r hr
  have hB := hρ.mixes
  have hB' := h.mixes_transpose hB
  obtain ⟨S, hS₁, hS₂⟩ := h4 B hB
    (fun V V' U U' F hV hV' hU hU' hF => (hM B hB V V' U U' F hV hV' hU hU' hF).2.1.trans
      (hmax M (hM₁ ▸ le_max_left _ _) (pathMean_nonneg _) (pathMean_nonneg _)))
    (fun V V' U U' F hV hV' hU hU' hF => (hM' _ hB' V V' U U' F hV hV' hU hU' hF).2.1.trans
      (hmax M' (hM₁ ▸ le_max_right _ _) (pathMean_nonneg _) (pathMean_nonneg _)))
    (H₁ := IntervalFunctions g Z.α Z.β) (H₃ := IntervalFunctions g Z.α Z.β) hρ.inner_eq
    hρ.inner_eq' (hρ.isPairOperator.dense_testFields hρ.inner_eq)
    (hρ.isPairOperator'.dense_testFields hρ.inner_eq')
  obtain ⟨𝒯, v, h𝒯, h5⟩ := exists_hasLinearTerms_of_isSmallRest hθ hθ' hρ h hP hP' hX hX' hα hβ hη
    hr hM₀ (by positivity : 0 ≤ ε / 4) (h1 _ hr) (h2 _ hr)
  refine ⟨S, 𝒯, v, S.opNorm_le_bound (by positivity) hS₁, h𝒯, ?_⟩
  intro a a' V V' x x' y y' q u hV hV' hq hu
  obtain ⟨U, U', F, F', z, z', ht⟩ := h3 B hB hV hV'
  refine ⟨U, U', F, F', z, z', ht, fun hd hC₁ h7 h8 h9 => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hM B hB V V' U U' F hV.isTestField hV'.isTestField ht.turns ht.turns'
    ht.turns_hessian
  obtain ⟨k1', k2', k3'⟩ := hM' _ hB' V' V U' U F' hV'.isTestField hV.isTestField ht.turns' ht.turns
    ht.turns_hessian'
  refine h5 ht ⟨k1, k2.trans (hmax M (hM₁ ▸ le_max_left _ _) (pathMean_nonneg _)
    (pathMean_nonneg _)), fun hX => (k3 _ hr).2.2 _ hX⟩ ⟨k1', k2'.trans (hmax M'
      (hM₁ ▸ le_max_right _ _) (pathMean_nonneg _) (pathMean_nonneg _)),
        fun hX => (k3' _ hr).2.2 _ hX⟩ hq hu hd ?_ hC₁ (mul_div_cancel₀ ε four_ne_zero).le h7 h8 h9
  rw [hq, StripSize.paths, StripSize.paths, map_zero]
  exact hS₂ (dilatedPath Z.c_pos x) (dilatedPath Z.c_pos x') V V' U U' F F' hV.isTestField
    hV'.isTestField ht.turns ht.turns' ht.turns_hessian ht.turns_hessian'

end SeibergWitten.VortexSurface
