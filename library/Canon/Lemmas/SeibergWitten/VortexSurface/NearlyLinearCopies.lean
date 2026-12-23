/-
The equations near exchanged curves and their complex linear part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearTests
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Nearly complex linear equations for two copies

Two copies of a three-manifold with holomorphic curves and wide strips have a complex structure
which exchanges them in the cores. The linearised equations near the curves are operators on paths.
The complex structure adds bounded terms to them, and terms which the operators bound. The bounds do
not depend on the scale.

## Main definition

* `SeibergWitten.VortexSurface.CurveCopy.HasMildChange`: the pairs of both copies are near each
  other where the copies are exchanged.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_isNearlyLinearPath`: **the equations
  are nearly complex linear** beside each other.
* `SeibergWitten.VortexSurface.WideCurve.HasPartner.exists_isNearlyLinear`: the static equations for
  a curve and its partner, with couplings.
* `SeibergWitten.VortexSurface.WideCurve.HasPartner.exists_isNearlyLinear_of_tendsto`: the static
  limits of the equations for a moving curve and its partner, with couplings.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace Topology
open private exists_eq_termSum tendsto_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Sum
open private adjoint_termSum from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ChangedCouplings
open private norm_le_paths norm_paths_le inner_paths lpPairs_adjoint_greens norm_stripRest_le from
  Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTerms
open private denseRange_green hasOperators from
  Canon.Lemmas.SeibergWitten.VortexSurface.LinearLines
open private termSum_add norm_termSum_le norm_smul_coupling_le from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R₃ : PathOperator H₃} {R₄ : PathOperator H₄} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {b₃ : ℝ →ᵇ H₃ →L[ℝ] H₃} {b₄ : ℝ →ᵇ H₄ →L[ℝ] H₄}

/-- The values of four operators beside each other. -/
private theorem lpPairs_greenOperator
    {b : ℝ →ᵇ WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)) →L[ℝ]
      WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄))}
    (hb : ∀ t, b t = termSum (termSum (b₁ t) (b₂ t)) (termSum (b₃ t) (b₄ t)))
    (f : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    lpPairs H₁ H₂ H₃ H₄ (greenOperator (greenSum (greenSum R₁ R₂) (greenSum R₃ R₄)) b f) =
      ((greenOperator R₁ b₁ (lpPairs H₁ H₂ H₃ H₄ f).1.1,
          greenOperator R₂ b₂ (lpPairs H₁ H₂ H₃ H₄ f).1.2),
        greenOperator R₃ b₃ (lpPairs H₁ H₂ H₃ H₄ f).2.1,
          greenOperator R₄ b₄ (lpPairs H₁ H₂ H₃ H₄ f).2.2) := by
  obtain ⟨c, hc⟩ := exists_eq_termSum b₁ b₂
  obtain ⟨c', hc'⟩ := exists_eq_termSum b₃ b₄
  refine (congrArg ((lpProd H₁ H₂ volume).prodCongr (lpProd H₃ H₄ volume))
    (lpProd_greenOperator (b := c) (b' := c') (fun t => by rw [hb, hc, hc']) f)).trans ?_
  exact Prod.ext (lpProd_greenOperator hc _) (lpProd_greenOperator hc' _)

end FurtherProofs.InstantonKnot

namespace SeibergWitten.VortexSurface.CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g : ℕ} {Z : StripSize g}

/-- The change of the pair in the linearised equations, where the copies are exchanged. -/
def change (P : CurveCopy Y g) (s ρ : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  P.cosine y ^ 2 • fieldTerm s (direction P.isFrame P.field y) (P.form' ρ t y - P.form ρ t y)
    (P.spinor' ρ t y - P.spinor ρ t y) (V t y)

/-- **The pairs of both copies are near each other** where the copies are exchanged: in the
linearised equations their difference is a small term, up to bounded terms. -/
def HasMildChange [MeasurableSpace Y] [BorelSpace Y] (P : CurveCopy Y g) : Prop :=
  ∃ M, ∀ᶠ ρ in atTop, ∀ s, s = 1 ∨ s = -1 → ∀ V, IsTestField univ V →
    pathMean P.frame (P.change s ρ V) ≤ M * pathMean P.frame V +
      1 / 8 * pathMean P.frame (pathHessian P.isFrame P.field s (P.form ρ) (P.spinor ρ) V)

/-- The equations at the pairs between those of both copies. -/
private theorem hessian_eq_add_change (P : CurveCopy Y g) (s r ρ : ℝ) (V : ℝ → Y → SpinorPair)
    (t : ℝ) (y : Y) : P.hessian s r ρ V t y = P.hessian s 0 ρ V t y + r • P.change s ρ V t y := by
  rw [P.hessian_eq_add, change, mul_smul]

/-- What the complex structure adds to the equations for fields. -/
private theorem hessian_add_eq (P : CurveCopy Y g) (ρ : ℝ) (V F : ℝ → Y → SpinorPair) (t : ℝ)
    (y : Y) : P.hessian (-1) 0 ρ V t y + F t y = P.rest ρ V F t y - P.change (-1) ρ V t y := by
  have h1 := P.hessian_sub_smul 1 ρ V F t y
  rw [P.hessian_eq_add_change (-1) 1] at h1
  linear_combination (norm := module) -h1

/-- The change of the pair gives test fields. -/
private theorem isTestField_change {P : CurveCopy Y g} {ρ : ℝ} (hρ : ∀ {r : ℝ},
      r ∈ Icc (0 : ℝ) (1 / 2) → ∀ (s : ℝ) {V : ℝ → Y → SpinorPair}, IsTestField univ V →
        IsTestField univ (P.hessian s r ρ V))
    (s : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ (P.change s ρ V) := by
  have h1 : P.change s ρ V = fun t y => (2 : ℝ) • (P.hessian s (1 / 2) ρ V t y -
      P.hessian s 0 ρ V t y) := funext₂ fun t y => by
    rw [P.hessian_eq_add_change s (1 / 2)]
    module
  rw [h1]
  exact ((hρ (r := 1 / 2) (by norm_num) s hV).sub (hρ (r := 0) (by norm_num) s hV)).smul 2

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The change of the pair for the adjoint equations. -/
private theorem inner_change {P : CurveCopy Y g} {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hρ : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (1 / 2) → ∀ (s : ℝ) {V : ℝ → Y → SpinorPair},
      IsTestField univ V → IsTestField univ (P.hessian s r ρ V))
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)))
    {V W : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪ι W, ι (P.change (-1) ρ V)⟫ = ⟪ι (P.change 1 ρ W), ι V⟫ := by
  rw [hι _ _ hW (isTestField_change hρ (-1) hV), hι _ _ (isTestField_change hρ 1 hW) hV]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [change, real_inner_smul_left, real_inner_smul_right, inner_fieldTerm]

variable [T2Space Y] [CompactSpace Y] {f : ℂ → ℝ} {m m' : ℕ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {G' : Fin m' → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ} {ρ : ℝ} {H H' : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {b : ℝ →ᵇ H →L[ℝ] H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
  {b' : ℝ →ᵇ H' →L[ℝ] H'} {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}
  {b₀ : ℝ →ᵇ WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))} {M : ℝ}

variable (P P' B ρ M) in
/-- What is known of one copy. -/
private structure HasBounds : Prop where
  change_le (s : ℝ) (hs : s = 1 ∨ s = -1) (V : ℝ → Y → SpinorPair) (hV : IsTestField univ V) :
    pathMean P.frame (P.change s ρ V) ≤ M * pathMean P.frame V +
      1 / 8 * pathMean P.frame (pathHessian P.isFrame P.field s (P.form ρ) (P.spinor ρ) V)
  rest_le (V V' U U' F : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t))
    (hU' : ∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t))
    (hF : ∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) :
    IsTestField univ (P.rest ρ V F) ∧
      pathMean P.frame (P.rest ρ V F) ≤ M * (pathMean P.frame V + pathMean P'.frame V')

omit [T2Space Y] [CompactSpace Y] in
/-- The change of the pairs is a small term. -/
private theorem norm_change_le (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C) (hM : 0 ≤ M)
    (hb : HasBounds P P' B ρ M) (hb' : HasBounds P' P (fun s => (B s)ᵀ) ρ M) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {V V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V)
    (hV' : IsTestField univ V') {q T : SquarePaths (WithLp 2 (WithLp 2
      (IntervalFunctions g Z.α Z.β × H) × WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
    (h1 : (lpPairs _ H _ H' q).1.2 = ι V) (h2 : (lpPairs _ H _ H' q).2.2 = ι' V')
    (h3 : (lpPairs _ H _ H' T).1.2 = ι (pathHessian P.isFrame P.field s (P.form ρ) (P.spinor ρ) V))
    (h4 : (lpPairs _ H _ H' T).2.2 =
      ι' (pathHessian P'.isFrame P'.field s (P'.form ρ) (P'.spinor ρ) V')) :
    ‖Z.paths 0 (-ι (P.change s ρ V)) 0 (-ι' (P'.change s ρ V'))‖ ≤ 2 * M * ‖q‖ + ‖T‖ := by
  refine norm_paths_le.trans ?_
  rw [norm_zero, norm_neg, norm_neg, zero_add, zero_add]
  have h5 := hb.change_le s hs V hV
  have h6 := hb'.change_le s hs V' hV'
  have h7 := hρ.isTestField (r := 0) (by norm_num) s hV
  have h8 := hρ.isTestField' (r := 0) (by norm_num) s hV'
  rw [P.hessian_zero] at h7
  rw [P'.hessian_zero] at h8
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq (isTestField_change hρ.isTestField s hV),
    ← norm_eq_pathMean_of_inner hρ.inner_eq hV, ← norm_eq_pathMean_of_inner hρ.inner_eq h7, ← h1,
    ← h3] at h5
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq' (isTestField_change hρ.isTestField' s hV'),
    ← norm_eq_pathMean_of_inner hρ.inner_eq' hV', ← norm_eq_pathMean_of_inner hρ.inner_eq' h8,
    ← h2, ← h4] at h6
  obtain ⟨-, n1, -, n2⟩ := norm_lpPairs_le q
  obtain ⟨-, n3, -, n4⟩ := norm_lpPairs_le T
  linarith [mul_le_mul_of_nonneg_left n1 hM, mul_le_mul_of_nonneg_left n2 hM, norm_nonneg T]

omit [T2Space Y] [CompactSpace Y] in
/-- The change of the pairs and the adjoint operators. -/
private theorem inner_eq_inner (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C)
    {V V' W W' : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hW : IsTestField univ W) (hW' : IsTestField univ W')
    {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    {ψ : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
    (h1 : R (lpPairs _ H _ H' ψ).1.2 = ι W) (h2 : R' (lpPairs _ H _ H' ψ).2.2 = ι' W') :
    ⟪adjoint (Z.greens R R') ψ, Z.paths 0 (-ι (P.change (-1) ρ V)) 0 (-ι' (P'.change (-1) ρ V'))⟫ =
      ⟪Z.paths 0 (-ι (P.change 1 ρ W)) 0 (-ι' (P'.change 1 ρ W')), Z.paths x (ι V) x' (ι' V')⟫ := by
  rw [real_inner_comm, inner_paths, inner_paths, lpPairs_adjoint_greens, StripSize.lpPairs_paths]
  simp only [h1, h2, map_zero, inner_zero_left, inner_neg_left, zero_add, real_inner_comm,
    inner_change hρ.isTestField hρ.inner_eq hV hW,
    inner_change hρ.isTestField' hρ.inner_eq' hV' hW']

section Bounds

variable (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
  (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C)
  (hb₀ : ∀ t, b₀ t = termSum (termSum (P.curve.stripTerm Z t) (adjoint (b t)))
    (termSum (P'.curve.stripTerm Z t) (adjoint (b' t))))
  (hM : 0 ≤ M) (hb : HasBounds P P' B ρ M) (hb' : HasBounds P' P (fun s => (B s)ᵀ) ρ M)
include h hP hP' hX hX' hα hβ hη hρ hb₀ hM hb hb'

/-- **What the complex structure adds**, up to the change of the pairs. -/
private theorem norm_sub_le {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    {V V' U U' F F' : ℝ → Y → SpinorPair}
    {x x' y y' z z' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (ht : P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z')
    {φ : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
    (hφ : Z.greens R R' φ = Z.paths x (ι V) x' (ι' V'))
    (d : ℝ →ᵇ WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H')))
    (hd : ∀ t, d t = b₀ t - conjugateTerm J C (b₀ t)) :
    ‖fibreMul volume 2 d (Z.greens R R' φ) -
      Z.paths 0 (-ι (P.change (-1) ρ V)) 0 (-ι' (P'.change (-1) ρ V'))‖ ≤
        4 * (Z.exchange / Z.r + M) * ‖Z.greens R R' φ‖ := by
  have hV := ht.isTest.isTestField
  have hV' := ht.isTest'.isTestField
  -- the equations
  have hT : greenOperator (Z.greens R R') b₀ =
      greenSum (greenSum (greenOperator Z.green (P.curve.stripTerm Z))
        (greenOperator (adjoint R) (adjointTerm b)))
      (greenSum (greenOperator Z.green (P'.curve.stripTerm Z))
        (greenOperator (adjoint R') (adjointTerm b'))) := by
    refine ContinuousLinearMap.ext fun q => (lpPairs _ H _ H').injective ?_
    exact (lpPairs_greenOperator (b₂ := adjointTerm b) (b₄ := adjointTerm b') hb₀ q).trans
      (lpPairs_greenSum _ _ _ _ q).symm
  have h1 := ht.add_apply_eq h hP hP' hX hX' hα hβ hη hρ hφ hT
  have h3 := hρ.isComplexFor.fibreMul_eq hd φ
  -- the fields
  obtain ⟨r1, r2⟩ := hb.rest_le V V' U U' F hV hV' ht.turns ht.turns' ht.turns_hessian
  obtain ⟨r3, r4⟩ := hb'.rest_le V' V U' U F' hV' hV ht.turns' ht.turns ht.turns_hessian'
  have h4 := map_add_smul_of_inner P.isFrame hρ.inner_eq r1
    (isTestField_change hρ.isTestField (-1) hV) (-1)
  have h5 := map_add_smul_of_inner P'.isFrame hρ.inner_eq' r3
    (isTestField_change hρ.isTestField' (-1) hV') (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg, ← hessian_add_eq] at h4 h5
  have h6 : fibreMul volume 2 d (Z.greens R R' φ) -
      Z.paths 0 (-ι (P.change (-1) ρ V)) 0 (-ι' (P'.change (-1) ρ V')) =
        Z.paths z (ι (P.rest ρ V F)) z' (ι' (P'.rest ρ V' F')) := by
    rw [h3, h1, h4, h5]
    simp only [StripSize.paths, ← map_sub, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add, sub_add_cancel]
  -- the strips
  have hz := norm_stripRest_le h hP hX hη hρ.mixes ht.isTest.isStripTest ht.isTest'.isStripTest
    ht.isTest.isPlanePath ht.isTest'.isPlanePath ht.isPlanePath
  have hz' := norm_stripRest_le h.symm hP' hX' hη (h.mixes_transpose hρ.mixes)
    ht.isTest'.isStripTest ht.isTest.isStripTest ht.isTest'.isPlanePath ht.isTest.isPlanePath
      ht.isPlanePath'
  rw [h6, hφ]
  refine norm_paths_le.trans ?_
  obtain ⟨n1, n2, n3, n4⟩ := norm_le_paths (Z := Z) (x := x) (v := ι V) (x' := x') (v' := ι' V')
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq r1, ← norm_eq_pathMean_of_inner hρ.inner_eq hV,
    ← norm_eq_pathMean_of_inner hρ.inner_eq' hV'] at r2
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq' r3, ← norm_eq_pathMean_of_inner hρ.inner_eq hV,
    ← norm_eq_pathMean_of_inner hρ.inner_eq' hV'] at r4
  have hE := hP.exchange_div_nonneg
  linarith [mul_le_mul_of_nonneg_left n1 hE, mul_le_mul_of_nonneg_left n3 hE,
    mul_le_mul_of_nonneg_left n2 hM, mul_le_mul_of_nonneg_left n4 hM]

/-- The equations are nearly complex linear beside each other, at one scale. -/
private theorem isNearlyLinearPath_of_bounds
    (ht : ∀ {a a' V V' x x' y y'}, P.curve.IsTest Z a V x y → P'.curve.IsTest Z a' V' x' y' →
      ∃ U U' F F' z z', P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z') :
    IsNearlyLinearPath (4 * (Z.exchange / Z.r + M) + 2 * M) (Z.greens R R') J C b₀ := by
  have hE := hP.exchange_div_nonneg
  have hG : DenseRange Z.green := denseRange_green (by linarith)
  refine isNearlyLinearPath_of_dense (by positivity)
    (denseRange_greenSum (denseRange_greenSum hG (hρ.isPairOperator.denseRange_adjoint hρ.inner_eq))
      (denseRange_greenSum hG (hρ.isPairOperator'.denseRange_adjoint hρ.inner_eq')))
    (𝒮 := {p | ∃ a a' V V' x x' y y', P.curve.IsTest Z a V x y ∧ P'.curve.IsTest Z a' V' x' y' ∧
      Z.greens R R' p.1 = Z.paths x (ι V) x' (ι' V') ∧
        p.2 = Z.paths 0 (-ι (P.change (-1) ρ V)) 0 (-ι' (P'.change (-1) ρ V'))})
    (𝒯 := {q | ∃ W W', IsTestField univ W ∧ IsTestField univ W' ∧
      R (lpPairs _ H _ H' q.1).1.2 = ι W ∧ R' (lpPairs _ H _ H' q.1).2.2 = ι' W' ∧
        q.2 = Z.paths 0 (-ι (P.change 1 ρ W)) 0 (-ι' (P'.change 1 ρ W'))})
    ?_ ?_ ?_ ?_ ?_
  · refine (dense_isTest hα hβ P.curve P'.curve hρ.isPairOperator hρ.isPairOperator').mono ?_
    rintro φ ⟨a, a', V, V', x, x', y, y', h1, h2, h3⟩
    exact ⟨(φ, _), ⟨a, a', V, V', x, x', y, y', h1, h2, h3, rfl⟩, rfl⟩
  · refine (dense_lpPairs dense_univ hρ.isPairOperator.dense dense_univ
      hρ.isPairOperator'.dense).mono ?_
    rintro φ ⟨⟨-, W, hW, h1⟩, -, W', hW', h2⟩
    exact ⟨(φ, _), ⟨W, W', hW, hW', h1, h2, rfl⟩, rfl⟩
  · rintro ⟨φ, -⟩ ⟨a, a', V, V', x, x', y, y', h1, h2, h3, rfl⟩
    obtain ⟨U, U', F, F', z, z', h4⟩ := ht h1 h2
    refine ⟨norm_sub_le h hP hP' hX hX' hα hβ hη hρ hb₀ hM hb hb' h4 h3, ?_⟩
    have h5 := (congrArg (lpPairs _ H _ H') h3).trans StripSize.lpPairs_paths
    have h6 := (lpPairs_greenSum Z.green (adjoint R) Z.green (adjoint R') φ).symm.trans h5
    have h7 := lpPairs_greenOperator (R₁ := Z.green) (R₂ := adjoint R) (R₃ := Z.green)
      (R₄ := adjoint R') (b₂ := adjointTerm b) (b₄ := adjointTerm b') hb₀ φ
    have h8 := hρ.isPairOperator.adjoint_apply_eq h1.isTestField (congrArg (·.1.2) h6)
    have h9 := hρ.isPairOperator'.adjoint_apply_eq h2.isTestField (congrArg (·.2.2) h6)
    exact norm_change_le hρ hM hb hb' (.inr rfl) h1.isTestField h2.isTestField
      (congrArg (·.1.2) h5) (congrArg (·.2.2) h5) ((congrArg (·.1.2) h7).trans h8)
        ((congrArg (·.2.2) h7).trans h9)
  · rintro ⟨φ, -⟩ ⟨W, W', hW, hW', h1, h2, rfl⟩
    have h3 := lpPairs_adjoint_greens R R' φ
    have h4 := lpPairs_greenOperator (R₁ := adjoint Z.green) (R₂ := R) (R₃ := adjoint Z.green)
      (R₄ := R') (b := adjointTerm b₀) (b₁ := adjointTerm (P.curve.stripTerm Z)) (b₂ := b)
      (b₃ := adjointTerm (P'.curve.stripTerm Z)) (b₄ := b') (fun t => by
        refine (congrArg adjoint (hb₀ t)).trans ?_
        rw [adjoint_termSum, adjoint_termSum, adjoint_termSum,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
        rfl) φ
    have h5 : adjoint (Z.greens R R') =
        greenSum (greenSum (adjoint Z.green) R) (greenSum (adjoint Z.green) R') := by
      rw [StripSize.greens, adjoint_greenSum, adjoint_greenSum, adjoint_greenSum,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]
    rw [← h5] at h4
    exact norm_change_le hρ hM hb hb' (.inl rfl) hW hW' ((congrArg (·.1.2) h3).trans h1)
      ((congrArg (·.2.2) h3).trans h2)
      ((congrArg (·.1.2) h4).trans (hρ.isPairOperator.apply_eq hW h1))
      ((congrArg (·.2.2) h4).trans (hρ.isPairOperator'.apply_eq hW' h2))
  · rintro ⟨φ, -⟩ ⟨a, a', V, V', x, x', y, y', h1, h2, h3, rfl⟩ ⟨ψ, -⟩ ⟨W, W', hW, hW', h4, h5, rfl⟩
    exact (inner_eq_inner (x := x) (x' := x') hρ h1.isTestField h2.isTestField hW hW' h4 h5).trans
      (congrArg _ h3.symm)

end Bounds

/-- **The equations near exchanged curves are nearly complex linear** beside each other, with a
bound that does not depend on the scale `ρ`. -/
theorem AreExchanged.exists_isNearlyLinearPath (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hc : P.HasMildChange) (hc' : P'.HasMildChange) :
    ∃ K, ∀ᶠ ρ in atTop, ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {B : Bool → Matrix (Fin g) (Fin g) ℝ} {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
      {R' : PathOperator H'} {b' : ℝ →ᵇ H' →L[ℝ] H'} {J C}
      {b₀ : ℝ →ᵇ WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
          WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
            WithLp 2 (IntervalFunctions g Z.α Z.β × H'))},
      P.HasOperators Z P' B ρ ι R b ι' R' b' J C →
      (∀ t, b₀ t = termSum (termSum (P.curve.stripTerm Z t) (adjoint (b t)))
        (termSum (P'.curve.stripTerm Z t) (adjoint (b' t)))) →
        IsNearlyLinearPath K (Z.greens R R') J C b₀ := by
  obtain ⟨M₁, h1⟩ := hc
  obtain ⟨M₂, h2⟩ := hc'
  obtain ⟨M₃, -, h3⟩ := h.exists_pathMean_rest_le hP hP' hX hX'
  obtain ⟨M₄, -, h4⟩ := h.symm.exists_pathMean_rest_le hP' hP hX' hX
  obtain ⟨M, hM, m1, m2, m3, m4⟩ : ∃ M : ℝ, 0 ≤ M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M :=
    ⟨|M₁| + |M₂| + |M₃| + |M₄|, by positivity, by
      constructorm* _ ∧ _ <;> linarith [le_abs_self M₁, le_abs_self M₂, le_abs_self M₃,
        le_abs_self M₄, abs_nonneg M₁, abs_nonneg M₂, abs_nonneg M₃, abs_nonneg M₄]⟩
  refine ⟨4 * (Z.exchange / Z.r + M) + 2 * M, ?_⟩
  filter_upwards [h1, h2, h3, h4, h.eventually_isTestField_rest hP hP' hX hX',
    h.symm.eventually_isTestField_rest hP' hP hX' hX,
    h.eventually_exists_isTestPair hP hP' hX hX' hη hα hβ] with ρ h1 h2 h3 h4 h5 h6 h7
  intro H H' _ _ _ _ _ _ B ι R b ι' R' b' J C b₀ hρ hb₀
  have hB := h.mixes_transpose hρ.mixes
  refine isNearlyLinearPath_of_bounds h hP hP' hX hX' hα hβ hη hρ hb₀ hM
    ⟨fun s hs V hV => (h1 s hs V hV).trans ?_, fun V V' U U' F hV hV' hU hU' hF =>
      ⟨h5 B hρ.mixes V V' U U' F hV hV' hU hU' hF,
        (h3 B hρ.mixes V V' U U' F hV hV' hU hU' hF).trans (mul_le_mul_of_nonneg_right m3
          (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))⟩⟩
    ⟨fun s hs V hV => (h2 s hs V hV).trans ?_, fun V V' U U' F hV hV' hU hU' hF =>
      ⟨h6 _ hB V V' U U' F hV hV' hU hU' hF,
        (h4 _ hB V V' U U' F hV hV' hU hU' hF).trans (mul_le_mul_of_nonneg_right m4
          (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)))⟩⟩ (h7 B hρ.mixes)
  all_goals
    gcongr
    exact pathMean_nonneg _

end SeibergWitten.VortexSurface.CurveCopy

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {Z : StripSize g}

section Coupled

variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
  {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'}
  {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}

/-- Static operators with bounded couplings are nearly complex linear. -/
private theorem isNearlyLinear_path {K M κ : ℝ} (h : IsNearlyLinear K
      (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
        (termSum (termSum s.β₁ (adjoint s.β₂)) (termSum s'.β₁ (adjoint s'.β₂)))) (hJ : ‖J‖ ≤ 1)
    (hκ : 0 ≤ κ) (hn : κ * (‖s.n‖ + ‖s.n'‖) ≤ M) (hn' : κ * (‖s'.n‖ + ‖s'.n'‖) ≤ M) :
    IsNearlyLinear (K + 3 * M) (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
      (termSum (s.path κ 1) (s'.path κ 1)) := by
  have h1 := h.add hJ (norm_termSum_le (norm_smul_coupling_le hκ hn 1)
    (norm_smul_coupling_le hκ hn' 1))
  rw [← termSum_add] at h1
  exact h1.mono (by linarith)

end Coupled

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {m n : ℕ}
  {f : ℂ → ℝ} {θ : ℝ → Y → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {W : ℝ → Fin n → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
  {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {Q : Partner Y g} {η : Fin g → ℝ → ℝ}
  (h : X.HasPartner he u w Z f θ G A φ Q) (hX : X.HasLine he u Z f θ G W A φ z) (hα : Z.α ≤ 0)
  (hβ : 1 ≤ Z.β) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hP : (Q.firstCopy he u w θ A φ X).HasMildChange)
  (hQ : Q.toCurveCopy.HasMildChange)
include h hX hα hβ hη hP hQ

/-- **The equations near a curve and its partner** are nearly complex linear beside each other. -/
theorem WideCurve.HasPartner.exists_isNearlyLinearPath : ∃ K, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C}
      {b₀ : ℝ →ᵇ WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
          WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
            WithLp 2 (IntervalFunctions g Z.α Z.β × H'))},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) → Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C →
      (∀ t, b₀ t = termSum (termSum (X.stripTerm Z t) (adjoint (b t)))
        (termSum s'.β₁ (adjoint s'.β₂))) →
        IsNearlyLinearPath K (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C b₀ := by
  obtain ⟨P, hP'⟩ : ∃ P, P = Q.firstCopy he u w θ A φ X := ⟨_, rfl⟩
  have hE : P.IsExchangeable Z f G := hP' ▸ h.isExchangeable
  have hPX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' :=
    hP' ▸ hX.isWide
  have hQX := h.exists_hasLine.isWide
  obtain ⟨K, h1⟩ := CurveCopy.AreExchanged.exists_isNearlyLinearPath (hP' ▸ h.areExchanged) hE
    h.isExchangeable' hPX hQX hα hβ hη (hP' ▸ hP) hQ
  refine ⟨K, ?_⟩
  filter_upwards [h1, hE.eventually_isTestField_hessian hPX,
    h.isExchangeable'.eventually_isTestField_hessian hQX] with ρ h1 a1 a2
  intro H H' _ _ _ _ _ _ ι R b ι' R' s' B J C b₀ hι hb hC hb₀
  have hO : P.HasOperators Z Q.toCurveCopy B ρ ι R b ι' R' (.const ℝ s'.β₂) J C := by
    subst hP'
    exact hasOperators hC a1 a2 (h.form_eq ρ) hι hb
  have hs : X.stripTerm Z = P.curve.stripTerm Z := by
    subst hP'
    rfl
  refine h1 hO fun t => ?_
  rw [hb₀, hs, hC.isStaticEnd.stripTerm_eq]
  rfl

/-- **The equations near a static curve and its partner** are nearly complex linear beside each
other, if the couplings are bounded by `M`. -/
theorem WideCurve.HasPartner.exists_isNearlyLinear : ∃ K, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ t, X.stripTerm Z t = s.β₁) → IsPairOperator he u ι R (.const ℝ s.β₂) (A ρ) (φ ρ) →
      Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ κ M, 0 ≤ κ →
      κ * (‖s.n‖ + ‖s.n'‖) ≤ M → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ M →
        IsNearlyLinear (K + 3 * M) (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
          (termSum (s.path κ 1) (s'.path κ 1)) := by
  obtain ⟨K, h1⟩ := h.exists_isNearlyLinearPath hX hα hβ hη hP hQ
  refine ⟨K, h1.mono fun ρ h1 => ?_⟩
  intro H H' _ _ _ _ _ _ ι R s ι' R' s' B J C hι hs hb hC κ M hκ hn hn'
  obtain ⟨β, hβ⟩ : ∃ β, β = termSum (termSum s.β₁ (adjoint s.β₂))
    (termSum s'.β₁ (adjoint s'.β₂)) := ⟨_, rfl⟩
  have h2 := h1 hι hb hC (b₀ := .const ℝ β) fun t => by
    rw [hs]
    exact hβ
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x => by rw [hC.norm_apply, one_mul]
  exact isNearlyLinear_path (hβ ▸ h2.of_const) hJ hκ hn hn'

/-- **The static limits of the equations near a moving curve** and its partner are nearly complex
linear beside each other, if the couplings are bounded by `M`. -/
theorem WideCurve.HasPartner.exists_isNearlyLinear_of_tendsto : ∃ K, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C} {σ : ℝ},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) → Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C →
      IsGreen R → IsGreen R' → σ * σ = 1 →
      Tendsto (fun t => X.stripTerm Z (σ * t)) atTop (𝓝 s.β₁) →
      Tendsto (fun t => b (σ * t)) atTop (𝓝 s.β₂) → ∀ κ M, 0 ≤ κ →
      κ * (‖s.n‖ + ‖s.n'‖) ≤ M → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ M →
        IsNearlyLinear (K + 3 * M) (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C
          (termSum (s.path κ 1) (s'.path κ 1)) := by
  obtain ⟨K, h1⟩ := h.exists_isNearlyLinearPath hX hα hβ hη hP hQ
  refine ⟨K, h1.mono fun ρ h1 => ?_⟩
  intro H H' _ _ _ _ _ _ ι R b s ι' R' s' B J C σ hι hb hC hR hR' hσ hs hbs κ M hκ hn hn'
  have hZ : IsGreen Z.green := (isGreen_timeGreen (isSymmetric_intervalInverse (by linarith)
    subset_rfl) (isCompactOperator_intervalInverse _ _)).dilated Z.c_pos
  obtain ⟨c, hc⟩ := exists_eq_termSum (X.stripTerm Z) (adjointTerm b)
  obtain ⟨b₀, hb₀⟩ := exists_eq_termSum c (.const ℝ (termSum s'.β₁ (adjoint s'.β₂)))
  have h2 (t : ℝ) : b₀ t = termSum (termSum (X.stripTerm Z t) (adjoint (b t)))
      (termSum s'.β₁ (adjoint s'.β₂)) := by
    rw [hb₀, hc]
    rfl
  have h3 : Tendsto (fun t => b₀ (σ * t)) atTop
      (𝓝 (termSum (termSum s.β₁ (adjoint s.β₂)) (termSum s'.β₁ (adjoint s'.β₂)))) := by
    simp only [h2]
    exact tendsto_termSum (tendsto_termSum hs
      (((adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous.tendsto _).comp hbs)) tendsto_const_nhds
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun x => by rw [hC.norm_apply, one_mul]
  exact isNearlyLinear_path ((h1 hι hb hC h2).isNearlyLinear
    ((hZ.sum hR.adjoint).sum (hZ.sum hR'.adjoint)) hσ h3) hJ hκ hn hn'

end SeibergWitten.VortexSurface
