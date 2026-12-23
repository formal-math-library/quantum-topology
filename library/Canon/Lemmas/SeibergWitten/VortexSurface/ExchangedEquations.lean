/-
The equations near two exchanged curves on the way to their complex linear part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripExchanges
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyValues
import Canon.Lemmas.SeibergWitten.VortexSurface.RestOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.StripsOfCopies

/-!
# The equations near exchanged curves

Two copies of a three-manifold with holomorphic curves and wide strips have a complex structure
which exchanges them in the cores. The linearised equations along the curves and on the strips are
operators on paths. We give what the complex structure adds to them, on smooth functions and test
fields.

## Main definitions

* `SeibergWitten.VortexSurface.CurveCopy.stripRest`: what is added to the equations on a strip.
* `SeibergWitten.VortexSurface.CurveCopy.IsTestPair`: smooth functions and test fields for both
  copies, with the fields to which they are exchanged.
* `SeibergWitten.VortexSurface.CurveCopy.HasOperators`: the equations as operators on paths.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_exists_isTestPair`: smooth
  functions and test fields are exchanged.
* `SeibergWitten.VortexSurface.CurveCopy.IsTestPair.add_apply_eq`: **what the complex structure
  adds.**
* `SeibergWitten.VortexSurface.CurveCopy.IsTestPair.sub_smul_eq`: **the equations on the way** to
  their complex linear part.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g : ℕ}

/-- What the complex structure adds to the equations on the strip, at the functions `a` and `a'`. -/
def CurveCopy.stripRest (P P' : CurveCopy Y g) (B : Bool → Matrix (Fin g) (Fin g) ℝ)
    (a a' : ℂ → EuclideanSpace ℂ (Fin g)) (z : ℂ) : EuclideanSpace ℂ (Fin g) :=
  wideOperator P.curve.S P.curve.m P.curve.c a z +
    P.turnStrip B (wideOperator P.curve.S P.curve.m P.curve.c (P.turnStrip B a a'))
      (wideOperator P'.curve.S P'.curve.m P'.curve.c (P'.turnStrip (fun s => (B s)ᵀ) a' a)) z

/-- **A test for both copies**: smooth functions `a` and `a'` on the strips and test fields `V` and
`V'`, with the paths of the equations. The complex structure carries the fields to `U` and `U'`, and
their equations to `F` and `F'`. -/
structure CurveCopy.IsTestPair (Z : StripSize g) (P P' : CurveCopy Y g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (ρ : ℝ) (a a' : ℂ → EuclideanSpace ℂ (Fin g))
    (V V' U U' F F' : ℝ → Y → SpinorPair)
    (x x' y y' z z' : SquarePaths (IntervalFunctions g Z.α Z.β)) : Prop where
  isTest : P.curve.IsTest Z a V x y
  isTest' : P'.curve.IsTest Z a' V' x' y'
  turns (t : ℝ) : P.Turns P' B t (V t) (V' t) (U t)
  turns' (t : ℝ) : P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)
  turns_hessian (t : ℝ) :
    P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)
  turns_hessian' (t : ℝ) :
    P'.Turns P (fun s => (B s)ᵀ) t (P'.hessian (-1) 0 ρ U' t) (P.hessian (-1) 0 ρ U t) (F' t)
  isPlanePath : IsPlanePath (P.stripRest P' B a a') z
  isPlanePath' : IsPlanePath (P'.stripRest P (fun s => (B s)ᵀ) a' a) z'

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth functions and the equations for them are paths. -/
theorem exists_isPlanePath_wideOperator {Z : StripSize g} (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (X : WideCurve Y g) {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest Z.α Z.β a) :
    ∃ x y : SquarePaths (IntervalFunctions g Z.α Z.β), IsPlanePath a x ∧
      IsPlanePath (wideOperator X.S X.m X.c a) y := by
  obtain ⟨u, u', y, hu, hu', hy, -⟩ := ha.exists_path (by linarith)
  exact ⟨u, _, hu, isPlanePath_wideOperator hα hβ hu hu' hy⟩

variable [MeasurableSpace Y] [BorelSpace Y] {m m' : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}
  {P P' : CurveCopy Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}

/-- Exchanged functions on the strip are paths. -/
theorem CurveCopy.IsExchangeable.exists_isPlanePath (hP : P.IsExchangeable Z f G) (hB : P.Mixes B)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') :
    ∃ y : SquarePaths (IntervalFunctions g Z.α Z.β), IsPlanePath (P.turnStrip B a a') y := by
  rw [ExchangeSide.turnStrip_eq]
  exact ⟨_, (hP.isStripExchange hB).isPlanePath_fst hx hx'⟩

section Exchange

variable [T2Space Y] [CompactSpace Y] (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G)
  (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
include h hP hP' hX hX'

/-- Smooth functions and test fields are exchanged. -/
theorem CurveCopy.AreExchanged.eventually_exists_isTestPair {η : Fin g → ℝ → ℝ}
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) :
    ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ {a a' V V' x x' y y'}, P.curve.IsTest Z a V x y →
      P'.curve.IsTest Z a' V' x' y' →
        ∃ U U' F F' z z', P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z' := by
  filter_upwards [hP.eventually_isTestField_hessian hX, hP'.eventually_isTestField_hessian hX']
    with ρ h1 h2 B hB a a' V V' x x' y y' ha ha'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hB' := h.mixes_transpose hB
  obtain ⟨U, hU, h3⟩ := h.exists_turns hP hP' hX hX' hB ha.isTestField ha'.isTestField
  obtain ⟨U', hU', h4⟩ := h.symm.exists_turns hP' hP hX' hX hB' ha'.isTestField ha.isTestField
  obtain ⟨F, -, h5⟩ := h.exists_turns hP hP' hX hX' hB (h1 0 h0 (-1) U hU) (h2 0 h0 (-1) U' hU')
  obtain ⟨F', -, h6⟩ := h.symm.exists_turns hP' hP hX' hX hB' (h2 0 h0 (-1) U' hU')
    (h1 0 h0 (-1) U hU)
  obtain ⟨-, w, -, hw⟩ := exists_isPlanePath_wideOperator hα hβ P.curve
    (h.cutStrip_turnStrip hP hX hη hB ha.isStripTest ha'.isStripTest).1
  obtain ⟨-, w', -, hw'⟩ := exists_isPlanePath_wideOperator hα hβ P'.curve
    (h.symm.cutStrip_turnStrip hP' hX' hη hB' ha'.isStripTest ha.isStripTest).1
  obtain ⟨z, hz⟩ := hP.exists_isPlanePath hB hw hw'
  obtain ⟨z', hz'⟩ := hP'.exists_isPlanePath hB' hw' hw
  refine ⟨U, U', F, F', y + z, y' + z', ha, ha', h3, h4, h5, h6, ?_, ?_⟩
  · exact ha.isPlanePath_wideOperator.add hz
  · exact ha'.isPlanePath_wideOperator.add hz'

end Exchange

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The pairs of the first copy. -/
theorem CurveCopy.hessian_zero (P : CurveCopy Y g) (s ρ : ℝ) (V : ℝ → Y → SpinorPair) :
    P.hessian s 0 ρ V = pathHessian P.isFrame P.field s (P.form ρ) (P.spinor ρ) V := by
  have h1 : P.mixedForm 0 ρ = P.form ρ := by
    ext1 t
    ext1 y
    simp [CurveCopy.mixedForm]
  have h2 : P.mixedSpinor 0 ρ = P.spinor ρ := by
    ext1 t
    ext1 y
    simp [CurveCopy.mixedSpinor]
  rw [CurveCopy.hessian, h1, h2]

section Equation

variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H']

/-- Functions on both strips, in the time of the manifold, and fields over both copies, as one
path. -/
def StripSize.paths (Z : StripSize g) (x : SquarePaths (IntervalFunctions g Z.α Z.β))
    (v : SquarePaths H) (x' : SquarePaths (IntervalFunctions g Z.α Z.β)) (v' : SquarePaths H') :
    SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H'))) :=
  (lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H').symm
    ((dilatedPath Z.c_pos x, v), dilatedPath Z.c_pos x', v')

variable [CompleteSpace H] [CompleteSpace H']

/-- The inverse operators for both strips and both copies. -/
def StripSize.greens (Z : StripSize g) (R : PathOperator H) (R' : PathOperator H') :
    PathOperator (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H'))) :=
  greenSum (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R'))

/-- **Both copies at the scale `ρ`**, as operators on paths: the equations along the curves, and the
complex structure `J`. -/
structure CurveCopy.HasOperators (Z : StripSize g) (P P' : CurveCopy Y g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (ρ : ℝ) (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (R : PathOperator H) (b : ℝ →ᵇ H →L[ℝ] H) (ι' : (ℝ → Y → SpinorPair) → SquarePaths H')
    (R' : PathOperator H') (b' : ℝ →ᵇ H' →L[ℝ] H')
    (J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))) : Prop where
  mixes : P.Mixes B
  isTestField {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (s : ℝ) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) : IsTestField univ (P.hessian s r ρ V)
  isTestField' {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) (s : ℝ) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) : IsTestField univ (P'.hessian s r ρ V)
  inner_eq (V V' : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame))
  inner_eq' (V V' : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪ι' V, ι' V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P'.frame))
  isPairOperator : IsPairOperator P.isFrame P.field ι R b (P.form ρ) (P.spinor ρ)
  isPairOperator' : IsPairOperator P'.isFrame P'.field ι' R' b' (P'.form ρ) (P'.spinor ρ)
  isComplexFor : IsComplexFor (Z.greens R R') J C
  apply_eq {V V' U U' : ℝ → Y → SpinorPair} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)} (hV : IsTestField univ V)
    (hV' : IsTestField univ V') (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t))
    (hU' : ∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) (hx : IsPlanePath a x)
    (hx' : IsPlanePath a' x') (hy : IsPlanePath (P.turnStrip B a a') y)
    (hy' : IsPlanePath (P'.turnStrip (fun s => (B s)ᵀ) a' a) y') :
      J.compLpL 2 volume (Z.paths x (ι V) x' (ι' V')) = Z.paths y (ι U) y' (ι' U')

variable {ρ : ℝ} {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {V V' U U' F F' : ℝ → Y → SpinorPair}
  {x x' y y' z z' : SquarePaths (IntervalFunctions g Z.α Z.β)}
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
  {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {b' : ℝ →ᵇ H' →L[ℝ] H'}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The values of the equations without a coupling. -/
theorem greenSum_greenOperator_eq (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hL : IsPairOperator P.isFrame P.field ι R b (P.form ρ) (P.spinor ρ))
    (hL' : IsPairOperator P'.isFrame P'.field ι' R' b' (P'.form ρ) (P'.spinor ρ))
    (ha : P.curve.IsTest Z a V x y) (ha' : P'.curve.IsTest Z a' V' x' y')
    {f : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
    (hf : Z.greens R R' f = Z.paths x (ι V) x' (ι' V')) :
    greenSum (greenSum (greenOperator Z.green (P.curve.stripTerm Z))
        (greenOperator (adjoint R) (adjointTerm b)))
      (greenSum (greenOperator Z.green (P'.curve.stripTerm Z))
        (greenOperator (adjoint R') (adjointTerm b'))) f =
      Z.paths y (ι (P.hessian (-1) 0 ρ V)) y' (ι' (P'.hessian (-1) 0 ρ V')) := by
  have h1 := greenSum_coupledOperator_eq (N₁ := 0) (N₁' := 0) (N₂ := 0) (N₂' := 0) (κ := 0) hα hβ
    hL hL' ha ha' hf
  rw [greenSum_coupledOperator, zero_smul, zero_smul, add_zero, add_zero] at h1
  rw [P.hessian_zero, P'.hessian_zero]
  exact h1

variable {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}
  [T2Space Y] [CompactSpace Y] (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G)
  (hP' : P'.IsExchangeable Z f G')
  (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
  (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
include h hP hP' hX hX'

omit [CompleteSpace H] in
/-- What the complex structure adds to the equations for fields, on the way. -/
private theorem map_hessian_sub_smul (hB : P.Mixes B) (hρ : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (1 / 2) →
      ∀ (s : ℝ) {V : ℝ → Y → SpinorPair}, IsTestField univ V → IsTestField univ (P.hessian s r ρ V))
    (hρ' : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) (1 / 2) → ∀ (s : ℝ) {V : ℝ → Y → SpinorPair},
      IsTestField univ V → IsTestField univ (P'.hessian s r ρ V)) (hι : ∀ V V', IsTestField univ V →
        IsTestField univ V' → ⟪ι V, ι V'⟫ =
          ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)))
    (hV : IsTestField univ V) (hV' : IsTestField univ V')
    (hU : ∀ t, P.Turns P' B t (V t) (V' t) (U t))
    (hU' : ∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t))
    (hF : ∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) :
    ι (P.hessian (-1) 0 ρ V) + ι F = ι (fun t y => P.hessian (-1) 0 ρ V t y + F t y) ∧
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ι (P.hessian (-1) 0 ρ V) -
        r • ι (fun t y => P.hessian (-1) 0 ρ V t y + F t y) =
          ι (P.hessian (-1) r ρ V) - r • ι (P.rest ρ V F) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hU := h.isTestField_of_turns hP hP' hX hX' hB hV hV' hU
  have hU' := h.symm.isTestField_of_turns hP' hP hX' hX (h.mixes_transpose hB) hV' hV hU'
  have hF := h.isTestField_of_turns hP hP' hX hX' hB (hρ h0 (-1) hU) (hρ' h0 (-1) hU') hF
  have h1 := hρ h0 (-1) hV
  have h2 : P.rest ρ V F = fun t y => F t y - P.hessian (-1) 0 ρ V t y +
      (2 : ℝ) • P.hessian (-1) (1 / 2) ρ V t y := by
    refine funext₂ fun t y => ?_
    linear_combination (norm := module) (2 : ℝ) • P.hessian_sub_smul (1 / 2) ρ V F t y
  have h3 : IsTestField univ (P.rest ρ V F) := by
    rw [h2]
    simpa using (hF.sub h1).sub ((hρ (r := 1 / 2) (by norm_num) (-1) hV).smul (-2))
  have h4 := map_add_smul_of_inner P.isFrame hι h1 hF 1
  simp only [one_smul] at h4
  have h5 : IsTestField univ fun t y => P.hessian (-1) 0 ρ V t y + F t y := by
    simpa using h1.sub (hF.smul (-1))
  refine ⟨h4.symm, fun r hr => ?_⟩
  have h6 := map_add_smul_of_inner P.isFrame hι (hρ hr (-1) hV) h3 (-r)
  have h7 := map_add_smul_of_inner P.isFrame hι h1 h5 (-r)
  have h8 : (fun t y => P.hessian (-1) r ρ V t y + (-r) • P.rest ρ V F t y) = fun t y =>
      P.hessian (-1) 0 ρ V t y + (-r) • (P.hessian (-1) 0 ρ V t y + F t y) := funext₂ fun t y => by
    linear_combination (norm := module) -P.hessian_sub_smul r ρ V F t y
  rw [h8, h7] at h6
  linear_combination (norm := module) h6

variable (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
  (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C)
  (ht : P.IsTestPair Z P' B ρ a a' V V' U U' F F' x x' y y' z z')
  {f : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
    WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
  (hf : Z.greens R R' f = Z.paths x (ι V) x' (ι' V'))
  {T : PathOperator (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
    WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
  (hT : T = greenSum (greenSum (greenOperator Z.green (P.curve.stripTerm Z))
      (greenOperator (adjoint R) (adjointTerm b)))
    (greenSum (greenOperator Z.green (P'.curve.stripTerm Z))
      (greenOperator (adjoint R') (adjointTerm b'))))
include hα hβ hη hρ ht hf hT

/-- **What the complex structure adds** to the equations for both copies. -/
theorem CurveCopy.IsTestPair.add_apply_eq :
    T f + J.compLpL 2 volume (T (onUnknowns (Z.greens R R') J C f)) =
      Z.paths z (ι fun t y => P.hessian (-1) 0 ρ V t y + F t y)
        z' (ι' fun t y => P'.hessian (-1) 0 ρ V' t y + F' t y) := by
  have hB' := h.mixes_transpose hρ.mixes
  have hV := ht.isTest.isTestField
  have hV' := ht.isTest'.isTestField
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have hU := h.isTestField_of_turns hP hP' hX hX' hρ.mixes hV hV' ht.turns
  have hU' := h.symm.isTestField_of_turns hP' hP hX' hX hB' hV' hV ht.turns'
  obtain ⟨h1, -⟩ := map_hessian_sub_smul h hP hP' hX hX' hρ.mixes hρ.isTestField hρ.isTestField'
    hρ.inner_eq hV hV' ht.turns ht.turns' ht.turns_hessian
  obtain ⟨h2, -⟩ := map_hessian_sub_smul h.symm hP' hP hX' hX hB' hρ.isTestField' hρ.isTestField
    hρ.inner_eq' hV' hV ht.turns' ht.turns ht.turns_hessian'
  -- the strips
  have hs := (h.cutStrip_turnStrip hP hX hη hρ.mixes ht.isTest.isStripTest
    ht.isTest'.isStripTest).1
  have hs' := (h.symm.cutStrip_turnStrip hP' hX' hη hB' ht.isTest'.isStripTest
    ht.isTest.isStripTest).1
  obtain ⟨x₁, y₁, hx₁, hy₁⟩ := exists_isPlanePath_wideOperator hα hβ P.curve hs
  obtain ⟨x₂, y₂, hx₂, hy₂⟩ := exists_isPlanePath_wideOperator hα hβ P'.curve hs'
  obtain ⟨w₁, hw₁⟩ := hP.exists_isPlanePath hρ.mixes hy₁ hy₂
  obtain ⟨w₂, hw₂⟩ := hP'.exists_isPlanePath hB' hy₂ hy₁
  have h3 : z = y + w₁ :=
    ht.isPlanePath.unique (ht.isTest.isPlanePath_wideOperator.add hw₁)
  have h4 : z' = y' + w₂ :=
    ht.isPlanePath'.unique (ht.isTest'.isPlanePath_wideOperator.add hw₂)
  -- the equations
  have h5 := greenSum_greenOperator_eq hα hβ hρ.isPairOperator hρ.isPairOperator' ht.isTest
    ht.isTest' hf
  have h6 := greenSum_greenOperator_eq hα hβ hρ.isPairOperator hρ.isPairOperator'
    ⟨hs, hU, hx₁, hy₁⟩ ⟨hs', hU', hx₂, hy₂⟩ ((hρ.isComplexFor.apply_onUnknowns f).trans
      ((congrArg _ hf).trans (hρ.apply_eq hV hV' ht.turns ht.turns' ht.isTest.isPlanePath
        ht.isTest'.isPlanePath hx₁ hx₂)))
  have h7 := hρ.apply_eq (hρ.isTestField h0 (-1) hU) (hρ.isTestField' h0 (-1) hU')
    ht.turns_hessian ht.turns_hessian' hy₁ hy₂ hw₁ hw₂
  rw [← hT] at h5 h6
  rw [h6, h7, h5, h3, h4, ← h1, ← h2]
  simp only [StripSize.paths, ← map_add, Prod.mk_add_mk]

/-- **The equations for both copies**, on the way to their complex linear part. -/
theorem CurveCopy.IsTestPair.sub_smul_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    T f - r • (T f + J.compLpL 2 volume (T (onUnknowns (Z.greens R R') J C f))) =
      Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')) -
        r • Z.paths z (ι (P.rest ρ V F)) z' (ι' (P'.rest ρ V' F')) := by
  have h3 := ht.add_apply_eq h hP hP' hX hX' hα hβ hη hρ hf hT
  have h4 := greenSum_greenOperator_eq hα hβ hρ.isPairOperator hρ.isPairOperator' ht.isTest
    ht.isTest' hf
  obtain ⟨-, h1⟩ := map_hessian_sub_smul h hP hP' hX hX' hρ.mixes hρ.isTestField hρ.isTestField'
    hρ.inner_eq ht.isTest.isTestField ht.isTest'.isTestField ht.turns ht.turns' ht.turns_hessian
  obtain ⟨-, h2⟩ := map_hessian_sub_smul h.symm hP' hP hX' hX (h.mixes_transpose hρ.mixes)
    hρ.isTestField' hρ.isTestField hρ.inner_eq' ht.isTest'.isTestField ht.isTest.isTestField
    ht.turns' ht.turns ht.turns_hessian'
  rw [h3, hT, h4]
  simp only [StripSize.paths, ← map_smul, ← map_sub, Prod.smul_mk, Prod.mk_sub_mk, h1 r hr,
    h2 r hr]

end Equation

end SeibergWitten.VortexSurface
