/-
The values of the operators for two copies of a manifold with wide strips.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyCouplings
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Operators for two copies

Functions on wide strips are coupled to fields along holomorphic curves, in two copies of a
manifold. We give the values of the operators for both copies on smooth functions and test fields.
These are dense.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsTest`: smooth functions on a strip and test fields.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.greenOperator_stripTerm`: the values on a strip.
* `SeibergWitten.VortexSurface.dense_isTest`: **smooth functions and test fields are dense.**
* `SeibergWitten.VortexSurface.greenSum_coupledOperator_eq`: **the values for both copies.**
-/

open ContinuousLinearMap FloerAnalysis Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g : ℕ} {Z : StripSize g} {X X' : WideCurve Y g}
  {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {V V' : ℝ → Y → SpinorPair}
  {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)}

variable (Z X a V x y) in
/-- A smooth function `a` on the wide strip of the curve `X`, with its path `x` and the path `y` of
the equation on the strip, and a test field `V`. -/
structure WideCurve.IsTest : Prop where
  isStripTest : IsStripTest Z.α Z.β a
  isTestField : IsTestField univ V
  isPlanePath : IsPlanePath a x
  isPlanePath_wideOperator : IsPlanePath (wideOperator X.S X.m X.c a) y

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **The values of the operator on the strip** on smooth functions, in the time of the manifold. -/
theorem WideCurve.greenOperator_stripTerm (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    {f : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : IsStripTest Z.α Z.β a)
    (hx : IsPlanePath a x) (hy : IsPlanePath (wideOperator X.S X.m X.c a) y)
    (hf : Z.green f = dilatedPath Z.c_pos x) :
    greenOperator Z.green (X.stripTerm Z) f = dilatedPath Z.c_pos y := by
  have hαβ : Z.α < Z.β := by linarith
  obtain ⟨f, rfl⟩ := (dilatedPath Z.c_pos).surjective f
  have hf : timeGreen (intervalInverse Z.α Z.β) f = x := (dilatedPath Z.c_pos).injective
    ((congrArg (fun z => dilatedPath Z.c_pos (timeGreen (intervalInverse Z.α Z.β) z))
      ((dilatedPath Z.c_pos).symm_apply_apply f).symm).trans hf)
  rw [StripSize.green, ← dilatedOperator_greenOperator Z.c_pos (b := sliceTerm Z.α Z.β
    (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S) fun t => rfl]
  refine (congrArg (fun z => dilatedPath Z.c_pos (greenOperator
    (timeGreen (intervalInverse Z.α Z.β)) (sliceTerm Z.α Z.β (wallField X.m X.c) +
      pageStripTerm Z.α Z.β X.S) z)) ((dilatedPath Z.c_pos).symm_apply_apply f)).trans
        (congrArg _ ?_)
  obtain ⟨u, u', v, hu, hu', hv, h, hG⟩ := ha.exists_path hαβ
  have hs := isSymmetric_intervalInverse (d := g) hαβ subset_rfl
  have h1 := h.timeGreen_eq hs hG
  obtain rfl : f = u' + v := injective_timeGreen hs (injective_intervalInverse hαβ)
    ((hf.trans (hx.unique hu)).trans h1.symm)
  have h2 := isPlanePath_wideOperator hα hβ (S := X.S) (m := X.m) (c := X.c) hu hu' hv
  rw [← add_assoc] at h2
  refine IsPlanePath.unique ?_ hy
  convert h2 using 1
  exact congrArg (fun z => u' + v + fibreMul volume 2 _ z) h1

variable {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {H H' : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {b : ℝ →ᵇ H →L[ℝ] H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
  {b' : ℝ →ᵇ H' →L[ℝ] H'} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {κ : ℝ}
  {N₁ N₁' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
  {N₂ N₂' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'}

/-- **Smooth functions on both strips and test fields** are the values of the Green operators on a
dense set. -/
theorem dense_isTest (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) (X X' : WideCurve Y g)
    (h : IsPairOperator he u ι R b A φ) (h' : IsPairOperator he' u' ι' R' b' A' φ') :
    Dense {f | ∃ a a' V V' x x' y y', X.IsTest Z a V x y ∧ X'.IsTest Z a' V' x' y' ∧
      greenSum (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) f =
        (lpPairs _ H _ H').symm ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V')} := by
  have h1 (X : WideCurve Y g) : Dense {f | ∃ (a : ℂ → EuclideanSpace ℂ (Fin g))
      (x y : SquarePaths (IntervalFunctions g Z.α Z.β)), IsStripTest Z.α Z.β a ∧ IsPlanePath a x ∧
        IsPlanePath (wideOperator X.S X.m X.c a) y ∧ Z.green f = dilatedPath Z.c_pos x} := by
    refine ((dilatedPath Z.c_pos).surjective.denseRange.dense_image (dilatedPath Z.c_pos).continuous
      (dense_wideGraph hα hβ X.S X.m X.c)).mono ?_
    rintro _ ⟨f, ⟨a, ha, hx, hy⟩, rfl⟩
    exact ⟨a, _, _, ha, hx, hy, congrArg (fun z => dilatedPath Z.c_pos
      (timeGreen (intervalInverse Z.α Z.β) z)) ((dilatedPath Z.c_pos).symm_apply_apply f)⟩
  refine (dense_lpPairs (h1 X) h.dense_adjoint (h1 X') h'.dense_adjoint).mono ?_
  rintro f ⟨⟨⟨a, x, y, ha, hx, hy, h2⟩, V, hV, h3⟩, ⟨a', x', y', ha', hx', hy', h4⟩, V', hV', h5⟩
  refine ⟨a, a', V, V', x, x', y, y', ⟨ha, hV, hx, hy⟩, ⟨ha', hV', hx', hy'⟩, ?_⟩
  rw [ContinuousLinearEquiv.eq_symm_apply, lpPairs_greenSum, h2, h3, h4, h5]

/-- **The values of the operators for both copies** on smooth functions and test fields. -/
theorem greenSum_coupledOperator_eq (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (h : IsPairOperator he u ι R b A φ) (h' : IsPairOperator he' u' ι' R' b' A' φ')
    (ha : X.IsTest Z a V x y) (ha' : X'.IsTest Z a' V' x' y')
    {f : SquarePaths (WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')))}
    (hf : greenSum (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) f =
      (lpPairs _ H _ H').symm ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V')) :
    greenSum (coupledOperator Z.green R N₁ N₁' (X.stripTerm Z) b κ)
        (coupledOperator Z.green R' N₂ N₂' (X'.stripTerm Z) b' κ) f =
      (lpPairs _ H _ H').symm ((dilatedPath Z.c_pos y, ι (pathHessian he u (-1) A φ V)),
        dilatedPath Z.c_pos y', ι' (pathHessian he' u' (-1) A' φ' V')) +
      κ • greenSum (pathCoupling N₁ N₁') (pathCoupling N₂ N₂') ((lpPairs _ H _ H').symm
        ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V')) := by
  have h1 := DFunLike.congr_fun (greenSum_coupledOperator (R₁ := Z.green) (R₂ := R) (R₃ := Z.green)
    (R₄ := R') (N₁ := N₁) (N₁' := N₁') (N₃ := N₂) (N₃' := N₂') (b₁ := X.stripTerm Z) (b₂ := b)
    (b₃ := X'.stripTerm Z) (b₄ := b') (κ := κ)) f
  refine h1.trans (congrArg₂ (· + ·) ?_ (congrArg (fun p => κ • greenSum (pathCoupling N₁ N₁')
    (pathCoupling N₂ N₂') p) hf))
  refine (ContinuousLinearEquiv.eq_symm_apply _).2 ((lpPairs_greenSum _ _ _ _ f).trans ?_)
  rw [ContinuousLinearEquiv.eq_symm_apply, lpPairs_greenSum] at hf
  generalize lpPairs (IntervalFunctions g Z.α Z.β) H (IntervalFunctions g Z.α Z.β) H' f = p at hf ⊢
  obtain ⟨⟨h2, h3⟩, h4, h5⟩ : (Z.green p.1.1 = dilatedPath Z.c_pos x ∧ adjoint R p.1.2 = ι V) ∧
      Z.green p.2.1 = dilatedPath Z.c_pos x' ∧ adjoint R' p.2.2 = ι' V' := by
    simpa only [Prod.ext_iff] using hf
  rw [X.greenOperator_stripTerm hα hβ ha.isStripTest ha.isPlanePath ha.isPlanePath_wideOperator h2,
    X'.greenOperator_stripTerm hα hβ ha'.isStripTest ha'.isPlanePath
      ha'.isPlanePath_wideOperator h4,
    h.adjoint_apply_eq ha.isTestField h3, h'.adjoint_apply_eq ha'.isTestField h5]

end SeibergWitten.VortexSurface
