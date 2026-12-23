/-
Complex structures which exchange a holomorphic curve and its partner, at one scale.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TwoCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# The partner of a curve at one scale

A curve and its partner are exchanged in the cores of two copies of a manifold. At each scale the
linearised equations over both copies, with the functions on both strips, are operators on square
integrable paths. We collect what is needed of the partner, and of the complex structure which
exchanges the copies.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd`: the static limits of a coupled operator.
* `SeibergWitten.VortexSurface.Partner.IsCopy`: the partner and the exchange at one scale.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- **The static limits `s`** of a coupled operator belong to the static curve `X` and the static
pair `(A, φ)`, at the scale `ρ`. -/
structure WideCurve.IsStaticEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (ρ : ℝ) (A φ : Y → ℍ[ℝ]) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H) (R : PathOperator H)
    (s : CoupledEnd (IntervalFunctions g Z.α Z.β) H) (X : WideCurve Y g) : Prop where
  isStatic : X.IsStatic Z.c
  stripTerm_eq (t : ℝ) : X.stripTerm Z t = s.β₁
  isPairOperator : IsPairOperator he u ι R (.const ℝ s.β₂) (fun _ => A) fun _ => φ
  isNearCoupling : X.IsNearCoupling he u Z f η 1 0 ρ (fun _ => A) (fun _ => φ) ι
    (s.n.compLpL 2 volume) (s.n'.compLpL 2 volume)

/-- **The partner at the scale `ρ`**: the fields `ι'` over the second copy of the manifold, with the
static limits `s`, the matrices `B`, and the complex structure `J` which exchanges both copies. It
commutes with the equations up to the term `C`. The fields `ι` over the first copy are turned back
to a static field: on them `J` turns by the moving field `v`. -/
structure Partner.IsCopy (v : ℝ → Y → Fin 3 → ℝ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ) (ρ : ℝ)
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    (ι : (ℝ → Y → SpinorPair) → SquarePaths H) (R : PathOperator H)
    (ι' : (ℝ → Y → SpinorPair) → SquarePaths H') (R' : PathOperator H')
    (s : CoupledEnd (IntervalFunctions g Z.α Z.β) H') (B : Bool → Matrix (Fin g) (Fin g) ℝ)
    (J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))) (Q : Partner Y g) : Prop where
  mixes : Q.first.Mixes B
  cutoff_eq {i j : Fin g} {x : ℝ} (h : B (decide (1 / 2 < x)) i j ≠ 0) : η i x = η j x
  inner_eq {V V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪ι' V, ι' V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume Q.frame))
  isStaticEnd : Q.curve.IsStaticEnd Q.isFrame Q.field Z f η ρ (Q.form ρ 0) (Q.spinor ρ 0) ι' R' s
  isComplexFor : IsComplexFor
    (greenSum (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R'))) J C
  adjoint_eq : adjoint J = -J
  apply_eq {V V' U U' : ℝ → Y → SpinorPair} {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)} (hV : IsTestField univ V)
    (hV' : IsTestField univ V')
    (hU : ∀ t, Q.first.Turns Q.toExchangeSide B he u (v t) (V t) (V' t) (U t))
    (hU' : ∀ t, Q.toExchangeSide.Turns Q.first (fun s => (B s)ᵀ) Q.isFrame Q.field (Q.turn t)
      (V' t) (V t) (U' t))
    (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') (hy : IsPlanePath (Q.first.turnStrip B a a') y)
    (hy' : IsPlanePath (Q.toExchangeSide.turnStrip (fun s => (B s)ᵀ) a' a) y') :
      J.compLpL 2 volume ((lpPairs _ H _ H').symm
          ((dilatedPath Z.c_pos x, ι V), dilatedPath Z.c_pos x', ι' V')) =
        (lpPairs _ H _ H').symm ((dilatedPath Z.c_pos y, ι U), dilatedPath Z.c_pos y', ι' U')

/-- The exchange is an isometry. -/
theorem Partner.IsCopy.norm_apply {v : ℝ → Y → Fin 3 → ℝ}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ}
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C} {Q : Partner Y g}
    (h : Q.IsCopy v he u Z f η ρ ι R ι' R' s B J C) (x) : ‖J x‖ = ‖x‖ := by
  have h1 : J (J x) = -x := DFunLike.congr_fun h.isComplexFor.comp_self x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, h.adjoint_eq,
    neg_apply, h1, neg_neg]

end SeibergWitten.VortexSurface
