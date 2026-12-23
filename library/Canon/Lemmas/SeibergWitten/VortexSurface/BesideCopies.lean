/-
The linearised equations along a line, beside the copies of the partner of its curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.LinearLines

/-!
# Lines beside the copies of a partner

A holomorphic curve can be exchanged with a partner that does not move. At each scale the partner is
a static operator over a copy of the manifold. Beside it the linearised equations along the curve,
coupled to the functions on its wide strip, are almost complex linear.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsBesideCopies`: coupled operators along a curve, beside
  all copies of the partner at one scale.

## Main results

* `SeibergWitten.VortexSurface.exists_isBesideCopies`
* `SeibergWitten.VortexSurface.WideCurve.HasOperators.isCoupledLine`: **the operators of a line.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

universe v

namespace SeibergWitten.VortexSurface

variable {g m : ℕ}

/-- **The curve `X` is beside the copies of its partner `Q`** at the scale `ρ`: couplings near the
curve, up to `ε`, give coupled operators between their limits, beside each copy. The fields are
turned back from `w`, and the columns are near the fields `G`. -/
def WideCurve.IsBesideCopies {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : ℝ → Y → Fin 3 → ℝ) (Z : StripSize g) (f : ℂ → ℝ)
    (η : Fin g → ℝ → ℝ) (τ : ℂ → ℝ) (ε ρ : ℝ) (G : Fin m → ℝ → Y → SpinorPair)
    (A φ : ℝ → Y → ℍ[ℝ]) (Q : Partner Y g) (X : WideCurve Y g) : Prop :=
  ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    {s t : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    IsPairOperator he u ι R b A φ → X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N' →
    Tendsto (X.stripTerm Z) atBot (𝓝 s.β₁) → Tendsto (X.stripTerm Z) atTop (𝓝 t.β₁) →
    Tendsto b atBot (𝓝 s.β₂) → Tendsto b atTop (𝓝 t.β₂) →
    coupledOperator Z.green R N N' (X.stripTerm Z) b (Z.M / Z.r) ∈
      greenHull 1 (greenSum Z.green (adjoint R)) (s.path (Z.M / Z.r) 1) (t.path (Z.M / Z.r) 1) →
    Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ a : Fin m → SquarePaths H,
    (∀ i, ‖a i - ι (G i)‖ ≤ ε) →
    AreLinearColumns J ε (fun i => (lpProd _ _ volume).symm
      ((lpProd _ H volume).symm (0, a i), 0)) →
        IsCoupledLine 1 Z.green R (greenSum Z.green (adjoint R')) J C (Z.M / Z.r) s t
          (s'.path (Z.M / Z.r) 1) (X.stripTerm Z) b N N' a

/-- Couplings near a curve give coupled operators between their limits, beside each copy of the
partner. -/
theorem exists_isBesideCopies (m : ℕ) (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → ∃ ε > 0, ∀ᶠ ρ in atTop,
        X.IsBesideCopies he u w Z f η τ ε ρ (fun i => G i ρ) (A ρ) (φ ρ) Q := by
  refine ((exists_isBelow m B hf).and (exists_isLinearBeside m B hf)).mono ?_
  intro Z η τ C _ _ ⟨h1, h2⟩ Y _ _ _ _ _ _ _ e he u w n θ G W A φ z X Q hC h hQ
  obtain ⟨ε₁, hε₁, h1⟩ := h1 hC h
  obtain ⟨ε₂, hε₂, h2⟩ := h2 hC h hQ
  refine ⟨min ε₁ ε₂, by positivity, ?_⟩
  have h3 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have h4 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  filter_upwards [h1, h2] with ρ h1 h2
  intro H H' _ _ _ _ _ _ ι R b N N' s t ι' R' s' B J C' hι hb hN h5 h6 h7 h8 h9 hP a ha ha'
  exact
    { tendsto_fst_atBot := by simpa using h5
      tendsto_fst_atTop := by simpa using h6
      tendsto_snd_atBot := by simpa using h7
      tendsto_snd_atTop := by simpa using h8
      mem_greenHull := h9
      isBelow := fun κ hκ => h1 hι hb (hN.mono h3) κ hκ a fun i => (ha i).trans h3
      isLinearBeside := h2 hι hb (hN.mono h4) hP a (fun i => (ha i).trans h4) (ha'.mono h4) }

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {ξ : Fin g → ℝ → ℝ}
  {τ r : ℝ} {χ : ℂ → ℝ} {ε ε₁ : ℝ} {n : ℕ} {G : Fin m → ℝ → D.Slice → SpinorPair}
  {W₁ : Fin n → ℝ → D.Slice → SpinorPair} {A φ : ℝ → D.Slice → ℍ[ℝ]} {β : D.ZeroTerm}
  {k : D.Slice → ℂ} {v : ℝ → D.Slice → Fin 3 → ℝ} {x x' w : D.Slice → Fin 3 → ℝ}
  {s t : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
  {b : unitInterval → ℝ →ᵇ D.ZeroTerm}
  {W : unitInterval → Fin n → SquarePaths (Completion (SmoothSection D.pairs))}
  {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs))} {X Xs Xt : WideCurve D.Slice g}

/-- **The operators of a line, beside a copy of the partner.** -/
theorem WideCurve.HasOperators.isCoupledLine {Q : Partner D.Slice g}
    (h : WideCurve.HasOperators he u Z f ξ τ r χ ε W₁ A φ β k v x x' w s t b W N N' X Xs Xt)
    (hQ : X.IsBesideCopies he u v Z f ξ χ ε₁ r G A φ Q) (hε : ε ≤ ε₁) {H' : Type}
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι' : (ℝ → D.Slice → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C}
    (hJ : Q.IsCopy v he u Z f ξ r (fun V => D.oppositePath k (turnBack v w 1 V))
      (oppositeOperator (D.green β)) ι' R' s' B J C)
    {a : Fin m → SquarePaths (Completion (SmoothSection D.pairs))}
    (ha : ∀ i, ‖a i - D.oppositePath k (turnBack v w 1 (G i))‖ ≤ ε₁)
    (ha' : AreLinearColumns J ε₁ fun i => (lpProd _ _ volume).symm
      ((lpProd _ (Completion (SmoothSection D.pairs)) volume).symm (0, a i), 0)) :
    IsCoupledLine 1 Z.green (oppositeOperator (D.green β)) (greenSum Z.green (adjoint R')) J C
      (Z.M / Z.r) s.toCoupledEnd t.toCoupledEnd (s'.path (Z.M / Z.r) 1) (X.stripTerm Z) (b 1) N N'
        a := by
  have h1 := h.isMovedLine.tendsto_atBot 1
  have h2 := h.isMovedLine.tendsto_atTop 1
  simp only [one_mul, Path.target] at h1 h2
  exact hQ (fun V V' => h.inner_eq) h.isPairOperator (h.isNearCoupling.mono hε)
    h.tendsto_stripTerm.1 h.tendsto_stripTerm.2 h1 h2 (h.mem_greenHull _) hJ a ha ha'

end SeibergWitten.VortexSurface
