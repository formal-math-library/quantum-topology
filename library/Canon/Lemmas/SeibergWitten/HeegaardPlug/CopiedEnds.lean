/-
Ends of monopoles which are carried along copies of a fine field.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Path
import Canon.Lemmas.MonopoleFloer.Copies.Sections
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OwnEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameTurns

/-!
# Ends along copies

A fine field moves through copies of itself.  The monopoles are carried along, and so are their
ends: the isometries of the copies turn the sections, in the coordinates which have turned from the
directions of the copies to those of the plug.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.IsCopiedTurn`: the turn of the sections.
* `SeibergWitten.HeegaardPlug.AlignedField.IsCarriedEnd`: **an end which is carried along copies.**
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}

/-- **The turn `U` of the sections** over the datum at `v₀` to those over the datum at `v₁`, which
comes from the isometry `I` of pairs.  At `v₀` the one-forms are turned from the direction of `G₀`
to that of `N`, and at `v₁` from the direction of `G₁` to that of `F` and from there to that of
`N`. -/
def AlignedField.IsCopiedTurn (N : AlignedField F A H P ν ε δ μ B) (G₀ G₁ : ExactField o)
    (I : PairIso Y Y) {v₀ v₁ : V} (U : Completion (SmoothSection (Q.datum v₀).pairs) →L[ℝ]
      Completion (SmoothSection (Q.datum v₁).pairs)) : Prop :=
  ∃ (q₀ q₁ : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (h₀ : IsTame (Q.datum v₀).isLocalFrameOn (Q.datum v₀).field q₀)
    (h₁ : IsTame (Q.datum v₁).isLocalFrameOn (Q.datum v₁).field q₁)
    (hI : I.CarriesGradient (Q.isLocalFrameOn v₀) (Q.datum v₀).field q₀ (Q.isLocalFrameOn v₁)
      (Q.datum v₁).field q₁)
    (hi : PairIso.IsIsometry (D := (Q.datum v₀).perturb h₀) (D' := (Q.datum v₁).perturb h₁) I)
    (M₀ M₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)),
    (∀ y, M₀ y = formMul (VortexSurface.turnPath (N.exchangeUnit G₀.field y)
      (N.exchangeUnit (N.inFrame G₀).field y) 1)) ∧
    (∀ y, M₁ y = formMul (star (VortexSurface.turnPath (N.exchangeUnit (F.inFrame G₁).field y)
      (N.exchangeUnit (N.inFrame G₁).field y) 1 * VortexSurface.turnPath
        (N.exchangeUnit G₁.field y) (N.exchangeUnit (F.inFrame G₁).field y) 1))) ∧
    ∀ x, U x = (Q.datum v₁).fieldTerm M₁ (PairIso.sectionIso (D := (Q.datum v₀).perturb h₀)
      (D' := (Q.datum v₁).perturb h₁) hI hi ((Q.datum v₀).fieldTerm M₀ x))

/-- **The end `s₁` is carried from the end `s₀`** along the copies `K v` of the field `K 0`, for the
times `v` from `0` to `1`.  The monopoles `z v` correspond to each other.  They have the limits
`x v`, the references are `β v`, and `R` turns the frame of `K 0` to that of `K 1`. -/
structure AlignedField.IsCarriedEnd (N : AlignedField F A H P ν ε δ μ B) (m : Y → Fin 3 → ℝ) (r : ℝ)
    (R : FrameTurn Y) (K : ℝ → ExactField o) {γ : unitInterval → V}
    (β : ∀ v, (Q.datum (γ v)).ZeroTerm) (z : ℝ → MonopoleFloer.Field Y)
    (x : ∀ v, (Q.datum (γ v)).Limit) {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] (s₀ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs)))
    (s₁ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 1)).pairs))) : Prop where
  /-- The monopoles are carried along the copies. -/
  exists_isCopied : ∃ (X : DataPath Y) (Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (I : ℝ → PairIso Y Y),
    X.direction = m ∧ (∀ v ∈ Icc (0 : ℝ) 1, X.frame v = (fun k y => -(K v).frame k y) ∧
      X.form v = r • (K v).field) ∧ X.IsCopied Φ ∧ (∀ v, (I v).CarriesGradient (X.isLocalFrameOn 0)
        (X.datum 0).field (X.datum 0).perturbation (X.isLocalFrameOn v) (X.datum v).field
          (X.datum v).perturbation) ∧ IsSmoothFamily z ∧ ∀ v, z v = (I v).pair (z 0)
  /-- The turn `R` carries the first monopole to the last one. -/
  monopole_eq (q : Y) : imQ ((reverseField (fun _ => z 1) 0).1 q) =
      R.form (fun _ q => imQ ((reverseField (fun _ => z 0) 0).1 q)) 0 q ∧
    (reverseField (fun _ => z 1) 0).2 q = R.spinor (fun _ => (reverseField (fun _ => z 0) 0).2) 0 q
  isLimitAt (v : unitInterval) : (Q.datum (γ v)).IsLimitAt (r • (K v).field) (z v) (x v)
  isMovingLimit : Q.IsMovingLimit γ x
  isSymmetric (v : unitInterval) : (x v).term.toLinearMap.IsSymmetric
  isOwnEnd : N.IsOwnEnd m r (K 1) (β 1) (reverseField (fun _ => z 1) 0) (x 1) s₁
  β₁_eq : s₁.β₁ = s₀.β₁
  /-- The couplings correspond to each other, in turned coordinates. -/
  exists_coupling : ∃ I : Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃ₗᵢ[ℝ]
      Completion (SmoothSection (Q.datum (γ 1)).pairs),
    (∀ V, IsTestField univ V → I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((Q.datum (γ 0)).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K 0).field)
          (N.exchangeUnit (N.inFrame (K 0)).field) 1 V)) =
      (Q.datum (γ 1)).oppositePath 1 (turnBack (fun _ => N.exchangeUnit (K 1).field)
        (N.exchangeUnit (N.inFrame (K 1)).field) 1 (R.pair V))) ∧
    s₁.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L s₀.n ∧
    s₁.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L s₀.n'

end SeibergWitten.HeegaardPlug
