/-
The ends of operators at monopoles over fine fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LimitParts
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit
import Canon.Lemmas.SeibergWitten.VortexSurface.AffineTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# The end of a monopole

The linearised equations at a monopole of a field have the limit of the monopole as their term of
order zero. At the end of a coupled operator the one-forms are turned from the direction of this
field to that of the field of the plug, and the terms follow the turn.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsOwnEnd`: the end that belongs to a monopole.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsOwnEnd.exists_terms_eq`: its terms.
* `SeibergWitten.HeegaardPlug.AlignedField.isOwnEnd_of_terms_eq`: the terms determine it.
-/

open Manifold MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The end of a monopole** `y` of the field `r • G`: the limit `x` is that of `y`, and the terms
of `s` turn from the direction of `G` to that of `N`. -/
structure AlignedField.IsOwnEnd (N : AlignedField F A H P ν ε δ μ B) (m : Y → Fin 3 → ℝ) (r : ℝ)
    (G : ExactField o) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}
    {v : V} (β : (Q.datum v).ZeroTerm) (y : MonopoleFloer.Field Y) (x : (Q.datum v).Limit)
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (s : MovedEnd H₁ (Completion (SmoothSection (Q.datum v).pairs))) : Prop where
  /-- The frames are opposite. -/
  frame_eq : Q.frame v = fun k x => -G.frame k x
  /-- The limit is that of the monopole. -/
  isLimitAt : (Q.datum v).IsLimitAt (r • G.field) (reverseField (fun _ => y) 0) x
  /-- The end starts at the equations at the limit. -/
  start_eq : s.start = β - x.term
  /-- The terms are those of the linearised equations, in turned one-forms. -/
  isPairOperator (θ : unitInterval) : IsPairOperator G.isFrame (fun q => G.vector (m q) q)
    (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
      (N.exchangeUnit (N.inFrame G).field) θ V))
    (oppositeOperator ((Q.datum v).green β)) (.const ℝ (s.terms θ)) (fun _ q => imQ (y.1 q))
    fun _ => y.2

variable {N : AlignedField F A H P ν ε δ μ B} {m : Y → Fin 3 → ℝ} {r : ℝ} {G : ExactField o}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
  {β : (Q.datum v).ZeroTerm} {y : MonopoleFloer.Field Y} {x : (Q.datum v).Limit} {H₁ : Type}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {s : MovedEnd H₁ (Completion (SmoothSection (Q.datum v).pairs))}
  (hQ : Q.direction = m) (hβ : ((Q.datum v).line (.const ℝ β)).IsInvertible)
  (hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit G.field))
  (hN : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit (N.inFrame G).field)) {κ : ℝ}
  (hκ : 0 < κ)
  (h : ∀ q, κ ≤ 1 + N.exchangeUnit (N.inFrame G).field q ⬝ᵥ N.exchangeUnit G.field q)
  {T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)} (hT : x.term = (Q.datum v).fieldTerm T₀)
include hQ hβ hG hN hκ h hT

/-- The linearised equations at the monopole, while the one-forms turn. -/
private theorem AlignedField.isPairOperator_turnedPart (he : Q.frame v = fun k x => -G.frame k x)
    (hx : (Q.datum v).IsLimitAt (r • G.field) (reverseField (fun _ => y) 0) x)
    {θ : unitInterval} {T' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hT' : ∀ q, T' q = (Q.datum v).turnedPart (N.exchangeUnit G.field)
      (N.exchangeUnit (N.inFrame G).field) T₀ θ q) :
    IsPairOperator G.isFrame (fun q => G.vector (m q) q)
      (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
        (N.exchangeUnit (N.inFrame G).field) θ V))
      (oppositeOperator ((Q.datum v).green β)) (.const ℝ (β - (Q.datum v).fieldTerm T'))
      (fun _ q => imQ (y.1 q)) fun _ => y.2 := by
  subst hQ
  have ho : AreOpposite (Y := Y) G.frame (Q.frame v) (fun q => G.vector (Q.direction q) q)
      (Q.datum v).field 0 0 := by
    refine ⟨he, funext fun (q : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    change ∑ k, Q.direction q k • Q.frame v k q = -∑ k, Q.direction q k • G.frame k q
    simp [he]
  exact hx.isPairOperator_turnedPart rfl ho hβ hG hN hκ h hT hT'

/-- **The terms** of the end of a monopole. -/
theorem AlignedField.IsOwnEnd.exists_terms_eq (hs : N.IsOwnEnd m r G β y x s) (θ : unitInterval) :
    ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair), s.terms θ = β - (Q.datum v).fieldTerm T' ∧
      ∀ q, T' q = (Q.datum v).turnedPart (N.exchangeUnit G.field)
        (N.exchangeUnit (N.inFrame G).field) T₀ θ q := by
  obtain ⟨T', hT'⟩ := Q.exists_turnedPart (X := Unit) (γ := fun _ => v) continuous_const
    (v := fun _ => N.exchangeUnit G.field) (w := fun _ => N.exchangeUnit (N.inFrame G).field)
    (hG.comp contMDiff_snd) (hN.comp contMDiff_snd) (fun _ q => hκ.trans_le (h q)) (.const _ T₀)
  refine ⟨T' ((), θ), ?_, hT' () θ⟩
  exact (hs.isPairOperator θ).unique
    (isPairOperator_turnedPart hQ hβ hG hN hκ h hT hs.frame_eq hs.isLimitAt (hT' () θ))
    (denseRange_oppositeOperator (SliceDatum.denseRange_green hβ))

/-- **The terms determine** the end of a monopole. -/
theorem AlignedField.isOwnEnd_of_terms_eq (he : Q.frame v = fun k x => -G.frame k x)
    (hx : (Q.datum v).IsLimitAt (r • G.field) (reverseField (fun _ => y) 0) x)
    (hs : s.start = β - x.term)
    (hs' : ∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
      s.terms θ = β - (Q.datum v).fieldTerm T' ∧
        ∀ q, T' q = (Q.datum v).turnedPart (N.exchangeUnit G.field)
          (N.exchangeUnit (N.inFrame G).field) T₀ θ q) : N.IsOwnEnd m r G β y x s := by
  refine ⟨he, hx, hs, fun θ => ?_⟩
  obtain ⟨T', h1, hT'⟩ := hs' θ
  rw [h1]
  exact isPairOperator_turnedPart hQ hβ hG hN hκ h hT he hx hT'

end SeibergWitten.HeegaardPlug
