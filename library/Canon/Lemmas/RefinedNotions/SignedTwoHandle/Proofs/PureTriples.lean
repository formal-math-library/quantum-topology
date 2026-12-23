/-
The values of the morphisms of pure exchanges, with signs, at admissible triples.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ExchangeValues
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureMorphisms
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatTriples

/-!
# Values of the morphism of a pure exchange

In a theory of surfaces the morphism of a pure exchange of pairs of handlebodies is that of every
admissible triple of families of circles.

## Main results

* `RefinedNotions.pureTurn_eq_turnHom`: the values of the morphism of a pure exchange.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality RefinedNotions.SignedNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {m : Fin E.k}
  {F : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {T : SurfaceTheory .hat C} (hT : T.HasPureExchanges)
  (h : IsPureExchange P Q)

/-- **The morphism of a pure exchange** at an admissible triple of families of circles. -/
theorem pureTurn_eq_turnHom (κ : H1 E.Surface) {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (hc : IsAdmissibleFamily m (exchangeSides d m P Q) ![a, b, b'] ![0, 1, 2])
    (r : CirclePath (pairTuples d m P) ha hb hx Z) (q : CirclePath (pairTuples d m Q) ha hb' hx' Z)
    {h₁ h₂ h₃ h₁' h₂' h₃'} :
    pureTurn hk hd hT h κ ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩
        ⟨a, b', ha, hb', hx', h₁', h₂', h₃', Z, q⟩ =
      (T.on E m κ).turnHom (hT κ ⟨hk, F, d, P, Q, hd, h, rfl, rfl, hc⟩) r q := by
  obtain ⟨z, x, y, h6, hs⟩ :=
    exists_isHatFamily_of_isAdmissibleFamily hk hd h.toIsUpperExchange hc
  exact (isExchangeClass_pure hk hd hT h κ).exchangeHom_eq_turnHom_of_comp
    (R' := IsAdmissibleFamily m (exchangeSides d m P Q)) (fun hc he hn => hc.comp hk he hn)
    (fun hc => ⟨hT κ ⟨hk, F, d, P, Q, hd, h, rfl, rfl, hc⟩,
      isPairSetting_hat hk hc (i := 0) (j := 1) (by decide) rfl rfl, isPairSetting_hat hk hc
        (i := 0) (j := 2) (by decide) (congrArg (bodyCircles d m) h.lower_eq) rfl⟩) h6 hs _ r q

end RefinedNotions
