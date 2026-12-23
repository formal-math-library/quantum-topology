/-
Two disjoint surgeries commute on elements up to sign of Floer homology over the integers.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureSquares
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SignedClasses
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.SquareWindings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareClasses
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareExchanges

/-!
# Both orders of two surgeries over the integers

Over the integers the morphism of an exchange is the composite through a handlebody in the middle
for one label, and the composites for all other labels are zero.  So two disjoint surgeries commute
on the elements of Floer homology up to sign, when one of them is on a knot the angle of which
extends, such as a binding, and the other one on a knot of infinite order.

## Main results

* `RefinedNotions.HasSignedComposites.isTotal`: sums of composites.
* `RefinedNotions.IsSurgerySquare.hasTotals_signedClasses`: both orders.
-/

open CategoryTheory Limits Set Filter Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding pairModel vertexIso exchangeHom IsExchangeClass turnHom
open FurtherProofs.ContactClass GaugeAnalysis.KnotExterior BasedSurface RefinedNotions.SignedNaturality
open StatementNotions
open scoped Manifold Topology ENNReal

noncomputable section

namespace RefinedNotions

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : SurfaceTheory .hat SignedGroup.{0}} {hN : N.HasPureExchanges}
  {B : SurfaceNecks N}
  {G : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), PlainReading s B.pairModel}
  {hG : ∀ {Y : BasedThreeManifold} (s : Y.SpinClass), (G s).IsNatural}
  {hof : ∀ {Y : BasedThreeManifold} {s : Y.SpinClass} {n : FloerVertex Y .hat s}
    {o : n.diagram.Orientations}, IsAbsoluteFor s o → Function.Surjective (SignedFloerLimit.of n o)}
  {hR : ∀ {F : BasedSurface} {P Q : BodyPair F},
    WithoutSigns @IsSimpleExchange (.ofBodyPair P) (.ofBodyPair Q) → Q.lower = P.lower}

/-- **The morphism of an exchange** is the composite through a handlebody for one label. -/
theorem HasSignedComposites.isTotal {F : BasedSurface} {P R : BodyPair F} {X : Body F}
    (H : HasSignedComposites P R X hN B) (h₀ : IsPureExchange P R)
    (h₁ : ∀ Q : MiddlePair P X, IsSimpleExchange P Q.1)
    (h₂ : ∀ Q : MiddlePair P X, IsSimpleExchange Q.1 R) :
    (signedClasses G hG hof (simpleHoms hN B) hR).IsTotal P R X fun z =>
      z ≫ (pureHoms hN B).all h₀.withoutSigns where
  fst hl hu := ⟨h₁ ⟨_, hl, hu⟩, rfl, rfl⟩
  snd hl hu := ⟨h₂ ⟨_, hl, hu⟩, rfl, rfl⟩
  eq_zero {z} hz := by
    obtain ⟨g₀, g₁, g₂, Q₀, e, -⟩ := H
    refine (whisker_eq z e).symm.trans ((Category.assoc _ _ _).symm.trans ((eq_whisker
      (hz Q₀.1 ⟨h₁ Q₀, rfl, rfl⟩ Q₀.2.2) _).trans zero_comp))
  eq {z Q} h h' hQ hz := by
    obtain ⟨g₀, g₁, g₂, Q₀, e, e'⟩ := H
    let q : MiddlePair P X := ⟨Q, h.chern.isPureExchange.lower_eq, hQ⟩
    by_cases hq : q = Q₀
    · subst hq
      exact (Category.assoc _ _ _).trans (whisker_eq z e)
    · refine ((Category.assoc _ _ _).trans ((whisker_eq z (e' q hq)).trans comp_zero)).trans ?_
      refine ((whisker_eq z e).symm.trans ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (hz Q₀.1 ⟨h₁ Q₀, rfl, rfl⟩ Q₀.2.2 fun h => hq (Subtype.ext h.symm)) _).trans
          zero_comp))).symm

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
  {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂} {E₁ : DualTube X X₁ T}
  {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂}

/-- **Two disjoint surgeries commute** on elements up to sign of Floer homology over the integers,
on a knot the angle of which extends and on one of infinite order. -/
theorem IsSurgerySquare.hasTotals_signedClasses
    (hK : ∀ (E : PointedDiagram) (m : Fin E.k), (N.on E m 0).CountsTriangles)
    (Q : IsSurgerySquare E₁ E₂ E₃ E₄) (D : LinkSide T S) {f : X.carrier → ℝ}
    (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) (hE₁ : HasTubeAngle E₁)
    (hE₄ : HasTubeAngle E₄) (hC : HasInfiniteCore C) :
    (signedClasses G hG hof (simpleHoms hN B) hR).HasTotals E₁ E₂ E₃ D.side := by
  intro F i i₁ i₂ i₃ hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃ v P R hPl hP hR hl
  obtain ⟨⟨-, g₁, g₂, -⟩, -, g₁', g₂', -⟩ :=
    Q.hasHatComposites D hD hfT hfS hT hS hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃ hP hR hl
  obtain ⟨g, μ, ν, c, hμν, s₀, s₁, s₂, s₃, -⟩ :=
    Q.exists_systems D hD hfT hfS hT hS hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃
  have key (M : MiddlePair P (dyingLoops i₁ u₁)) (M' : MiddlePair P (dyingLoops i₂ u₂)) :=
    Q.isNullExchange_and_isFreeExchange D hD hfT hfS hT hS hE₁ hE₄ hC hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃
      v hPl hP M.2.2 M'.2.2 hR (g₁ M) (g₂ M) (g₁' M') (g₂' M')
  let M₀ : MiddlePair P (dyingLoops i₁ u₁) :=
    ⟨⟨P.lower, _, _, P.exists_lower, ⟨_, _, s₁⟩, 0, rfl⟩, rfl, rfl⟩
  let M₀' : MiddlePair P (dyingLoops i₂ u₂) :=
    ⟨⟨P.lower, _, _, P.exists_lower, ⟨_, _, s₂⟩, 0, rfl⟩, rfl, rfl⟩
  obtain ⟨L, e, x, y, a, a', -, -, hxy, e₀, e₁, e₂, e₃⟩ := exists_squareBodies hμν s₀ s₁ s₂ s₃
  obtain ⟨⟨k₁, k₂⟩, k₁', k₂'⟩ := key M₀ M₀'
  obtain ⟨H, H'⟩ := hasSignedComposites_handle hN B hK k₁' k₂' e hxy (hP.trans e₃.symm)
    (hR.trans e₀.symm) (S := M₀.1) (S' := M₀'.1) e₁.symm e₂.symm k₁.isPureExchange
      k₂.isPureExchange k₁'.isPureExchange k₂'.isPureExchange
  obtain ⟨h₀, -⟩ := id H
  exact ⟨_, H.isTotal h₀ (fun M => .inr (key M M₀').1.1) fun M => .inl (key M M₀').1.2,
    H'.isTotal h₀ (fun M => .inl (key M₀ M).2.1) fun M => .inr (key M₀ M).2.2⟩

end RefinedNotions

end
