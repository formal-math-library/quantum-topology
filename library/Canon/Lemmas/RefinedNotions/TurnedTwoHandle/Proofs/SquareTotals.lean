/-
Two disjoint surgeries commute on classes over the field with two elements.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareClasses
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareExchanges

/-!
# Both orders of two surgeries in the hat flavour

Over the field with two elements the map of an exchange is the sum of the composites through the
handlebodies in the middle, for either of two disjoint surgeries.

## Main results

* `RefinedNotions.HasHatComposites.isTotal`: sums of composites.
* `RefinedNotions.IsSurgerySquare.hasTotals`: both orders.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass GaugeAnalysis.KnotExterior
open scoped Manifold Topology

noncomputable section

namespace RefinedNotions

section Composites

variable {F : BasedSurface} {P Q R : BodyPair F}

/-- **A class with one image.** If a class of the first pair has a nonzero image for one label of
the middle handlebody alone, its image for the last pair is that of this image. -/
theorem HasHatComposites.exchangeMap_eq {X : Body F} (H : HasHatComposites P R X)
    (h₁ : IsUpperExchange P Q) (h₂ : IsUpperExchange Q R) (h₀ : IsUpperExchange P R)
    {z : pairHomology P} (hQ : Q.upper = X)
    (hz : ∀ (Q' : BodyPair F) (h : IsUpperExchange P Q'), Q'.upper = X → Q' ≠ Q →
      exchangeMap h z = 0) : exchangeMap h₂ (exchangeMap h₁ z) = exchangeMap h₀ z := by
  classical
  obtain ⟨g₀, g₁, g₂, s, hs⟩ := H
  let q : MiddlePair P X := ⟨Q, h₁.lower_eq, hQ⟩
  have e := congrArg (fun φ => ((homologyFunctor (ZMod 2)).map φ).hom z)
    (hs _ (Finset.subset_insert q s))
  rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_eq_single q] at e
  · rw [Functor.map_comp] at e
    exact e
  · intro q' _ hq
    rw [Functor.map_comp]
    exact (congrArg ((homologyFunctor (ZMod 2)).map (hatHoms.hom (g₂ q'))).hom
      (hz q'.1 (g₁ q') q'.2.2 fun h => hq (Subtype.ext h))).trans (map_zero _)
  · exact fun h => (h (Finset.mem_insert_self _ _)).elim

/-- A class without images in the middle has none at the end. -/
theorem HasHatComposites.exchangeMap_eq_zero {X : Body F} (H : HasHatComposites P R X)
    (h₀ : IsUpperExchange P R) {z : pairHomology P}
    (hz : ∀ (Q : BodyPair F) (h : IsUpperExchange P Q), Q.upper = X → exchangeMap h z = 0) :
    exchangeMap h₀ z = 0 := by
  obtain ⟨g₀, g₁, g₂, s, hs⟩ := H
  have e := congrArg (fun φ => ((homologyFunctor (ZMod 2)).map φ).hom z) (hs s subset_rfl)
  rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply,
    Finset.sum_eq_zero fun q _ => ?_] at e
  · exact e.symm
  · rw [Functor.map_comp]
    exact (congrArg ((homologyFunctor (ZMod 2)).map (hatHoms.hom (g₂ q))).hom
      (hz q.1 (g₁ q) q.2.2)).trans (map_zero _)

/-- **The map of an exchange** is the sum of the composites through a handlebody. -/
theorem HasHatComposites.isTotal {X : Body F} (H : HasHatComposites P R X)
    (h₀ : IsUpperExchange P R) : hatClasses.IsTotal P R X (exchangeMap h₀) where
  fst hl hu := have ⟨_, g, _, _⟩ := H; g ⟨_, hl, hu⟩
  snd hl hu := have ⟨_, _, g, _⟩ := H; g ⟨_, hl, hu⟩
  eq_zero hz := H.exchangeMap_eq_zero h₀ hz
  eq h h' hQ hz := H.exchangeMap_eq h h' h₀ hQ hz

end Composites

/-- **Two disjoint surgeries commute** on classes over the field with two elements. -/
theorem IsSurgerySquare.hasTotals {X X₁ X₂ Z : BasedThreeManifold}
    {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K} {S : Knot.Tube C}
    {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁} {K₂ : Knot.Link (𝓡 3) X₂.carrier 1}
    {T₂ : Knot.Tube K₂} {E₁ : DualTube X X₁ T} {E₂ : DualTube X X₂ S} {E₃ : DualTube X₁ Z S₁}
    {E₄ : DualTube X₂ Z T₂} (Q : IsSurgerySquare E₁ E₂ E₃ E₄) (D : LinkSide T S)
    {f : X.carrier → ℝ} (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) :
    hatClasses.HasTotals E₁ E₂ E₃ D.side := by
  intro F i i₁ i₂ i₃ hi hr hp e₁ e₂ e₃ u u₁ u₂ u₃ _ P R _ hP hR hl
  obtain ⟨h₁, h₂⟩ := Q.hasHatComposites D hD hfT hfS hT hS hi hr hp e₁ e₂ e₃ u u₁ u₂ u₃ hP hR hl
  obtain ⟨g₀, -⟩ := id h₁
  exact ⟨_, h₁.isTotal g₀, h₂.isTotal g₀⟩

end RefinedNotions

end
