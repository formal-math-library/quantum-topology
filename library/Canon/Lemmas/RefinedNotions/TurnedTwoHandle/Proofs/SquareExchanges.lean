/-
Two disjoint surgeries commute on pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SquareBodies
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SquareSystems
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatSquares

/-!
# Two disjoint surgeries on one surface

A surface in a based manifold bounds a side below two disjoint tubes. Surgeries on either or both
leave the side and change the handlebody above it. The maps in the hat flavour of both surgeries in
either order are those of the two at once.

## Main result

* `RefinedNotions.IsSurgerySquare.hasHatComposites`: the two orders.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon FurtherTheory.FloerNaturality FloerAnalysis FloerAnalysis.Link GaugeAnalysis.KnotExterior
open FurtherProofs.FloerNaturality

variable {X X₁ X₂ Z : BasedThreeManifold} {K C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {S : Knot.Tube C} {C₁ : Knot.Link (𝓡 3) X₁.carrier 1} {S₁ : Knot.Tube C₁}
  {K₂ : Knot.Link (𝓡 3) X₂.carrier 1} {T₂ : Knot.Tube K₂}

/-- **Two disjoint surgeries commute** on pairs of handlebodies: the exchange of the handlebody
above a side after both surgeries for that before them goes through the one after either. -/
theorem IsSurgerySquare.hasHatComposites {E₁ : DualTube X X₁ T} {E₂ : DualTube X X₂ S}
    {E₃ : DualTube X₁ Z S₁} {E₄ : DualTube X₂ Z T₂} (Q : IsSurgerySquare E₁ E₂ E₃ E₄)
    (D : LinkSide T S) {f : X.carrier → ℝ}
    (hD : D.side.IsBelow f (T.closedTube ∪ S.closedTube))
    (hfT : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
    (hfS : ∀ x, levelFn S x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn S y)
    (hT : X.basepoint ∉ T.closedTube) (hS : X.basepoint ∉ S.closedTube) {F : BasedSurface}
    {i : C(F, X.carrier)} {i₁ : C(F, X₁.carrier)} {i₂ : C(F, X₂.carrier)} {i₃ : C(F, Z.carrier)}
    (hi : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i) (hr : range i = frontier D.side.carrier)
    (hp : i F.point = X.basepoint) (h₁ : ∀ x, E₁.toBase (i₁ x) = i x)
    (h₂ : ∀ x, E₂.toBase (i₂ x) = i x) (h₃ : ∀ x, E₃.toBase (i₃ x) = i₁ x)
    (u : ∀ x, i x ∈ D.side.carrierᶜ) (u₁ : ∀ x, i₁ x ∈ (E₁.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₂ : ∀ x, i₂ x ∈ (E₂.toBase ⁻¹' D.side.carrier)ᶜ)
    (u₃ : ∀ x, i₃ x ∈ (E₃.toBase ⁻¹' (E₁.toBase ⁻¹' D.side.carrier))ᶜ) {P R : BodyPair F}
    (hP : P.upper = dyingLoops i₃ u₃) (hR : R.upper = dyingLoops i u) (h : R.lower = P.lower) :
    HasHatComposites P R (dyingLoops i₁ u₁) ∧ HasHatComposites P R (dyingLoops i₂ u₂) := by
  obtain ⟨g, μ, ν, c, hμν, s₀, s₁, s₂, s₃, -⟩ :=
    Q.exists_systems D hD hfT hfS hT hS hi hr hp h₁ h₂ h₃ u u₁ u₂ u₃
  obtain ⟨K, e, x, y, a, a', -, -, hxy, e₀, e₁, e₂, e₃⟩ := exists_squareBodies hμν s₀ s₁ s₂ s₃
  rw [← e₁, ← e₂]
  exact hasHatComposites_handle e hxy (hP.trans e₃.symm) (hR.trans e₀.symm) h

end RefinedNotions

end
