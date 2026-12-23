/-
Coherent loose data made standard in boxes at their coupons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Bend

/-!
# Standard data

Coherent loose data are isotopic, with the same graph and the same coupons, to data that are
standard in boxes at the coupons: their ends are first straightened in front of the coupons and
then bent to the standard legs.

## Main results

* `StandardForms.SkeinBaseChange.exists_standardised`: the standard data.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {ψ : ℝ × ℝ × ℝ → X} {N : Set (ℝ × ℝ × ℝ)}

/-- **Standard data.** Coherent loose data in a chart are isotopic to loose data in the chart,
with the same graph and the same coupons, that are standard in boxes at the coupons. -/
theorem exists_standardised (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose)
    (hSN : shapePoints S ⊆ N) (hc : IsCoherent S) :
    ∃ g ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ,
      Shape.IsLoose (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ∧
      shapePoints (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ⊆ N ∧
      Nonempty (StandardBoxes (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) N) ∧
      ∀ T T' : InManifold C o, T.figure = Figure.image I ψ (shapeFigure S) →
        T'.figure = Figure.image I ψ
          (shapeFigure (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C)) →
        IsLooseIsotopic univ T T' := by
  obtain ⟨Φ, W, hΦ⟩ := exists_frontCharts hS hψ.isOpen hSN
  obtain ⟨leg, x, hleg, hxI, hxm, hat⟩ := exists_legPlaces hS hc
  obtain ⟨g₁, ν₁, ρ, Z, hS₁, hN₁, hstr, hiso₁⟩ :=
    exists_straightened hS hψ hSN hΦ hleg hxI hxm hat
  obtain ⟨g, ν, hS', hN', hbox, hiso⟩ := exists_bent (S := ⟨S.graph, S.colouring, g₁, ν₁, S.plaque⟩)
    hS₁ hψ hN₁ hΦ hleg hxI hxm hstr
  refine ⟨g, ν, hS', hN', hbox, fun T T' h h' => ?_⟩
  obtain ⟨T₁, hT₁⟩ := exists_looseGraph hψ hS₁ hN₁
  exact .trans _ _ _ (hiso₁ T T₁ h hT₁) (hiso T₁ T' hT₁ h')

end StandardForms.SkeinBaseChange

end
