import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ZeroClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# The regular sheaf and sums of line bundles

The inverse images of the regular sheaves for smooth maps are regular sheaves. Here these
isomorphisms are compared for maps to sums of line bundles.

## Main results

* `WebsterWilliamson.QuotientStack.regularIso_inv_compIso`: composites of two maps.
* `WebsterWilliamson.QuotientStack.lineSum.regularIso_inv_comp_map`: maps to sums of line bundles.
-/

open CategoryTheory StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {R S T : QuotientStack k}

section Composite

variable {ρ : Map S T} (hρ : ρ.IsSmooth) {π : Map R S} (hπ : π.IsSmooth) {ψ : Map R T}
  (hψ : ψ.IsSmooth) (h : ρ.comp π = ψ)

theorem regularIso_inv_compIso : (regularIso F hπ ℓ).inv ≫
    (inverseImage hπ ℤ_[ℓ]).map (regularIso F hρ ℓ).inv ≫
      (Classes.compIso F ℓ @hπ @hρ @hψ h).hom.app (regularSheaf T F ℓ) =
        (regularIso F hψ ℓ).inv := by
  have h₁ := ChernClasses.map_regularIso_compIso (F := F) (ℓ := ℓ) hρ hπ hψ h
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc, ← h₁, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Composite

namespace lineSum

variable {ι : Type} {χ : ι → Character S} {χ' : ι → Character T} (hπ : (projection χ).IsSmooth)
  (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)

theorem regularIso_inv_sheafHom :
    (regularIso F hπ ℓ).inv ≫ sheafHom @hπ @hπ' @hφ @hΦ (regularIso F hφ ℓ).inv =
      (regularIso F hΦ ℓ).inv ≫ (inverseImage hΦ ℤ_[ℓ]).map (regularIso F hπ' ℓ).inv := by
  have hψ : (φ.comp (projection χ)).IsSmooth := Map.IsSmooth.comp hφ hπ
  have h₁ := regularIso_inv_compIso (F := F) (ℓ := ℓ) @hφ @hπ @hψ rfl
  have h₂ := regularIso_inv_compIso (F := F) (ℓ := ℓ) @hπ' @hΦ @hψ projection_comp_map
  rw [sheafHom, squareMap, reassoc_of% h₁, ← h₂, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app]
  exact congrArg _ (Category.comp_id _)

variable {U U' : QuotientStack k} {j : Map U (lineSum χ)} (hj : j.IsSmooth)
  {j' : Map U' (lineSum χ')} (hj' : j'.IsSmooth) {ω : Map U U'} (hω : ω.IsSmooth)
  {ψ : Map U (lineSum χ')} (hψ : ψ.IsSmooth) (h₁ : (map φ h).comp j = ψ) (h₂ : j'.comp ω = ψ)

/-- The maps from the regular sheaf to the inverse images of regular sheaves are natural. -/
theorem regularIso_inv_comp_map :
    ((regularIso F hj ℓ).inv ≫ (inverseImage hj ℤ_[ℓ]).map (regularIso F hπ ℓ).inv) ≫
        (inverseImage hj ℤ_[ℓ]).map (sheafHom @hπ @hπ' @hφ @hΦ (regularIso F hφ ℓ).inv) ≫
          (Classes.compIso F ℓ @hj @hΦ @hψ h₁).hom.app
            ((inverseImage hπ' ℤ_[ℓ]).obj (regularSheaf T F ℓ)) =
      (regularIso F hω ℓ).inv ≫ (inverseImage hω ℤ_[ℓ]).map
          ((regularIso F hj' ℓ).inv ≫ (inverseImage hj' ℤ_[ℓ]).map (regularIso F hπ' ℓ).inv) ≫
        (Classes.compIso F ℓ @hω @hj' @hψ h₂).hom.app
          ((inverseImage hπ' ℤ_[ℓ]).obj (regularSheaf T F ℓ)) := by
  have h₃ := regularIso_inv_compIso (F := F) (ℓ := ℓ) @hΦ @hj @hψ h₁
  have h₄ := regularIso_inv_compIso (F := F) (ℓ := ℓ) @hj' @hω @hψ h₂
  have h₅ : (inverseImage hj ℤ_[ℓ]).map ((inverseImage hΦ ℤ_[ℓ]).map (regularIso F hπ' ℓ).inv) ≫
    _ = _ := (Classes.compIso F ℓ @hj @hΦ @hψ h₁).hom.naturality (regularIso F hπ' ℓ).inv
  have h₆ : (inverseImage hω ℤ_[ℓ]).map ((inverseImage hj' ℤ_[ℓ]).map (regularIso F hπ' ℓ).inv) ≫
    _ = _ := (Classes.compIso F ℓ @hω @hj' @hψ h₂).hom.naturality (regularIso F hπ' ℓ).inv
  rw [Category.assoc, ← Functor.map_comp_assoc, regularIso_inv_sheafHom,
    Functor.map_comp_assoc, Functor.map_comp_assoc, h₅, h₆, reassoc_of% h₃, reassoc_of% h₄]

end lineSum

end WebsterWilliamson.QuotientStack
