/-
The moduli algebra has exactly one star that its projection respects.
-/
import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.Supplements.AGS.ModuliStar

/-!
# The star of the moduli algebra is unique

If some adjoints of the morphisms make the modular category unitary, the moduli algebra has exactly
one `*` to which the projection carries those of the loop algebra.

## Main result

* `DefectTQFT.AGS.IsModuliProjection.existsUnique_star`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat
open _root_.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace DefectTQFT.AGS

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

/-- **The `*` of the moduli algebra is unique** if some adjoints make the category unitary: exactly
one `*` is the image of that of the loop algebra, for all such adjoints and every root `κ` of the
inverse twist. -/
theorem IsModuliProjection.existsUnique_star (hπ : IsModuliProjection ℂ θ F g K π)
    (hd : ∃ d : DaggerCategory C, @IsUnitaryBraidedFusion C _ _ _ _ _ _ d) :
    ∃! _ : StarRing 𝔸, ∀ d : DaggerCategory C,
      @IsUnitaryBraidedFusion C _ _ _ _ _ _ d → ∀ (κ : 𝟭 C ≅ 𝟭 C) s, κ ≪≫ κ = θ.symm →
        @IsGraphStar C _ _ _ _ _ _ d κ F _ g m s → ∀ x, π (invariantStar s x) = star (π x) := by
  obtain ⟨h, -, κ, M, hκ, hM, hc, -⟩ := hπ
  exact Supplements.AGS.existsUnique_starRing h hκ hM hc hd

end DefectTQFT.AGS
