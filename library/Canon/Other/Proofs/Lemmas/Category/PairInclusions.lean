import Canon.Other.Proofs.Category.MiddleBalance

/-!
# Comparisons of monoidal functors on pairs restricted to the two factors

For a monoidal functor on a product, the comparisons of its restrictions along the inclusions of
the two factors are its comparisons on pairs with units.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T] (P : C × D ⥤ T) [P.Monoidal]

/-- The unit comparison on first components. -/
theorem inclLeft_comp_ε : ε (inclLeft C D ⋙ P) = ε P := by
  have h : ε (inclLeft C D) = 𝟙 (𝟙_ C, 𝟙_ D) := by
    ext
    · simp
    · simp; rfl
  rw [comp_ε, h]
  exact (congrArg (ε P ≫ ·) (P.map_id _)).trans (Category.comp_id _)

/-- The unit comparison on second components. -/
theorem inclRight_comp_ε : ε (inclRight C D ⋙ P) = ε P := by
  have h : ε (inclRight C D) = 𝟙 (𝟙_ C, 𝟙_ D) := by
    ext
    · simp; rfl
    · simp
  rw [comp_ε, h]
  exact (congrArg (ε P ≫ ·) (P.map_id _)).trans (Category.comp_id _)

/-- The product comparison on first components multiplies the units in the second. -/
theorem inclLeft_comp_μ (X Y : C) : μ (inclLeft C D ⋙ P) X Y =
    μ P (X, 𝟙_ D) (Y, 𝟙_ D) ≫ P.map (𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙_ D)).hom) := by
  have h : μ (inclLeft C D) X Y = (𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙_ D)).hom) := by
    ext
    · simp
    · simp; rfl
  rw [comp_μ, h]
  rfl

/-- The product comparison on second components multiplies the units in the first. -/
theorem inclRight_comp_μ (X Y : D) : μ (inclRight C D ⋙ P) X Y =
    μ P (𝟙_ C, X) (𝟙_ C, Y) ≫ P.map ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) := by
  have h : μ (inclRight C D) X Y = ((λ_ (𝟙_ C)).hom ×ₘ 𝟙 (X ⊗ Y)) := by
    ext
    · simp; rfl
    · simp
  rw [comp_μ, h]
  rfl

/-- The inverse product comparison on first components splits the unit in the second. -/
theorem inclLeft_comp_δ (X Y : C) : δ (inclLeft C D ⋙ P) X Y =
    P.map (𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙_ D)).inv) ≫ δ P (X, 𝟙_ D) (Y, 𝟙_ D) := by
  refine ((Functor.Monoidal.μIso (inclLeft C D ⋙ P) X Y).cancel_iso_hom_left _ _).1 ?_
  refine (Functor.Monoidal.μ_δ (inclLeft C D ⋙ P) X Y).trans ?_
  change 𝟙 _ = μ (inclLeft C D ⋙ P) X Y ≫ _
  rw [inclLeft_comp_μ]
  refine Eq.symm ((Category.assoc _ _ _).trans
    (Eq.trans (congrArg (_ ≫ ·) ?_) (Functor.Monoidal.μ_δ P (X, 𝟙_ D) (Y, 𝟙_ D))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (P.map_comp _ _).symm.trans (Eq.trans (congrArg P.map ?_) (P.map_id _))
  ext <;> simp

end Canon
