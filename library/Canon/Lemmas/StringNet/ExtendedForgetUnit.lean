import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# A disc coloured by the unit of the Drinfeld centre may be forgotten

The unit of the Drinfeld centre of `C` is the unit object of `C` with the unitors as its
half-braiding, and the vertex of an ordinary 2-cell has the unit object as its source. So the
identity of the unit object is an invertible morphism of boundary values between an ordinary
2-cell and a disc coloured by the unit of the centre, and the string-net space of an extended
surface does not change, up to a linear equivalence, when one such disc is made an ordinary
2-cell.

## Main results

* `StringNet.isDiscHom_none_some_unit`: the identity of the unit object is a morphism of
  boundary values from an ordinary 2-cell to a disc coloured by the unit of the centre.
* `StringNet.nonempty_extendedClosed_equiv_update_none`: the string-net spaces in which one
  2-cell is a disc coloured by the unit of the centre, or an ordinary 2-cell, are linearly
  equivalent.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

/-- The identity of the unit object is a morphism of boundary values from an ordinary 2-cell
to a disc coloured by the unit of the Drinfeld centre. -/
theorem isDiscHom_none_some_unit {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    IsDiscHom (none : Option (Center C)) (some (𝟙_ (Center C))) (𝟙 (𝟙_ C)) := fun P => by
  change 𝟙 (𝟙_ C) ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv = ((λ_ P).hom ≫ (ρ_ P).inv) ≫ P ◁ 𝟙 (𝟙_ C)
  rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- A disc coloured by the unit of the Drinfeld centre may be forgotten: the string-net space
of the extended surface in which the 2-cell `f₀` is a disc coloured by the unit of the centre
is linearly equivalent to the space in which `f₀` is an ordinary 2-cell, the other 2-cells
being as given by `Y`. -/
theorem nonempty_extendedClosed_equiv_update_none [DecidableEq F] (Y : F → Option (Center C))
    (f₀ : F) :
    Nonempty ((extendedSpace k C M o base (Function.update Y f₀ (some (𝟙_ (Center C)))) ⧸
        extendedCrossRelations k C M o base (Function.update Y f₀ (some (𝟙_ (Center C))))) ≃ₗ[k]
      extendedSpace k C M o base (Function.update Y f₀ none) ⧸
        extendedCrossRelations k C M o base (Function.update Y f₀ none)) := by
  have key : ∀ f, ∃ (g : discSource (Function.update Y f₀ none f) ⟶
        discSource (Function.update Y f₀ (some (𝟙_ (Center C))) f))
      (g' : discSource (Function.update Y f₀ (some (𝟙_ (Center C))) f) ⟶
        discSource (Function.update Y f₀ none f)),
      IsDiscHom _ _ g ∧ g ≫ g' = 𝟙 _ ∧ g' ≫ g = 𝟙 _ := by
    intro f
    by_cases hf : f = f₀
    · subst hf
      rw [Function.update_self, Function.update_self]
      exact ⟨𝟙 (𝟙_ C), 𝟙 (𝟙_ C), isDiscHom_none_some_unit, Category.id_comp _,
        Category.id_comp _⟩
    · rw [Function.update_of_ne hf, Function.update_of_ne hf]
      exact ⟨𝟙 _, 𝟙 _, isDiscHom_id _, Category.id_comp _, Category.id_comp _⟩
  choose g g' hg h₁ h₂ using key
  exact ⟨extendedClosedEquiv g g' hg h₁ h₂⟩

end StringNet
