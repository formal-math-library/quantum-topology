/-
Composition in a dicategory object, with the right one of two 2-morphisms first.
-/
import Canon.StatementNotions.Dicategory.Composition

/-!
# The order of two 2-morphisms side by side

In the tricategory of a dicategory object two 2-morphisms side by side are composed by
`StatementNotions.HomBicategory.composition` with the left one first.  With the right one first the
composite is isomorphic, naturally in both.

## Main results

* `StatementNotions.HomBicategory.exists_composition_map_iso`.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- **The order of two 2-morphisms side by side does not matter**: the composite with the left one
first is isomorphic to that with the right one first, naturally in both. -/
theorem exists_composition_map_iso (a b c : ZeroCell C) :
    ∃ σ : ∀ {X Y : HomBicategory C a b × HomBicategory C b c} (f : X ⟶ Y),
        (composition C a b c).map f ≅ whiskerL X.1 f.2 ≫ whiskerR f.1 Y.2,
      ∀ {X Y : HomBicategory C a b × HomBicategory C b c} {f g : X ⟶ Y} (η : f ⟶ g),
        (composition C a b c).map₂ η ≫ (σ g).hom =
          (σ f).hom ≫ whiskerL X.1 f.2 ◁ whiskerRMap η.1 Y.2 ≫
            whiskerLMap X.1 η.2 ▷ whiskerR g.1 Y.2 := by
  refine ⟨fun f => switch f.1 f.2, fun {X Y f g} η => ?_⟩
  have h : (whiskerRMap η.1 X.2 ▷ whiskerL Y.1 f.2 ≫ whiskerR g.1 X.2 ◁ whiskerLMap Y.1 η.2) ≫
      (switch g.1 g.2).hom = (switch f.1 f.2).hom ≫ whiskerL X.1 f.2 ◁ whiskerRMap η.1 Y.2 ≫
        whiskerLMap X.1 η.2 ▷ whiskerR g.1 Y.2 := by
    rw [Category.assoc, switch_naturality_right, ← Category.assoc, switch_naturality_left,
      Category.assoc]
  exact h

end StatementNotions.HomBicategory
