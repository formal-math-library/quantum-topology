/-
The components of the unitors of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionArrows
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Unitors

/-!
# The components of the unitors

The unitor of a 0-cell gives a 1-morphism by an isomorphism of 1-cells from an identity, and all the
1-morphisms that it gives are isomorphic. The components of the unitors of the homotopy 2-category
are these 1-morphisms.
-/

universe u v

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}}

/-- All the 1-morphisms that an isomorphism of 0-cells gives are isomorphic. -/
theorem Arrow.nonempty_iso {a b : HomotopyTwoCategory C} {φ : a.cell ⟶ b.cell} {H K : a ⟶ b}
    (p : Arrow φ H) (q : Arrow φ K) : Nonempty (H ≅ K) := by
  have h {L : a ⟶ b} (r : Arrow φ L) : Nonempty (companionHom φ ≅ L) :=
    ⟨(λ_ _).symm ≪≫ companionSquare r.isOver ≪≫ whiskerRightIso (companionId a) L ≪≫ λ_ L⟩
  exact (h p).elim fun i => (h q).elim fun j => ⟨i.symm ≪≫ j⟩

/-- **The components of the left unitor** are, up to isomorphism, the 1-morphisms that the left
unitors of 0-cells give. -/
theorem nonempty_leftUnitor_iso_iff {X : HomotopyTwoCategory C}
    {H : (tensor C).obj (tensorUnit C, X) ⟶ X} :
    Nonempty ((HomotopyTwoCategory.leftUnitor C).hom.app X ≅ H) ↔
      ∃ K, Nonempty (Arrow (MonoidalCategory.leftUnitor X.cell).hom K) ∧ Nonempty (K ≅ H) :=
  ⟨fun h => ⟨_, ⟨.companion _⟩, h⟩,
    fun ⟨_, ⟨p⟩, ⟨i⟩⟩ => (p.nonempty_iso (.companion _)).map fun j => j.symm ≪≫ i⟩

/-- **The components of the right unitor** are, up to isomorphism, the 1-morphisms that the right
unitors of 0-cells give. -/
theorem nonempty_rightUnitor_iso_iff {X : HomotopyTwoCategory C}
    {H : (tensor C).obj (X, tensorUnit C) ⟶ X} :
    Nonempty ((HomotopyTwoCategory.rightUnitor C).hom.app X ≅ H) ↔
      ∃ K, Nonempty (Arrow (MonoidalCategory.rightUnitor X.cell).hom K) ∧ Nonempty (K ≅ H) :=
  ⟨fun h => ⟨_, ⟨.companion _⟩, h⟩,
    fun ⟨_, ⟨p⟩, ⟨i⟩⟩ => (p.nonempty_iso (.companion _)).map fun j => j.symm ≪≫ i⟩

end StatementNotions.HomotopyTwoCategory
