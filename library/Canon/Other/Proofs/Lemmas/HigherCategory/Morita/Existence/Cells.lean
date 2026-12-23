import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily
import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# The cells of the space of composite algebras

A family of algebras is a cell of the space of composite algebras once all its restrictions, pushed
forward along the maps of the parameter, are composite. So if composite families stay composite
then the cells are exactly the composite families and the objects are exactly the algebras.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

variable {J : Type} [SmallCategory J] (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) {j : J}
  {v : MultiSimplex (n + 1)}

/-- A family with all pushed forward restrictions composite is a vertex of the space. -/
theorem BimoduleFamily.isMoritaFamily (B : BimoduleFamily (F.obj j) v)
    (hB : ∀ ⦃j' : J⦄ (f : j ⟶ j') ⦃v' : MultiSimplex (n + 1)⦄ (g : v' ⟶ v) i r,
      IsCompositeAlgebra ((B.toSection.transport (F.map f) g (𝟙 _)).atVertex i r)) :
    IsMoritaFamily F B.toSection := by
  refine ⟨fun i r ↦ ?_, fun e ↦ ?_, hB⟩
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact B.isAlgebra i
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    have he : e = (moritaDomain v ⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (a, b, SSet.stdSimplex.obj₀Equiv.symm 0) :=
      Prod.ext ha (Prod.ext hb (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))))
    rw [he]
    exact B.toSection.isEquivalenceEdge_app_degenerate _

/-- If composite families stay composite, these are exactly the families of cells. -/
theorem BimoduleFamily.isRelativeTensorComposite_iff_exists_ofCell
    (h : ∀ B : BimoduleFamily (F.obj j) v, B.IsRelativeTensorComposite →
      ∀ ⦃j' : J⦄ (f : j ⟶ j') ⦃v' : MultiSimplex (n + 1)⦄ (g : v' ⟶ v) i r,
        IsCompositeAlgebra ((B.toSection.transport (F.map f) g (𝟙 _)).atVertex i r))
    (B : BimoduleFamily (F.obj j) v) :
    B.IsRelativeTensorComposite ↔
      ∃ x : ((moritaSpace F).obj (j, op v)) _⦋0⦌, BimoduleFamily.ofCell x = B := by
  refine ⟨fun hB ↦ ⟨⟨B.toSection, B.isMoritaFamily F (h B hB)⟩, rfl⟩, ?_⟩
  rintro ⟨x, rfl⟩ i
  have hx := x.2.2.2 (𝟙 j) (𝟙 v) i 0
  rw [CategoryTheory.Functor.map_id, NerveSection.transport_id] at hx
  exact hx

/-- A cell is determined by its family. -/
theorem BimoduleFamily.ofCell_injective : Function.Injective
    (BimoduleFamily.ofCell : ((moritaSpace F).obj (j, op v)) _⦋0⦌ →
      BimoduleFamily (F.obj j) v) :=
  fun _ _ h ↦ Subtype.ext (congrArg BimoduleFamily.toSection h)

end Canon
