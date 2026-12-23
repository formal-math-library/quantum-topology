import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectImage

/-!
# Direct images of the constant sheaf with its Frobenius map
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

/-- Maps from the values of endofunctors are compatible with an isomorphism from an object to the
value of a functor, followed by the image of an isomorphism. -/
theorem comp_trans_mapIso {C D : Type*} [Category* C] [Category* D] {Φ : D ⥤ D} {Ψ : C ⥤ C}
    {F : C ⥤ D} (β : F ⋙ Φ ⟶ Ψ ⋙ F) {E E' : C} {Z : D} {σ : Φ.obj Z ⟶ Z} {s : Ψ.obj E ⟶ E}
    {s' : Ψ.obj E' ⟶ E'} {c : Z ≅ F.obj E} {e : E ≅ E'}
    (hc : σ ≫ c.hom = Φ.map c.hom ≫ β.app E ≫ F.map s) (he : s ≫ e.hom = Ψ.map e.hom ≫ s') :
    σ ≫ (c ≪≫ F.mapIso e).hom = Φ.map (c ≪≫ F.mapIso e).hom ≫ β.app E' ≫ F.map s' := by
  have h₁ := β.naturality e.hom
  have h₂ := congrArg F.map he
  rw [F.map_comp, F.map_comp] at h₂
  dsimp at h₁ ⊢
  rw [reassoc_of% hc, h₂, Φ.map_comp, Category.assoc, reassoc_of% h₁]

variable {X Y : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y} (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ)

/-- Without its Frobenius map, the direct image of the constant sheaf is the direct image of the
constant sheaf, and the Frobenius map is the map that the square of `f` and the maps induces. -/
theorem exists_forgetPlus_directImage_constant_iso :
    ∃ c : (forgetPlus ψ).obj ((directImage f h).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))) ≅
          (directImagePlus ℂ f).obj (constantPlus ℂ X),
      (inversePlus ψ).app _ ≫ c.hom = (inverseImagePlus ℂ ψ).map c.hom ≫ pullDirect ℂ h.symm := by
  obtain ⟨c, hc⟩ := exists_forgetPlus_directImage_iso f h
  obtain ⟨e, he⟩ := exists_forgetPlus_constant_iso φ
  exact ⟨_, comp_trans_mapIso (baseChange ℂ h.symm) (c := c.app _) (hc _) he⟩

end WebsterWilliamson.FrobeniusSheaf
