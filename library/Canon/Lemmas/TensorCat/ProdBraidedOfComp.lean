/-
Functors of two variables whose composite with a faithful braided functor is braided.
-/
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Braidedness for the product braiding is detected by a faithful braided functor

Let `T : C × D ⥤ E` be a monoidal functor of two variables between braided categories and
`G : E ⥤ E'` a faithful braided functor.  If the composite `T ⋙ G` is isomorphic, as a
monoidal functor, to a functor that is braided for the product braiding of `C × D`, then `T`
is braided for the product braiding (`TensorCat.IsProdBraided.of_iso_comp`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E'] [BraidedCategory E']

/-- A monoidal functor `T` of two variables is braided for the product braiding as soon as its
composite with a faithful braided functor `G` is: here the composite is given up to an
isomorphism of monoidal functors. -/
theorem IsProdBraided.of_iso_comp {T : C × D ⥤ E} [T.Monoidal] {G : E ⥤ E'} [G.Braided]
    [G.Faithful] {F : C × D ⥤ E'} [F.Monoidal] (e : T ⋙ G ≅ F) [NatTrans.IsMonoidal e.hom]
    (hF : IsProdBraided F) : IsProdBraided T := by
  intro X X' Y Y'
  apply G.map_injective
  rw [← cancel_epi (μ G (T.obj (X, Y)) (T.obj (X', Y'))),
    ← cancel_mono (e.hom.app ((X', Y') ⊗ (X, Y)))]
  have hnat : G.map (T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)) ≫
      e.hom.app ((X', Y') ⊗ (X, Y)) =
        e.hom.app ((X, Y) ⊗ (X', Y')) ≫ F.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom) :=
    e.hom.naturality (Prod.mkHom (β_ X X').hom (β_ Y Y').hom :
      ((X, Y) ⊗ (X', Y') : C × D) ⟶ (X', Y') ⊗ (X, Y))
  have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) (X, Y) (X', Y')
  have ht' := NatTrans.IsMonoidal.tensor (τ := e.hom) (X', Y') (X, Y)
  have hb := Functor.Braided.braided (F := G) (T.obj (X, Y)) (T.obj (X', Y'))
  have hF' := hF X X' Y Y'
  rw [comp_μ] at ht ht'
  calc (μ G (T.obj (X, Y)) (T.obj (X', Y')) ≫ G.map (μ T (X, Y) (X', Y') ≫
          T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom))) ≫ e.hom.app ((X', Y') ⊗ (X, Y))
      = (μ G (T.obj (X, Y)) (T.obj (X', Y')) ≫ G.map (μ T (X, Y) (X', Y'))) ≫
          G.map (T.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)) ≫
            e.hom.app ((X', Y') ⊗ (X, Y)) := by
        rw [G.map_comp, Category.assoc, Category.assoc, Category.assoc]
    _ = (e.hom.app (X, Y) ⊗ₘ e.hom.app (X', Y')) ≫
          (β_ (F.obj (X, Y)) (F.obj (X', Y'))).hom ≫ μ F (X', Y') (X, Y) := by
        rw [hnat, ← Category.assoc, ht, Category.assoc, hF']
    _ = (β_ (G.obj (T.obj (X, Y))) (G.obj (T.obj (X', Y')))).hom ≫
          (μ G (T.obj (X', Y')) (T.obj (X, Y)) ≫ G.map (μ T (X', Y') (X, Y))) ≫
            e.hom.app ((X', Y') ⊗ (X, Y)) := by
        rw [ht', BraidedCategory.braiding_naturality_assoc]
        rfl
    _ = _ := by
        rw [G.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% hb]

end TensorCat
