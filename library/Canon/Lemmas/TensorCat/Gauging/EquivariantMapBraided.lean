/-
Crossed braided functors give braided functors between the equivariantizations.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap

/-!
# The equivariantization of a crossed braided functor is braided

An equivariant additive monoidal functor between braided `G`-crossed categories that respects the
degrees and carries crossed braiding to crossed braiding carries the exchange of an object with
an equivariant object to the exchange of the images, so the functor between the
equivariantizations is braided.

* `TensorCat.BraidedGCrossed.map_flipIso`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
  {F : C ⥤ D} [F.Monoidal] [F.Additive]
  {e : ∀ g : G, S.action.F g ⋙ F ≅ F ⋙ S'.action.F g}
  (hγ : Equivariant.CompatibleWithγ F e)
  (hdeg : ∀ (g : G) (X : C), S.grading.component g X → S'.grading.component g (F.obj X))
  (hc : ∀ (g : G) (X : C) (hX : S.grading.component g X) (Y : C),
    F.map (S.braiding g X hX Y).hom ≫ δ F ((S.action.F g).obj Y) X ≫
        (e g).hom.app Y ▷ F.obj X =
      δ F X Y ≫ (S'.braiding g (F.obj X) (hdeg g X hX) (F.obj Y)).hom)

include hγ hc in
/-- A crossed braided functor carries the exchange of an object with an equivariant object to
the exchange of the images. -/
theorem map_flipIso (X : C) (Y : Equivariant S.action) :
    μ F X Y.obj ≫ F.map (S.flipIso X Y).hom =
      (S'.flipIso (F.obj X) (Equivariant.mapObj hγ Y)).hom ≫ μ F Y.obj X := by
  have := S'.grading.monoidalPreadditive
  have key : ∀ φ : F.obj X ⊗ F.obj Y.obj ⟶ F.obj Y.obj ⊗ F.obj X,
      (∀ (g : G) (W : C) (hW : S.grading.component g W) (j : W ⟶ X),
        F.map j ▷ F.obj Y.obj ≫ φ =
          (S'.braiding g (F.obj W) (hdeg g W hW) (F.obj Y.obj)).hom ≫
            ((e g).inv.app Y.obj ≫ F.map (Y.u g).hom) ▷ F.obj W ≫ F.obj Y.obj ◁ F.map j) →
      μ F X Y.obj ≫ F.map (S.flipIso X Y).hom = φ ≫ μ F Y.obj X := by
    intro φ hφ
    refine S.grading.map_hom_ext (F ⋙ tensorRight (F.obj Y.obj)) fun g W hW j => ?_
    change F.map j ▷ F.obj Y.obj ≫ μ F X Y.obj ≫ F.map (S.flipIso X Y).hom =
      F.map j ▷ F.obj Y.obj ≫ φ ≫ μ F Y.obj X
    have hb : (S'.braiding g (F.obj W) (hdeg g W hW) (F.obj Y.obj)).hom =
        μ F W Y.obj ≫ F.map (S.braiding g W hW Y.obj).hom ≫
          δ F ((S.action.F g).obj Y.obj) W ≫ (e g).hom.app Y.obj ▷ F.obj W := by
      rw [hc g W hW Y.obj, Functor.Monoidal.μ_δ_assoc]
    rw [μ_natural_left_assoc, ← F.map_comp, S.whiskerRight_comp_flipIso hW j Y,
      reassoc_of% hφ g W hW j, hb, μ_natural_right]
    simp only [F.map_comp, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      Functor.comp_obj]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
    simp
  exact key _ fun g W hW j =>
    S'.whiskerRight_comp_flipIso (hdeg g W hW) (F.map j) (Equivariant.mapObj hγ Y)

variable [∀ g, NatTrans.IsMonoidal (e g).hom]

end BraidedGCrossed

end TensorCat
