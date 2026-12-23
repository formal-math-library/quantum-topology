/-
Trifunctors on classes of 1-morphisms.
-/
import Canon.Lemmas.StatementNotions.HomotopyOneCategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexReading
import Canon.Lemmas.StatementNotions.Tricategory.HomotopyTwoCategory
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction

/-!
# Trifunctors on classes of 1-morphisms

A trifunctor from a simplicial diagram of bicategories to a tricategory is a reading of the classes
of 1-morphisms of the diagram in the homotopy 2-category of the tricategory.

## Main definitions

* `StatementNotions.Trifunctor.classes F`: this reading, for a trifunctor `F`.
-/

universe w v u w' v' u' u₀ uO

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie
open AlgebraicTricategory hiding pasteNat idNat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
open CobordismLurie.IsSegalDiagram

namespace StatementNotions.Trifunctor

open HomotopyOneCategory

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {a b c : 𝒯.Obj}

/-- Equal transformations have equal classes of components. -/
theorem homMk_app_heq {A B : Type*} [Bicategory A] [Bicategory B] {F F' G G' : A ⥤ᵖ B}
    (hF : F = F') (hG : G = G') {η : F ⟶ G} {η' : F' ⟶ G'} (h : η ≍ η') (X : A) :
    homMk (η.app X) ≍ homMk (η'.app X) := by
  subst hF hG h
  rfl

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} (F : Trifunctor D 𝒯)

/-- The classes of the values of a trifunctor. -/
def classes : SimplexReading (D ⋙ HomotopyOneCategory.functor) (TricategoryClasses 𝒯) where
  obj a := ⟨F.obj a⟩
  edge s _ _ ij := HomotopyOneCategory.map (F.hom s ij)
  edge_restrict s _ θ _ _ ij := (HomotopyOneCategory.map_comp_map _ _).trans
    (congrArg HomotopyOneCategory.map (F.hom_restrict s θ ij))
  glue s _ _ _ ij jk T := component (F.χ s ij jk) T.as
  glue_natural s _ _ _ ij jk _ _ := Quotient.ind fun g =>
    (congrArg (· ≫ _) ((pairMap_comp ..).symm.trans
      (congrArg₂ (pairMap _) (Category.comp_id _) (Category.id_comp _)))).trans
        (Quotient.sound ⟨(F.χ s ij jk).hom.naturality g⟩)
  glue_restrict s _ θ _ _ _ ij jk T := homMk_app_heq
    (tensor_restrict F.hom_restrict s θ ij jk)
    (F.hom_restrict s θ _) (F.χ_hom_restrict s θ ij jk) T.as
  unit s i T := component (F.ι s i) T.as
  unit_natural s i _ _ := Quotient.ind fun g => Quotient.sound
    ⟨((F.ι s i).hom.naturality g).symm ≪≫ whiskerRightIso ((𝒯.id _).mapId pt) _ ≪≫ λ_ _⟩
  unit_restrict s _ θ i T := homMk_app_heq (comp_identity ..) (F.hom_restrict s θ _)
    (F.ι_hom_restrict s θ i) T.as
  assoc s _ _ _ _ ij jk kl T := Quotient.sound ⟨(F.ω s ij jk kl T.as).symm⟩
  left s _ _ ij T := Quotient.sound ⟨F.γ s ij T.as⟩
  right s _ _ ij T := Quotient.sound ⟨F.δ s ij T.as⟩

end StatementNotions.Trifunctor
