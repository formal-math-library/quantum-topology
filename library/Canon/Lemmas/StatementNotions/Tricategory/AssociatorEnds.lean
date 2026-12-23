/-
The constraints of a threefold composite in a tricategory.
-/
import Canon.CategoryTheory.Tricategory.Algebraic

/-!
# Threefold composites in a tricategory

The composite of three 1-morphisms of a tricategory with brackets on the right is a composite of
pseudofunctors, one of which only moves brackets. Its constraints are those of composition alone.

## Main results

* `StatementNotions.assocTarget_mapId`, `StatementNotions.assocTarget_mapComp`.
-/

universe w v u u₀

open CategoryTheory Bicategory AlgebraicTricategory
open scoped CategoryTheory.Prod

namespace StatementNotions

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) {a b c d : Obj}

/-- The unit constraint of a threefold composite with brackets on the right. -/
theorem assocTarget_mapId (A : Hom a b) (B : Hom b c) (D : Hom c d) :
    ((assocTarget comp a b c d).mapId ((A, B), D)).hom =
      (comp a b d).map₂ (𝟙 (𝟙 A) ×ₘ ((comp b c d).mapId (B, D)).hom) ≫
        ((comp a b d).mapId (A, compObj comp B D)).hom :=
  (congrArg (· ≫ _) (((prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp
    (comp a b d)).map₂_id (𝟙 (A, B, D)))).trans (Category.id_comp _)

variable {A A' A'' : Hom a b} {B B' B'' : Hom b c} {D D' D'' : Hom c d}

/-- The composition constraint of a threefold composite with brackets on the right. -/
theorem assocTarget_mapComp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'')
    (h : D ⟶ D') (h' : D' ⟶ D'') :
    ((assocTarget comp a b c d).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).hom =
      (comp a b d).map₂ (𝟙 (f ≫ f') ×ₘ ((comp b c d).mapComp (g ×ₘ h) (g' ×ₘ h')).hom) ≫
        ((comp a b d).mapComp (f ×ₘ compHom comp g h) (f' ×ₘ compHom comp g' h')).hom :=
  (congrArg (· ≫ _) (((prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp
    (comp a b d)).map₂_id ((f ≫ f') ×ₘ ((g ≫ g') ×ₘ (h ≫ h'))))).trans (Category.id_comp _)

end StatementNotions
