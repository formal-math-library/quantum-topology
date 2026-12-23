/-
Adjoint equivalences out of a pseudofunctor of two variables at a fixed object, as ones through the
terminal bicategory.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.Bicategory.CopyPseudofunctor

/-!
# A fixed object as a constant pseudofunctor

In a tricategory the identity of an object is a pseudofunctor out of the terminal bicategory. When
it is the constant pseudofunctor at an object `x`, the pseudofunctors `y ↦ T (x, y)` and
`y ↦ T (y, x)` agree with their composites through the terminal bicategory, and so do the adjoint
equivalences out of them.

* `StatementNotions.constantLeft`, `StatementNotions.constantRight`: an adjoint equivalence out of
  `y ↦ T (x, y)`, or out of `y ↦ T (y, x)`, as one out of the composite through the terminal
  bicategory, with the same components.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

section Left

variable (T : A × B ⥤ᵖ C) (x : A)

/-- The pseudofunctor `y ↦ T (x, y)`, as the composite of `y ↦ (pt, y)`, of the product of the
constant pseudofunctor at `x` with the identity, and of `T`. -/
abbrev throughLeft : B ⥤ᵖ C :=
  (Bicategory.Prod.sectR pt B).toPseudofunctor.comp
    ((prodMap (Pseudofunctor.constPt x) (Pseudofunctor.id B)).comp T)

/-- The unit constraint of `throughLeft T x` is that of `y ↦ T (x, y)`. -/
theorem throughLeft_mapId (y : B) :
    (throughLeft T x).mapId y = ((Bicategory.Prod.sectR x B).toPseudofunctor.comp T).mapId y := by
  ext
  refine (?_ : _ = (T.mapId (x, y)).hom).trans (?_ : (T.mapId (x, y)).hom = _)
  · show T.map₂ (𝟙 (𝟙 (x, y))) ≫ T.map₂ (𝟙 (𝟙 (x, y))) ≫ (T.mapId (x, y)).hom =
      (T.mapId (x, y)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]
  · show _ = T.map₂ (𝟙 (𝟙 (x, y))) ≫ (T.mapId (x, y)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The composition constraint of `throughLeft T x` is that of `y ↦ T (x, y)`. -/
theorem throughLeft_mapComp {y y' y'' : B} (f : y ⟶ y') (g : y' ⟶ y'') :
    (throughLeft T x).mapComp f g =
      ((Bicategory.Prod.sectR x B).toPseudofunctor.comp T).mapComp f g := by
  ext
  refine Eq.trans (b := T.map₂ (𝟙 ((Bicategory.Prod.sectR x B).map (f ≫ g))) ≫
    (((Bicategory.Prod.sectR x B).toPseudofunctor.comp T).mapComp f g).hom) rfl ?_
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

variable {T x}

/-- An adjoint equivalence out of `y ↦ T (x, y)`, as one out of `throughLeft T x`: its components
are the same cells. -/
def constantLeft {G : B ⥤ᵖ C}
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectR x B).toPseudofunctor.comp T) G) :
    Bicategory.Equivalence (throughLeft T x) G :=
  Pseudofunctor.copyEquivalence (F := (Bicategory.Prod.sectR x B).toPseudofunctor.comp T)
    (mapId' := (throughLeft T x).mapId) (mapComp' := (throughLeft T x).mapComp)
    (throughLeft_mapId T x) (throughLeft_mapComp T x) e

end Left

section Right

variable (T : B × A ⥤ᵖ C) (x : A)

/-- The pseudofunctor `y ↦ T (y, x)`, as the composite of `y ↦ (y, pt)`, of the product of the
identity with the constant pseudofunctor at `x`, and of `T`. -/
abbrev throughRight : B ⥤ᵖ C :=
  (Bicategory.Prod.sectL B pt).toPseudofunctor.comp
    ((prodMap (Pseudofunctor.id B) (Pseudofunctor.constPt x)).comp T)

/-- The unit constraint of `throughRight T x` is that of `y ↦ T (y, x)`. -/
theorem throughRight_mapId (y : B) :
    (throughRight T x).mapId y = ((Bicategory.Prod.sectL B x).toPseudofunctor.comp T).mapId y := by
  ext
  refine (?_ : _ = (T.mapId (y, x)).hom).trans (?_ : (T.mapId (y, x)).hom = _)
  · show T.map₂ (𝟙 (𝟙 (y, x))) ≫ T.map₂ (𝟙 (𝟙 (y, x))) ≫ (T.mapId (y, x)).hom =
      (T.mapId (y, x)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]
  · show _ = T.map₂ (𝟙 (𝟙 (y, x))) ≫ (T.mapId (y, x)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The composition constraint of `throughRight T x` is that of `y ↦ T (y, x)`. -/
theorem throughRight_mapComp {y y' y'' : B} (f : y ⟶ y') (g : y' ⟶ y'') :
    (throughRight T x).mapComp f g =
      ((Bicategory.Prod.sectL B x).toPseudofunctor.comp T).mapComp f g := by
  ext
  have e : (ρ_ (𝟙 x)).inv = (λ_ (𝟙 x)).inv := unitors_inv_equal.symm
  refine Eq.trans (b := T.map₂ (𝟙 ((Bicategory.Prod.sectL B x).map (f ≫ g))) ≫
    T.map₂ (𝟙 (f ≫ g) ×ₘ (ρ_ (𝟙 x)).inv) ≫ (T.mapComp (f ×ₘ 𝟙 x) (g ×ₘ 𝟙 x)).hom) rfl ?_
  rw [PrelaxFunctor.map₂_id, e]
  exact Category.id_comp _

variable {T x}

/-- An adjoint equivalence out of `y ↦ T (y, x)`, as one out of `throughRight T x`: its components
are the same cells. -/
def constantRight {G : B ⥤ᵖ C}
    (e : Bicategory.Equivalence ((Bicategory.Prod.sectL B x).toPseudofunctor.comp T) G) :
    Bicategory.Equivalence (throughRight T x) G :=
  Pseudofunctor.copyEquivalence (F := (Bicategory.Prod.sectL B x).toPseudofunctor.comp T)
    (mapId' := (throughRight T x).mapId) (mapComp' := (throughRight T x).mapComp)
    (throughRight_mapId T x) (throughRight_mapComp T x) e

end Right

end StatementNotions
