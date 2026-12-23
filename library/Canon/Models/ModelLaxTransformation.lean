import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Order.Fin.Basic

universe v u w

open CategoryTheory Bicategory

namespace LaxTransformationModel

/-- The constant pseudofunctor with value the category `X`, from the locally discrete bicategory
on the category `I` to the bicategory `Cat` of categories: every 1-morphism goes to the identity
functor of `X`. -/
abbrev constCat (I : Type w) [Category.{w} I] (X : Type u) [Category.{v} X] :
    LocallyDiscrete I ⥤ᵖ Cat.{v, u} :=
  ((Functor.const I).obj (Cat.of X)).toPseudofunctor'

/-- The lax transformation from the constant pseudofunctor with value `X` to itself given by a
functor `Φ` from `I` to the category of endofunctors of `X`: its component at `i` is `Φ i`, and
its naturality 2-cell at `f : i ⟶ j` is `Φ f : Φ i ⟶ Φ j` (the functors `K_X f` are identities).
The unit axiom is `Φ (𝟙 i) = 𝟙`, the composition axiom is `Φ (f ≫ g) = Φ f ≫ Φ g`. -/
def ofFunctorToEnd {I : Type w} [Category.{w} I] {X : Type u} [Category.{v} X]
    (Φ : I ⥤ (X ⥤ X)) : Lax.LaxTrans (constCat I X).toLax (constCat I X).toLax where
  app a := (Φ.obj a.as).toCatHom
  naturality f := Cat.Hom₂.ofNatTrans (Φ.map f.as)
  naturality_naturality {a b f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain ⟨f⟩ := f
    apply Cat.Hom₂.ext
    ext x
    change X at x
    change (Φ.map f).app x ≫ (Φ.obj b.as).map (𝟙 x) = 𝟙 _ ≫ (Φ.map f).app x
    simp
  naturality_id a := by
    obtain ⟨a⟩ := a
    apply Cat.Hom₂.ext
    ext x
    change X at x
    change 𝟙 _ ≫ (Φ.map (𝟙 a)).app x = 𝟙 _ ≫ 𝟙 _ ≫ (Φ.obj a).map (𝟙 x)
    simp
  naturality_comp {a b c} f g := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    apply Cat.Hom₂.ext
    ext x
    change X at x
    change 𝟙 _ ≫ (Φ.map (f ≫ g)).app x =
      𝟙 _ ≫ (Φ.map f).app x ≫ 𝟙 _ ≫ (Φ.map g).app x ≫ 𝟙 _ ≫ (Φ.obj c.as).map (𝟙 x)
    simp

/-- The 1-morphism `0 ≤ 1` of the locally discrete bicategory on the poset `Fin 2`. -/
abbrev zeroLeOne : (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩ :=
  (homOfLE (Fin.zero_le 1)).toLoc

/-- The natural transformation from the identity functor of `Type` to the constant functor with
value the one-point type: every map sends all elements to the point. -/
def toPoint : 𝟭 (Type) ⟶ (Functor.const (Type)).obj PUnit where
  app _ := TypeCat.ofHom fun _ => PUnit.unit

/-- The lax transformation from the constant pseudofunctor with value `Type` (on the locally
discrete bicategory of the poset `Fin 2`) to itself, given by the functor `Fin 2 ⥤ (Type ⥤ Type)`
that picks `toPoint`: its component at `0` is the identity functor of `Type`, at `1` the
constant functor at the point, and its naturality 2-cell at `0 ≤ 1` is `toPoint`. -/
def pointLax : Lax.LaxTrans (constCat (Fin 2) (Type)).toLax (constCat (Fin 2) (Type)).toLax :=
  ofFunctorToEnd (ComposableArrows.mk₁ toPoint)

/-- The naturality 2-cell of `pointLax` at `0 ≤ 1` is not invertible: an inverse would make its
component at `Bool`, the map from `Bool` to the point, a bijection. -/
theorem not_isIso_pointLax_naturality : ¬ IsIso (pointLax.naturality zeroLeOne) := by
  intro h
  let e : Bool ≅ PUnit.{1} :=
    (Cat.Hom.toNatIso (asIso (pointLax.naturality zeroLeOne))).app Bool
  have htf : true = false := e.toEquiv.injective (Subsingleton.elim _ _)
  exact Bool.noConfusion htf

/-- The poset `Fin 2 = {0 < 1}` as an object of the bicategory `Cat` of categories. -/
abbrev P : Cat.{0, 0} := Cat.of (Fin 2)

/-- The constant pseudofunctor with value `P`, from the locally discrete bicategory on the poset
`Fin 2` to `Cat`: every 1-morphism goes to the identity functor of `P`. -/
abbrev constP : LocallyDiscrete (Fin 2) ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Fin 2)).obj P).toPseudofunctor'

/-- The lax transformation `σ` from the constant pseudofunctor `constP` to itself: its component
at `i` is the constant functor `P ⥤ P` with value `i`, and its naturality 2-cell at `i ≤ j` is the
natural transformation from the constant functor at `i` to the constant functor at `j` whose
components are the arrow `i ≤ j`. The unit and composition equations hold because the
2-cells between functors into the poset `P` are unique when they exist. -/
def sigma : Lax.LaxTrans constP.toLax constP.toLax where
  app a := ((Functor.const (Fin 2)).obj a.as).toCatHom
  naturality {a b} f := Cat.Hom₂.ofNatTrans
    { app := fun _ => f.as
      naturality := fun _ _ _ => rfl }
  naturality_naturality _ := by
    apply Cat.Hom₂.ext
    ext
    rfl
  naturality_id _ := by
    apply Cat.Hom₂.ext
    ext
    rfl
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext
    ext
    rfl

/-- The components of `σ` at the two objects `0` and `1` are different functors: the first sends
every object of `P` to `0`, the second to `1`. -/
theorem sigma_app_ne : sigma.app ⟨0⟩ ≠ sigma.app ⟨1⟩ := by
  intro h
  have h0 : (0 : Fin 2) = 1 := congrArg (fun F : P ⟶ P => F.toFunctor.obj (0 : Fin 2)) h
  exact absurd h0 (by decide)

/-- The naturality 2-cell of `σ` at the 1-morphism `0 ≤ 1` is not invertible: an inverse would
give an arrow `1 ⟶ 0` in the poset `Fin 2`, that is `1 ≤ 0`. -/
theorem not_isIso_sigma_naturality : ¬ IsIso (sigma.naturality zeroLeOne) := by
  intro h
  have e : (1 : Fin 2) ⟶ 0 :=
    (inv (sigma.naturality zeroLeOne)).toNatTrans.app (by exact (0 : Fin 2))
  exact absurd (leOfHom e) (by decide)

end LaxTransformationModel
