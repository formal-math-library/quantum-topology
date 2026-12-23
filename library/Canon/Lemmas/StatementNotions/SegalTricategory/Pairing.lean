/-
Homomorphisms and transformations to a product of bicategories.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.StatementNotions.SegalTricategory.Strings

/-!
# Homomorphisms to a product of bicategories

* `StatementNotions.SegalTricategory.pairing_comp_prodMap`,
  `StatementNotions.SegalTricategory.pairing_comp_prodAssoc`: a homomorphism to a product, followed by
  a product of homomorphisms or by the associativity of products.
* `CategoryTheory.Pseudofunctor.StrongTrans.prod`: the product of two transformations.
* `CategoryTheory.Pseudofunctor.StrongTrans.ofEq`: a transformation moves to an equal homomorphism
  without a change of components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- A pair of transformations as a transformation on a product. -/
def prod {F F' : A ⥤ᵖ C} {G G' : B ⥤ᵖ E} (θ : F ⟶ F') (ψ : G ⟶ G') : F.prod G ⟶ F'.prod G' where
  app X := θ.app X.1 ×ₘ ψ.app X.2
  naturality f := Iso.prod (θ.naturality f.1) (ψ.naturality f.2)
  naturality_naturality η :=
    Prod.ext (θ.naturality_naturality η.1) (ψ.naturality_naturality η.2)
  naturality_id X := Prod.ext (θ.naturality_id X.1) (ψ.naturality_id X.2)
  naturality_comp f g := Prod.ext (θ.naturality_comp f.1 g.1) (ψ.naturality_comp f.2 g.2)

/-- A transformation given by the components of one out of an equal homomorphism. -/
def ofEq {F F' G : A ⥤ᵖ B} (h : F = F') (θ : F' ⟶ G) (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : A} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) (h₁ : app ≍ θ.app)
    (h₂ : @nat ≍ @θ.naturality) : F ⟶ G where
  app := app
  naturality := nat
  naturality_naturality := by
    subst h
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_naturality
  naturality_id := by
    subst h
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_id
  naturality_comp := by
    subst h
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_comp

end CategoryTheory.Pseudofunctor.StrongTrans

namespace StatementNotions.SegalTricategory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {B' : Type u₄} [Bicategory.{w₄, v₄} B']
  {C' : Type u₅} [Bicategory.{w₅, v₅} C']

theorem pairing_mapId (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (x : A) :
    (pairing F G).mapId x = Iso.prod (F.mapId x) (G.mapId x) :=
  Iso.ext ((congrArg (· ≫ _) ((F.prod G).map₂_id _)).trans (Category.id_comp _))

theorem pairing_mapComp (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    (pairing F G).mapComp f g = Iso.prod (F.mapComp f g) (G.mapComp f g) :=
  Iso.ext ((congrArg (· ≫ _) ((F.prod G).map₂_id _)).trans (Category.id_comp _))

theorem pairing_comp_prodMap (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (H : B ⥤ᵖ B') (K : C ⥤ᵖ C') :
    (pairing F G).comp (prodMap H K) = pairing (F.comp H) (G.comp K) :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq <| (congrArg (fun e => (prodMap H K).map₂Iso e ≪≫ _)
      (pairing_mapId F G x)).trans (pairing_mapId (F.comp H) (G.comp K) x).symm)
    fun f g => heq_of_eq <| (congrArg (fun e => (prodMap H K).map₂Iso e ≪≫ _)
      (pairing_mapComp F G f g)).trans (pairing_mapComp (F.comp H) (G.comp K) f g).symm

theorem pairing_comp_prodAssoc (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (H : A ⥤ᵖ B') :
    (pairing (pairing F G) H).comp (prodAssoc B C B') = pairing F (pairing G H) :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq <| (congrArg (fun e => (prodAssoc B C B').map₂Iso e ≪≫ _)
      ((pairing_mapId (pairing F G) H x).trans
        (congrArg (Iso.prod · _) (pairing_mapId F G x)))).trans <|
      (Iso.ext (Category.comp_id _)).trans ((pairing_mapId F (pairing G H) x).trans
        (congrArg (Iso.prod _) (pairing_mapId G H x))).symm)
    fun f g => heq_of_eq <| (congrArg (fun e => (prodAssoc B C B').map₂Iso e ≪≫ _)
      ((pairing_mapComp (pairing F G) H f g).trans
        (congrArg (Iso.prod · _) (pairing_mapComp F G f g)))).trans <|
      (Iso.ext (Category.comp_id _)).trans ((pairing_mapComp F (pairing G H) f g).trans
        (congrArg (Iso.prod _) (pairing_mapComp G H f g))).symm

/-- The composite of two equivalences is an equivalence. -/
theorem isEquivalence_compHom {O : Type u₁} {H : O → O → Type u₂}
    [∀ a b, Bicategory.{w₂, v₂} (H a b)] (comp : ∀ a b c : O, H a b × H b c ⥤ᵖ H a c) {a b c : O}
    {f f' : H a b} {g g' : H b c} {x : f ⟶ f'} {y : g ⟶ g'} (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y) : Bicategory.IsEquivalence (compHom comp x y) := by
  obtain ⟨x', ⟨u⟩, ⟨c⟩⟩ := hx
  obtain ⟨y', ⟨u'⟩, ⟨c'⟩⟩ := hy
  exact SymBicatGeneral.isEquivalence_pseudofunctor_map _
    ⟨x' ×ₘ y', ⟨.prod u u'⟩, ⟨.prod c c'⟩⟩

end StatementNotions.SegalTricategory
