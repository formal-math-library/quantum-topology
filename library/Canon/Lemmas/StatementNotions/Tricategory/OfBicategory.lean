/-
Bicategories as tricategories.
-/
import Canon.CategoryTheory.Tricategory.Algebraic

/-!
# Bicategories as tricategories

* `StatementNotions.ofBicategory B`: a bicategory `B` as a tricategory in which all 3-morphisms are
  identities.

Its bicategories of morphisms are locally discrete. A pseudofunctor to such a bicategory is a
functor that takes isomorphic 1-morphisms to equal ones, and transformations of them are natural
families of morphisms.
-/

universe w v u w₁ v₁ u₁ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

section LocallyDiscrete

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] {C : Type u₂} [Category.{v₂} C]

/-- A pseudofunctor from a bicategory to a category. -/
@[simps! obj map]
def toLocallyDiscrete (obj : X → C) (map : ∀ {x y : X}, (x ⟶ y) → (obj x ⟶ obj y))
    (map₂ : ∀ {x y : X} {f g : x ⟶ y}, (f ⟶ g) → map f = map g)
    (map_id : ∀ x : X, map (𝟙 x) = 𝟙 (obj x))
    (map_comp : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) = map f ≫ map g) :
    X ⥤ᵖ LocallyDiscrete C where
  obj x := ⟨obj x⟩
  map f := ⟨map f⟩
  map₂ η := eqToHom (congrArg Discrete.mk (map₂ η))
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapId x := eqToIso (congrArg Discrete.mk (map_id x))
  mapComp f g := eqToIso (congrArg Discrete.mk (map_comp f g))
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

variable {F G : X ⥤ᵖ LocallyDiscrete C}

/-- Pseudofunctors to a category are equal if they agree on objects and on morphisms. -/
theorem ext_of_locallyDiscrete (h₀ : F.obj = G.obj)
    (h₁ : @Prefunctor.map _ _ _ _ F.toPrefunctor ≍ @Prefunctor.map _ _ _ _ G.toPrefunctor) :
    F = G := by
  rcases F with ⟨⟨⟨⟨_, _⟩, F₂⟩, _, _⟩, F₀, F₁⟩
  rcases G with ⟨⟨⟨⟨_, _⟩, G₂⟩, _, _⟩, G₀, G₁⟩
  cases h₀
  cases h₁
  obtain rfl : @F₂ = @G₂ := by
    funext
    exact Subsingleton.elim _ _
  obtain rfl : F₀ = G₀ := funext fun _ => Iso.ext (Subsingleton.elim _ _)
  obtain rfl : @F₁ = @G₁ := by
    funext
    exact Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Transformations between pseudofunctors to a category are equal if their components are. -/
theorem heq_of_app {F' G' : X ⥤ᵖ LocallyDiscrete C} (hF : F = F') (hG : G = G')
    {η : Pseudofunctor.StrongTrans F G} {θ : Pseudofunctor.StrongTrans F' G'}
    (h : η.app ≍ θ.app) : η ≍ θ := by
  subst hF
  subst hG
  rcases η with ⟨_, η₁⟩
  rcases θ with ⟨_, θ₁⟩
  cases h
  obtain rfl : @η₁ = @θ₁ := by
    funext
    exact Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Equal transformations between equal pseudofunctors have equal components. -/
theorem app_of_heq {F' G' : X ⥤ᵖ LocallyDiscrete C} (hF : F = F') (hG : G = G')
    {η : Pseudofunctor.StrongTrans F G} {θ : Pseudofunctor.StrongTrans F' G'} (h : η ≍ θ) (x : X) :
    η.app x ≍ θ.app x := by
  subst hF
  subst hG
  cases h
  rfl

/-- 2-morphisms in a category are equal if their ends are. -/
theorem iso_heq {f g : LocallyDiscrete C} {x y x' y' : f ⟶ g} (hx : x = x') (hy : y = y')
    (e : x ≅ y) (e' : x' ≅ y') : e ≍ e' := by
  subst hx
  subst hy
  exact heq_of_eq (Iso.ext (Subsingleton.elim _ _))

/-- A natural family of morphisms, as a transformation of pseudofunctors to a category. -/
@[simps app]
def transOfNatural (app : ∀ x, (F.obj x).as ⟶ (G.obj x).as)
    (h : ∀ {x y : X} (f : x ⟶ y), (F.map f).as ≫ app y = app x ≫ (G.map f).as) : F ⟶ G where
  app x := ⟨app x⟩
  naturality f := eqToIso (congrArg Discrete.mk (h f))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

instance {η θ : F ⟶ G} : Subsingleton (η ⟶ θ) :=
  ⟨fun _ _ => Pseudofunctor.StrongTrans.homCategory.ext fun _ => Subsingleton.elim _ _⟩

/-- Adjoint equivalences between pseudofunctors to a category are equal if the components of their
transformations are. -/
theorem equivalence_heq_of_app {F' G' : X ⥤ᵖ LocallyDiscrete C} (hF : F = F') (hG : G = G')
    {e : Bicategory.Equivalence F G} {e' : Bicategory.Equivalence F' G'}
    (h : e.hom.app ≍ e'.hom.app) : e ≍ e' := by
  subst hF hG
  obtain ⟨f, g, u, c, _⟩ := e
  obtain ⟨f', g', u', c', _⟩ := e'
  obtain rfl : f = f' := eq_of_heq (heq_of_app rfl rfl h)
  obtain rfl : g = g' := by
    refine eq_of_heq (heq_of_app rfl rfl (heq_of_eq (funext fun x => congrArg Discrete.mk ?_)))
    have h₁ : (g.app x).as ≫ (f.app x).as = 𝟙 _ :=
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom (c.hom.as.app x))
    have h₂ : 𝟙 _ = (f.app x).as ≫ (g'.app x).as :=
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom (u'.hom.as.app x))
    rw [← Category.comp_id (g.app x).as, h₂, ← Category.assoc, h₁, Category.id_comp]
  obtain rfl : u = u' := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : c = c' := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- A natural family of isomorphisms, as an equivalence of pseudofunctors to a category. -/
def equivalenceOfNatural (app : ∀ x, (F.obj x).as ≅ (G.obj x).as)
    (h : ∀ {x y : X} (f : x ⟶ y), (F.map f).as ≫ (app y).hom = (app x).hom ≫ (G.map f).as) :
    Bicategory.Equivalence F G where
  hom := transOfNatural (fun x => (app x).hom) h
  inv := transOfNatural (fun x => (app x).inv) fun {x y} f => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unit := Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso (congrArg Discrete.mk (app x).hom_inv_id.symm)) fun _ => Subsingleton.elim _ _
  counit := Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso (congrArg Discrete.mk (app x).inv_hom_id)) fun _ => Subsingleton.elim _ _
  left_triangle := Iso.ext (Subsingleton.elim _ _)

end LocallyDiscrete

/-- A bicategory as a tricategory in which all 3-morphisms are identities. -/
abbrev ofBicategory (B : Type u) [Bicategory.{w, v} B] : AlgebraicTricategory.{w, w, v, u} where
  Obj := B
  Hom a b := LocallyDiscrete (a ⟶ b)
  comp a b c := toLocallyDiscrete (fun X => X.1.as ≫ X.2.as)
    (fun {X Y} f => f.1.as ▷ X.2.as ≫ Y.1.as ◁ f.2.as)
    (fun η => by rw [LocallyDiscrete.eq_of_hom η.1, LocallyDiscrete.eq_of_hom η.2])
    (fun X => by simp) fun f g => by simp [whisker_exchange_assoc]
  id a := toLocallyDiscrete (fun _ => 𝟙 a) (fun _ => 𝟙 _) (fun _ => rfl) (fun _ => rfl)
    fun _ _ => (Category.comp_id _).symm
  associator a b c d := equivalenceOfNatural (fun X => α_ X.1.1.as X.1.2.as X.2.as)
    fun {X Y} f => show ((f.1.1.as ▷ _ ≫ _ ◁ f.1.2.as) ▷ X.2.as ≫ _ ◁ f.2.as) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ f.1.1.as ▷ _ ≫ Y.1.1.as ◁ (f.1.2.as ▷ _ ≫ _ ◁ f.2.as) by simp
  leftUnitor a b := equivalenceOfNatural (fun X => λ_ X.as)
    fun {X Y} f => show (𝟙 _ ▷ X.as ≫ 𝟙 a ◁ f.as) ≫ (λ_ Y.as).hom = (λ_ X.as).hom ≫ f.as by simp
  rightUnitor a b := equivalenceOfNatural (fun X => ρ_ X.as)
    fun {X Y} f => show (f.as ▷ 𝟙 b ≫ Y.as ◁ 𝟙 _) ≫ (ρ_ Y.as).hom = (ρ_ X.as).hom ≫ f.as by simp
  pentagonator f g h k := eqToIso (congrArg Discrete.mk
    (show ((α_ f.as g.as h.as).hom ▷ k.as ≫ _ ◁ 𝟙 k.as) ≫ (α_ _ _ _).hom ≫
        𝟙 f.as ▷ _ ≫ f.as ◁ (α_ g.as h.as k.as).hom = (α_ _ _ _).hom ≫ (α_ _ _ _).hom by simp))
  pentagonator_naturality _ _ _ _ := Subsingleton.elim _ _
  middleUnit f g := eqToIso (congrArg Discrete.mk
    (show (α_ f.as _ g.as).hom ≫ 𝟙 f.as ▷ _ ≫ f.as ◁ (λ_ g.as).hom =
      (ρ_ f.as).hom ▷ g.as ≫ _ ◁ 𝟙 g.as by simp))
  middleUnit_naturality _ _ := Subsingleton.elim _ _
  leftUnit f g := eqToIso (congrArg Discrete.mk
    (show (α_ _ f.as g.as).hom ≫ (λ_ (f.as ≫ g.as)).hom = (λ_ f.as).hom ▷ g.as ≫ _ ◁ 𝟙 g.as by
      simp))
  leftUnit_naturality _ _ := Subsingleton.elim _ _
  rightUnit f g := eqToIso (congrArg Discrete.mk
    (show (α_ f.as g.as _).hom ≫ 𝟙 f.as ▷ _ ≫ f.as ◁ (ρ_ g.as).hom = (ρ_ (f.as ≫ g.as)).hom by
      simp))
  rightUnit_naturality _ _ := Subsingleton.elim _ _
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  unitPrisms := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

end StatementNotions
