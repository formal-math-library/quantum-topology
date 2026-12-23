/-
Transformations of pseudofunctors out of a set.
-/
import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.Lemmas.StatementNotions.Tricategory.UnitSquare

/-!
# Transformations of pseudofunctors out of a set

* `StatementNotions.HasOnlyIdentities A`: the bicategory `A` has no morphisms except for the
  identities, so that it is a set.
* `StatementNotions.strongTrans_heq`: transformations of pseudofunctors out of a set are equal if
  their components are.
* `StatementNotions.equivalenceOfSet`: a family of adjoint equivalences between the values of two such
  pseudofunctors is an adjoint equivalence of the pseudofunctors.
-/

universe w v u w' v' u' t

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

/-- A bicategory without morphisms, except for the identities. -/
class HasOnlyIdentities (A : Type u) [Bicategory.{w, v} A] : Prop where
  eq_of_hom {x y : A} (f : x ⟶ y) : x = y
  hom_eq {x y : A} (f g : x ⟶ y) : f = g
  hom₂_eq {x y : A} {f g : x ⟶ y} (η θ : f ⟶ g) : η = θ

open HasOnlyIdentities

instance (T : Type t) : HasOnlyIdentities (LocallyDiscrete (Discrete T)) where
  eq_of_hom f := congrArg LocallyDiscrete.mk (Discrete.ext (Discrete.eq_of_hom f.as))
  hom_eq := by
    rintro _ _ ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩
    rfl
  hom₂_eq _ _ := Subsingleton.elim _ _

variable {A : Type u} [Bicategory.{w, v} A] [HasOnlyIdentities A] {B : Type u'}
  [Bicategory.{w', v'} B]

instance [HasOnlyIdentities B] : HasOnlyIdentities (A × B) where
  eq_of_hom f := Prod.ext (eq_of_hom f.1) (eq_of_hom f.2)
  hom_eq _ _ := Prod.ext (hom_eq _ _) (hom_eq _ _)
  hom₂_eq _ _ := Prod.ext (hom₂_eq _ _) (hom₂_eq _ _)

/-- A property of the identities of a set holds for all of its 1-morphisms. -/
theorem hom_induction {P : ∀ {x y : A}, (x ⟶ y) → Prop} (h : ∀ x, P (𝟙 x)) {x y : A} (f : x ⟶ y) :
    P f := by
  obtain rfl := eq_of_hom f
  obtain rfl := hom_eq f (𝟙 x)
  exact h x

variable {F G F' G' : A ⥤ᵖ B}

omit [HasOnlyIdentities A] in
theorem naturality_id_eq_unitSquare (η : Pseudofunctor.StrongTrans F G) (x : A) :
    η.naturality (𝟙 x) = unitSquare (F.mapId x) (G.mapId x) (η.app x) :=
  Pseudofunctor.StrongTrans.naturality_id_iso η x

/-- Transformations of pseudofunctors out of a set are equal if their components are. -/
theorem strongTrans_heq (hF : F = F') (hG : G = G') {η : Pseudofunctor.StrongTrans F G}
    {θ : Pseudofunctor.StrongTrans F' G'} (h : ∀ x, η.app x ≍ θ.app x) : η ≍ θ := by
  subst hF
  subst hG
  rcases η with ⟨η₀, η₁, h₁, h₂, h₃⟩
  rcases θ with ⟨θ₀, θ₁, h₁', h₂', h₃'⟩
  obtain rfl : η₀ = θ₀ := funext fun x => eq_of_heq (h x)
  obtain rfl : @η₁ = @θ₁ := by
    funext _ _ f
    exact hom_induction (P := fun f => η₁ f = θ₁ f) (fun x =>
      (naturality_id_eq_unitSquare ⟨η₀, η₁, h₁, h₂, h₃⟩ x).trans
        (naturality_id_eq_unitSquare ⟨η₀, θ₁, h₁', h₂', h₃'⟩ x).symm) f
  rfl

/-- The naturality squares of a family of 1-morphisms. -/
def setSquare (a : ∀ x, F.obj x ⟶ G.obj x) {x y : A} (f : x ⟶ y) :
    F.map f ≫ a y ≅ a x ≫ G.map f := by
  obtain rfl := eq_of_hom f
  exact unitSquare (F.map₂Iso (eqToIso (hom_eq f (𝟙 x))) ≪≫ F.mapId x)
    (G.map₂Iso (eqToIso (hom_eq f (𝟙 x))) ≪≫ G.mapId x) (a x)

theorem setSquare_id (a : ∀ x, F.obj x ⟶ G.obj x) (x : A) :
    setSquare a (𝟙 x) = unitSquare (F.mapId x) (G.mapId x) (a x) := by
  have h (H : A ⥤ᵖ B) : H.map₂Iso (Iso.refl (𝟙 x)) ≪≫ H.mapId x = H.mapId x :=
    Iso.ext ((congrArg (· ≫ _) (H.map₂_id _)).trans (Category.id_comp _))
  exact congrArg₂ (fun e e' => unitSquare e e' (a x)) (h F) (h G)

theorem setSquare_naturality (a : ∀ x, F.obj x ⟶ G.obj x) {x y : A} {f g : x ⟶ y} (η : f ⟶ g) :
    F.map₂ η ▷ a y ≫ (setSquare a g).hom = (setSquare a f).hom ≫ a x ◁ G.map₂ η := by
  obtain rfl := hom_eq f g
  obtain rfl := hom₂_eq η (𝟙 f)
  simp

theorem unitSquare_comp {x y : B} {f : x ⟶ x} {g : y ⟶ y} (e : f ≅ 𝟙 x) (e' : g ≅ 𝟙 y) (a : x ⟶ y)
    (n : f ≫ a ⟶ a ≫ g) : n ≫ a ◁ ((λ_ g).inv ≫ e'.inv ▷ g) =
      ((λ_ f).inv ≫ e.inv ▷ f) ▷ a ≫ (α_ _ _ _).hom ≫ f ◁ n ≫ (α_ _ _ _).inv ≫
        (unitSquare e e' a).hom ▷ g ≫ (α_ _ _ _).hom := by
  simp only [unitSquare_hom]
  calc _ = 𝟙 _ ⊗≫ n ⊗≫ (e.inv ≫ e.hom) ▷ (a ≫ g) ⊗≫ a ◁ e'.inv ▷ g ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ◁ n ≫ e.inv ▷ (a ≫ g)) ⊗≫ e.hom ▷ (a ≫ g) ⊗≫ a ◁ e'.inv ▷ g ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

theorem setSquare_comp (a : ∀ x, F.obj x ⟶ G.obj x) {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    (setSquare a (f ≫ g)).hom ≫ a x ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ a z ≫ (α_ _ _ _).hom ≫ F.map f ◁ (setSquare a g).hom ≫
        (α_ _ _ _).inv ≫ (setSquare a f).hom ▷ G.map g ≫ (α_ _ _ _).hom := by
  obtain rfl := eq_of_hom f
  obtain rfl := eq_of_hom g
  obtain rfl := hom_eq f (𝟙 x)
  obtain rfl := hom_eq g (𝟙 x)
  rw [F.mapComp_id_left_hom, G.mapComp_id_left_hom, whiskerLeft_comp, comp_whiskerRight,
    ← Category.assoc, ← setSquare_naturality, Category.assoc, Category.assoc,
    unitSquare_comp (F.mapId x) (G.mapId x), ← setSquare_id]

/-- A family of adjoint equivalences between the values of two pseudofunctors out of a set is an
adjoint equivalence of the pseudofunctors. -/
def equivalenceOfSet (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x)) :
    Bicategory.Equivalence F G :=
  Pseudofunctor.equivalenceOfApp e (setSquare fun x => (e x).hom)
    (setSquare_naturality fun x => (e x).hom) (fun x => by simp [setSquare_id, unitSquare_hom])
    (setSquare_comp fun x => (e x).hom)

end StatementNotions
