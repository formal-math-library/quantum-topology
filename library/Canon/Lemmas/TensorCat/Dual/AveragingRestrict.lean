/-
Restriction of right actions and of balanced functors along a monoidal functor.
-/
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.Dual.CompositeExtension

/-!
# Restricting right actions and balanced functors along a monoidal functor

A monoidal functor `F : C' ⥤ C` turns a category `M` on which `C` acts from the right into one
on which `C'` acts from the right, by `m ⊙ᵣ c = m ⊙ᵣ F.obj c`. As for left actions
(`Canon.Lemmas.TensorCat.MoritaRestrict`), the result lives on the type synonym
`TensorCat.RestrictAlong F M`.

* `TensorCat.RestrictAlong.restrictRightAction`: the right action of `C'` through `F`, with
  the formulas for its structure maps.
* `TensorCat.BalancedFunctor.restrict`: a `B`-balanced functor is balanced over `𝒞` for
  every monoidal functor `Υ : 𝒞 ⥤ B`, with the same functor of two variables and the
  balancing at `Υ.obj x`.
* `TensorCat.BalancedFunctor.restrictHom`: a balanced transformation over `B` is balanced
  over `𝒞`, with the same underlying natural transformation; this respects identities and
  composition.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

namespace RestrictAlong

section Synonym

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} {M : Type u₃} [Category.{v₃} M]

/-- The right action of `C` on `M`, on the synonym. It is an instance in this file only:
elsewhere the synonym carries the action of `C'` alone. -/
@[instance_reducible]
def rightAction [MonoidalRightAction C M] : MonoidalRightAction C (RestrictAlong F M) :=
  inferInstanceAs (MonoidalRightAction C M)

end Synonym

attribute [local instance] rightAction

section RightAction

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction C M]

attribute [local instance] endofunctorMonoidalCategory in
/-- The right action of `C'` on `M` through `F`: `m ⊙ᵣ c = m ⊙ᵣ F.obj c`. -/
instance restrictRightAction : MonoidalRightAction C' (RestrictAlong F M) :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ MonoidalRightAction.curriedAction C (RestrictAlong F M))

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (c d : C') (m : RestrictAlong F M)

/-- The restricted action on objects: `m ⊙ᵣ c` is `m ⊙ᵣ F.obj c`. -/
theorem rightActionObj_eq : m ⊙ᵣ c = m ⊙ᵣ F.obj c := rfl

/-- The restricted action of an object on a morphism of the module category. -/
theorem rightActionHomLeft_eq {m m' : RestrictAlong F M} (f : m ⟶ m') (c : C') :
    f ⊵ᵣ c = f ⊵ᵣ F.obj c := rfl

/-- The restricted action of a morphism `g` is the action of `F.map g`. -/
theorem rightActionHomRight_eq (m : RestrictAlong F M) {c d : C'} (g : c ⟶ d) :
    m ⊴ᵣ g = m ⊴ᵣ F.map g := rfl

/-- The unitor of the restricted action: the action of the counit of `F` followed by the unitor of
the action of `C`. -/
theorem rightActionUnitIso_hom_eq : (ρᵣ[C'] m).hom = m ⊴ᵣ η F ≫ (ρᵣ[C] m).hom := rfl

end RightAction

end RestrictAlong

namespace BalancedFunctor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k]
  {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
  {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

section Laws

variable (F : BalancedFunctor k B M N L)

/-- Naturality of the balancing, with the action on morphisms written by whiskerings. -/
theorem balancing_naturality_whisker {m m' : M} {c c' : B} {n n' : N} (f : m ⟶ m')
    (g : c ⟶ c') (h : n ⟶ n') :
    (F.functor.map (f ⊵ᵣ c ≫ m' ⊴ᵣ g)).app n ≫ (F.functor.obj (m' ⊙ᵣ c')).map h ≫
        (F.balancing m' c' n').hom =
      (F.balancing m c n).hom ≫ (F.functor.map f).app (c ⊙ₗ n) ≫
        (F.functor.obj m').map (g ⊵ₗ n ≫ c' ⊴ₗ h) := by
  have key := F.balancing_naturality f g h
  rwa [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def] at key

variable (Υ : 𝒞 ⥤ B) [Υ.Monoidal]

/-- The pentagon of a balanced functor at two objects in the image of a monoidal functor,
with the tensorator of the functor absorbed into the associators. -/
theorem pentagon_of_monoidal (m : M) (c c' : 𝒞) (n : N) :
    (F.functor.map (m ⊴ᵣ δ Υ c c' ≫ (αᵣ m (Υ.obj c) (Υ.obj c')).hom)).app n ≫
        (F.balancing (m ⊙ᵣ Υ.obj c) (Υ.obj c') n).hom ≫
          (F.balancing m (Υ.obj c) (Υ.obj c' ⊙ₗ n)).hom =
      (F.balancing m (Υ.obj (c ⊗ c')) n).hom ≫
        (F.functor.obj m).map (δ Υ c c' ⊵ₗ n ≫ (αₗ (Υ.obj c) (Υ.obj c') n).hom) := by
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, F.pentagon,
    F.balancing_naturality_middle_assoc, Functor.map_comp]

/-- The triangle of a balanced functor, with the unit comparison of a monoidal functor
absorbed into the unitors. -/
theorem triangle_of_monoidal (m : M) (n : N) :
    (F.balancing m (Υ.obj (𝟙_ 𝒞)) n).hom ≫
        (F.functor.obj m).map (η Υ ⊵ₗ n ≫ (λₗ[B] n).hom) =
      (F.functor.map (m ⊴ᵣ η Υ ≫ (ρᵣ[B] m).hom)).app n := by
  rw [Functor.map_comp, ← F.balancing_naturality_middle_assoc, F.triangle, Functor.map_comp,
    NatTrans.comp_app]

end Laws

/-- A `B`-balanced functor, regarded as balanced over `𝒞` through a monoidal functor
`Υ : 𝒞 ⥤ B`: the functor of two variables is unchanged and the balancing at `x : 𝒞` is the
balancing at `Υ.obj x`. -/
def restrict (Υ : 𝒞 ⥤ B) [Υ.Monoidal] (F : BalancedFunctor k B M N L) :
    BalancedFunctor k 𝒞 (RestrictAlong Υ M) (RestrictAlong Υ N) L where
  functor := F.functor
  isRightExactBilinear := F.isRightExactBilinear
  balancing m x n := F.balancing m (Υ.obj x) n
  balancing_naturality f g h := F.balancing_naturality_whisker f (Υ.map g) h
  pentagon m c c' n := F.pentagon_of_monoidal Υ m c c' n
  triangle m n := F.triangle_of_monoidal Υ m n

section Restrict

variable (Υ : 𝒞 ⥤ B) [Υ.Monoidal]

/-- The restricted balanced functor has the same underlying functor. -/
@[simp]
theorem restrict_functor (F : BalancedFunctor k B M N L) :
    (F.restrict Υ).functor = F.functor := rfl

/-- The balancing of the restricted balanced functor at `x` is the balancing at `Υ.obj x`. -/
@[simp]
theorem restrict_balancing (F : BalancedFunctor k B M N L) (m : M) (x : 𝒞) (n : N) :
    (F.restrict Υ).balancing m x n = F.balancing m (Υ.obj x) n := rfl

/-- A balanced transformation over `B` is a balanced transformation over `𝒞` between the
restricted balanced functors, with the same underlying natural transformation. -/
def restrictHom {F G : BalancedFunctor k B M N L} (θ : F ⟶ G) :
    F.restrict Υ ⟶ G.restrict Υ where
  natTrans := θ.natTrans
  comm m x n := θ.comm m (Υ.obj x) n

/-- The restricted balanced transformation has the same underlying natural transformation. -/
@[simp]
theorem restrictHom_natTrans {F G : BalancedFunctor k B M N L} (θ : F ⟶ G) :
    (restrictHom Υ θ).natTrans = θ.natTrans := rfl

/-- The restriction of the identity transformation is the identity. -/
@[simp]
theorem restrictHom_id (F : BalancedFunctor k B M N L) :
    restrictHom Υ (𝟙 F) = 𝟙 (F.restrict Υ) := rfl

/-- The restriction of balanced transformations is compatible with composition. -/
@[simp]
theorem restrictHom_comp {F G H : BalancedFunctor k B M N L} (θ : F ⟶ G) (φ : G ⟶ H) :
    restrictHom Υ (θ ≫ φ) = restrictHom Υ θ ≫ restrictHom Υ φ := rfl

end Restrict

end BalancedFunctor

end TensorCat
