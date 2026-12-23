/-
Algebras of the Drinfeld centre that represent the transformations out of the actions on a
module category.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Transfer

/-!
# Universal actions of algebras of the centre on a module category

Let a rigid linear category `C` with a finite split semisimple family act on `M`. An algebra `L`
of the Drinfeld centre of `C` with a morphism of module endofunctors `e : L ⊙ₗ - ⟶ 𝟭` that is
multiplicative and unital acts on every object of `M`. It is a full centre of `M` when every
morphism from the action of a central object to the identity factors through `e` in exactly one
way.

* `TensorCat.FullCentre.IsCounit L e`: the property.
* `TensorCat.FullCentre.IsCounit.natEquiv`: the morphisms `V ⟶ L` of `C` are then the natural
  transformations `V ⊙ₗ - ⟶ 𝟭` of plain functors, products going to products
  (`TensorCat.FullCentre.IsCounit.mulNat_natEquiv`).
-/

universe w w' v u v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget)
open ModFunctor (toCenter)
open KongZheng (pullNat mulNat natApp natApp_ext natApp_pullNat natApp_mulNat)
open MoritaCentre (indCenter indDesc inductionUnit_indDesc indCenter_hom_ext)
open CenterInduction (IsSplitSemisimple inductionUnit)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- The natural transformation under a morphism from the action of a central object to the
identity module endofunctor. -/
def toNat {Z : DrinfeldCenter C} (e : centerObj k M (toCenter Z) ⟶ 𝟙_ (ModuleEnd k C M)) :
    actionLeft M ((forget C).obj Z) ⟶ 𝟭 M :=
  ModuleEnd.natTrans e

/-- An algebra `L` of the centre with a morphism `e` from its action to the identity that is
multiplicative and unital, and through which every such morphism factors in exactly one way. -/
structure IsCounit (L : DrinfeldCenter C) [MonObj L]
    (e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)) : Prop where
  bijective (Z : DrinfeldCenter C) :
    Function.Bijective fun g : Z ⟶ L => centerMap k M (Z := toCenter Z) (Z' := toCenter L) g ≫ e
  map_mul : pullNat ((forget C).map μ[L]) (toNat e) = mulNat (toNat e) (toNat e)
  map_one (p : M) : (forget C).map η[L] ⊵ₗ p ≫ natApp (toNat e) p = (λₗ p).hom

namespace IsCounit

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [HasFiniteBiproducts C]
  {ι : Type w'} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  (h : IsSplitSemisimple k X) {L : DrinfeldCenter C} [MonObj L]
  {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)} (he : IsCounit L e)

include X' h he in
/-- Restriction of the action of a full centre along the morphisms into it is bijective. -/
theorem bijective_pullNat (V : C) :
    Function.Bijective fun u : V ⟶ (forget C).obj L => pullNat u (toNat e) := by
  let ψ : (V ⟶ (forget C).obj L) → (indCenter X' h V ⟶ L) := indDesc X' h
  have hψ : Function.Bijective ψ :=
    ⟨fun u u' hu => by
      have := congrArg (fun f => inductionUnit X' V h ≫ (forget C).map f) hu
      simp only [ψ, inductionUnit_indDesc] at this
      exact this,
    fun g => ⟨inductionUnit X' V h ≫ (forget C).map g,
      indCenter_hom_ext X' h (inductionUnit_indDesc X' h _)⟩⟩
  have h2 := (KongZheng.extensionEquiv X' h (M := M) (V := V)).bijective.comp
    ((he.bijective (indCenter X' h V)).comp hψ)
  convert h2 using 1
  funext u
  refine natApp_ext fun p => ?_
  change u ⊵ₗ p ≫ natApp (toNat e) p =
    inductionUnit X' V h ⊵ₗ p ≫ (forget C).map (ψ u) ⊵ₗ p ≫ natApp (toNat e) p
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ natApp (toNat e) p) ?_
  refine Eq.trans ?_ (comp_actionHomLeft _ _ p)
  exact congrArg (· ⊵ₗ p) (inductionUnit_indDesc X' h u).symm

/-- The morphisms `V ⟶ L` are the natural transformations `V ⊙ₗ - ⟶ 𝟭`. -/
def natEquiv (V : C) : (V ⟶ (forget C).obj L) ≃ (actionLeft M V ⟶ 𝟭 M) :=
  Equiv.ofBijective _ (he.bijective_pullNat X' h V)

/-- The transformation of a morphism is its restriction of the action of `L`. -/
theorem natEquiv_apply (V : C) (u : V ⟶ (forget C).obj L) :
    he.natEquiv X' h V u = pullNat u (toNat e) := rfl

/-- A product of transformations is the transformation of the product of the morphisms. -/
theorem mulNat_natEquiv {V V' : C} (u' : V' ⟶ (forget C).obj L) (u : V ⟶ (forget C).obj L) :
    mulNat (he.natEquiv X' h V' u') (he.natEquiv X' h V u) =
      he.natEquiv X' h (V' ⊗ V) ((u' ⊗ₘ u) ≫ (forget C).map μ[L]) := by
  rw [natEquiv_apply, natEquiv_apply, natEquiv_apply, KongZheng.mulNat_pullNat, ← he.map_mul]
  exact (KongZheng.pullNat_comp _ _ _).symm

end IsCounit

end TensorCat.FullCentre
