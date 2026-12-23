import Canon.Other.Proofs.Subfactor.FusionTriple
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The algebra of internal endomorphisms

The internal endomorphism object `A = Hom(X, X)` of an object of a module category is an algebra
under composition.

## Main definitions

* `Canon.IsCompositionAlgebra X A`: the algebra `A` is the internal `Hom(X, X)` with composition.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ u₂

noncomputable section

namespace Canon

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₁} M] [MonoidalLeftAction C M] {X : M} {A : C}

/-- The evaluation `A ⊙ X ⟶ X` of a representation of `c ↦ (c ⊙ X ⟶ X)` by `A`. -/
def internalEval (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) : A ⊙ₗ X ⟶ X :=
  e.homEquiv (𝟙 A)

theorem homEquiv_eq_internalEval (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A)
    {c : C} (g : c ⟶ A) : (e.homEquiv g : c ⊙ₗ X ⟶ X) = g ⊵ₗ X ≫ internalEval e := by
  have := e.homEquiv_comp g (𝟙 A)
  rw [Category.comp_id] at this
  exact this

theorem symm_internalEval (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) {c : C}
    (k : c ⊙ₗ X ⟶ X) : e.homEquiv.symm k ⊵ₗ X ≫ internalEval e = k := by
  rw [← homEquiv_eq_internalEval]; exact e.homEquiv.apply_symm_apply _

/-- Maps into an internal endomorphism object agree if they act in the same way on the object. -/
theorem internalEval_ext (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) {c : C}
    {g h : c ⟶ A} (w : g ⊵ₗ X ≫ internalEval e = h ⊵ₗ X ≫ internalEval e) : g = h :=
  e.homEquiv.injective (by rw [homEquiv_eq_internalEval, homEquiv_eq_internalEval, w])

section
variable {ev : A ⊙ₗ X ⟶ X} {η : 𝟙_ C ⟶ A} {m : A ⊗ A ⟶ A}

theorem unit_comp_mul_action (hη : η ⊵ₗ X ≫ ev = (λₗ[C] X).hom)
    (hμ : m ⊵ₗ X ≫ ev = (αₗ A A X).hom ≫ A ⊴ₗ ev ≫ ev) :
    (η ▷ A ≫ m) ⊵ₗ X ≫ ev = (λ_ A).hom ⊵ₗ X ≫ ev := by
  rw [comp_actionHomLeft, Category.assoc, hμ]
  calc (η ▷ A) ⊵ₗ X ≫ (αₗ A A X).hom ≫ A ⊴ₗ ev ≫ ev
      = (αₗ (𝟙_ C) A X).hom ≫ η ⊵ₗ (A ⊙ₗ X) ≫ A ⊴ₗ ev ≫ ev := by simp
    _ = (αₗ (𝟙_ C) A X).hom ≫ (𝟙_ C) ⊴ₗ ev ≫ η ⊵ₗ X ≫ ev := by rw [action_exchange_assoc]
    _ = (λ_ A).hom ⊵ₗ X ≫ ev := by simp [hη]

theorem comp_unit_mul_action (hη : η ⊵ₗ X ≫ ev = (λₗ[C] X).hom)
    (hμ : m ⊵ₗ X ≫ ev = (αₗ A A X).hom ≫ A ⊴ₗ ev ≫ ev) :
    (A ◁ η ≫ m) ⊵ₗ X ≫ ev = (ρ_ A).hom ⊵ₗ X ≫ ev := by
  simp [hμ, ← actionHomRight_comp_assoc, hη]

theorem mul_assoc_action (hμ : m ⊵ₗ X ≫ ev = (αₗ A A X).hom ≫ A ⊴ₗ ev ≫ ev) :
    (m ▷ A ≫ m) ⊵ₗ X ≫ ev = ((α_ A A A).hom ≫ A ◁ m ≫ m) ⊵ₗ X ≫ ev := by
  simp only [comp_actionHomLeft, Category.assoc, hμ]
  calc (m ▷ A) ⊵ₗ X ≫ (αₗ A A X).hom ≫ A ⊴ₗ ev ≫ ev
      = (αₗ (A ⊗ A) A X).hom ≫ m ⊵ₗ (A ⊙ₗ X) ≫ A ⊴ₗ ev ≫ ev := by simp
    _ = (αₗ (A ⊗ A) A X).hom ≫ (A ⊗ A) ⊴ₗ ev ≫ m ⊵ₗ X ≫ ev := by rw [action_exchange_assoc]
    _ = (αₗ (A ⊗ A) A X).hom ≫ (αₗ A A (A ⊙ₗ X)).hom ≫ A ⊴ₗ (A ⊴ₗ ev) ≫ A ⊴ₗ ev ≫ ev := by
      rw [hμ]; simp
    _ = _ := by
      have hμ' : A ⊴ₗ m ⊵ₗ X ≫ A ⊴ₗ ev ≫ ev =
          A ⊴ₗ (αₗ A A X).hom ≫ A ⊴ₗ (A ⊴ₗ ev) ≫ A ⊴ₗ ev ≫ ev := by
        rw [← actionHomRight_comp_assoc, hμ]
        simp only [actionHomRight_comp, Category.assoc]
      simp [hμ']

end

/-- The algebra structure of a representation of `c ↦ (c ⊙ X ⟶ X)`: the product is the transpose
of evaluating twice, the unit that of the unitor. -/
@[instance_reducible]
def representableByMonObj (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    MonObj A where
  one := e.homEquiv.symm (λₗ[C] X).hom
  mul := e.homEquiv.symm ((αₗ A A X).hom ≫ A ⊴ₗ internalEval e ≫ internalEval e)
  one_mul := internalEval_ext e
    (unit_comp_mul_action (symm_internalEval e _) (symm_internalEval e _))
  mul_one := internalEval_ext e
    (comp_unit_mul_action (symm_internalEval e _) (symm_internalEval e _))
  mul_assoc := internalEval_ext e (mul_assoc_action (symm_internalEval e _))

/-- With a representation `e` of `c ↦ (c ⊙ X ⟶ X)` by an algebra `A`, acting with the unit on `X`
is the identity of `X` and acting with the product is acting twice. -/
def IsCompositionRep [MonObj A] (e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A) :
    Prop :=
  MonObj.one ⊵ₗ X ≫ internalEval e = (λₗ[C] X).hom ∧
    MonObj.mul ⊵ₗ X ≫ internalEval e =
      (αₗ A A X).hom ≫ A ⊴ₗ internalEval e ≫ internalEval e

/-- An algebra structure on `A` is that of composition on `Hom(X, X)` if `A` represents
`c ↦ (c ⊙ X ⟶ X)` so that acting with the unit on `X` is the identity of `X` and acting with the
product is acting twice.


-/
def IsCompositionAlgebra (X : M) (A : C) [MonObj A] : Prop :=
  ∃ e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A, IsCompositionRep e

end Canon
