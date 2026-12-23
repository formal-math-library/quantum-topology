/-
Where projective objects act by projective objects they act by injective objects, and the
dual opposite module category inherits the property.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpAction
import Canon.Lemmas.TensorCat.Dual.HomPairingExactModule
import Canon.Lemmas.TensorCat.DualProjective
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Projective objects act by injective objects

Let a rigid monoidal category `A` act on an abelian category `M`, additively in `M`, and
suppose that `P ⊙ₗ m` is projective for every projective object `P` of `A` and every object
`m` of `M`: `M` is an exact module category. Then `P ⊙ₗ m` is also injective. Hence, in the
opposite category with the right action of `A` through left duals, `op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)`,
the projective objects of `A` act by projective objects again: the dual of an exact left
module category is an exact right module category.

* `TensorCat.projective_of_exactPairing_left`: a left dual of a projective object is
  projective.
* `TensorCat.injective_actionObj_of_projective_actionObj`: the injectivity.
* `TensorCat.projective_dualOpRightAction_actionObj`: the action on the opposite category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

open scoped MonoidalRightAction

universe v u v₁ u₁ v₂ u₂

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A left dual of a projective object is projective: in a monoidal category in which every
object has a left dual, if `Q` is a left dual of a projective object `P` and `P` has a right
dual, then `Q` is projective. A morphism from `Q` to `Z'` is a morphism from the unit object
to `Z' ⊗ P`, which lifts along an epimorphism `Z ⊗ P ⟶ Z' ⊗ P` because the object `Z' ⊗ P` is
projective. -/
theorem projective_of_exactPairing_left (P Q : C) [Projective P] [ExactPairing Q P]
    (hr : ∃ X : C, Nonempty (ExactPairing P X))
    (hl : ∀ Z : C, ∃ Z' : C, Nonempty (ExactPairing Z' Z)) : Projective Q := by
  refine ⟨fun {E Z'} f e _ => ?_⟩
  obtain ⟨W, ⟨_⟩⟩ := hl Z'
  obtain ⟨W', ⟨_⟩⟩ := hl W
  obtain ⟨X, ⟨_⟩⟩ := hr
  have : Projective (Z' ⊗ P) := by
    have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction W' W)
    exact (tensorLeftAdjunction W Z').map_projective P inferInstance
  have := epi_whiskerRight_of_exactPairing P X e
  refine ⟨(λ_ Q).inv ≫ (tensorRightHomEquiv (𝟙_ C) Q P E).symm
    (tensorRightHomEquiv (𝟙_ C) Q P Z' ((λ_ Q).hom ≫ f) ≫
      Projective.factorThru (𝟙 (Z' ⊗ P)) (e ▷ P)), ?_⟩
  have h := tensorRightHomEquiv_naturality (X := 𝟙_ C) (Y := Q) (Y' := P)
    ((tensorRightHomEquiv (𝟙_ C) Q P E).symm
      (tensorRightHomEquiv (𝟙_ C) Q P Z' ((λ_ Q).hom ≫ f) ≫
        Projective.factorThru (𝟙 (Z' ⊗ P)) (e ▷ P))) e
  rw [Equiv.apply_symm_apply, Category.assoc, Projective.factorThru_comp, Category.comp_id,
    Equiv.apply_eq_iff_eq] at h
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]

end Dual

section Action

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [RigidCategory A]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [MonoidalLeftAction A M]

/-- **Projective objects act by injective objects.** Let a rigid monoidal category `A` act on
an abelian category `M`, additively in `M`, so that every projective object of `A` acts by
projective objects. Then it acts by injective objects: a morphism to `P ⊙ₗ m` is a morphism
from the action of the right dual of `P`, which is projective, and acting by a projective
object turns monomorphisms into split monomorphisms. -/
theorem injective_actionObj_of_projective_actionObj (hadd : ∀ a : A, (actionLeft M a).Additive)
    (hM : ∀ (P : A) (m : M), Projective P → Projective (P ⊙ₗ m)) (P : A) (m : M)
    (hP : Projective P) : Injective (P ⊙ₗ m) := by
  have hQ : Projective (Pᘁ : A) :=
    projective_of_exactPairing P (Pᘁ : A) ⟨(ᘁP : A), ⟨inferInstance⟩⟩
      fun Z => ⟨(Zᘁ : A), ⟨inferInstance⟩⟩
  have := hadd (Pᘁ : A)
  refine ⟨fun {a b} g i _ => ?_⟩
  obtain ⟨r, hr⟩ := Ostrik.exists_retraction_actionHomRight_of_projective (Pᘁ : A)
    (fun x => hM (Pᘁ : A) x hQ) i
  let adj := actionLeftAdjunction M P (Pᘁ : A)
  let g' : a ⟶ (actionLeft M P).obj m := g
  let r' : (actionLeft M (Pᘁ : A)).obj b ⟶ (actionLeft M (Pᘁ : A)).obj a := r
  have hr' : (actionLeft M (Pᘁ : A)).map i ≫ r' = 𝟙 ((actionLeft M (Pᘁ : A)).obj a) := hr
  refine ⟨adj.homEquiv b m (r' ≫ (adj.homEquiv a m).symm g'), ?_⟩
  have h := adj.homEquiv_naturality_left i (r' ≫ (adj.homEquiv a m).symm g')
  rw [reassoc_of% hr', Equiv.apply_symm_apply] at h
  exact h.symm

end Action

section DualOp

attribute [local instance] dualOpRightAction

variable {A M : Type u} [Category.{v} A] [MonoidalCategory A] [RigidCategory A]
  [Category.{v} M] [Abelian M] [MonoidalLeftAction A M]

/-- **The dual of an exact left module category is an exact right module category.** Let a
rigid monoidal category `A` act on an abelian category `M`, additively in `M`, so that every
projective object of `A` acts by projective objects. Then, for the right action of `A` on the
opposite category through left duals, `op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)`, every projective object of
`A` acts by projective objects: the left dual of a projective object is projective, and it
acts on `M` by injective objects. -/
theorem projective_dualOpRightAction_actionObj (hadd : ∀ a : A, (actionLeft M a).Additive)
    (hM : ∀ (P : A) (m : M), Projective P → Projective (P ⊙ₗ m)) (n : Mᵒᵖ) (P : A)
    (hP : Projective P) : Projective (n ⊙ᵣ P) := by
  have hQ : Projective (ᘁP : A) :=
    projective_of_exactPairing_left P (ᘁP : A) ⟨(Pᘁ : A), ⟨inferInstance⟩⟩
      fun Z => ⟨(ᘁZ : A), ⟨inferInstance⟩⟩
  have : Injective ((ᘁP : A) ⊙ₗ n.unop) :=
    injective_actionObj_of_projective_actionObj hadd hM (ᘁP : A) n.unop hQ
  exact inferInstanceAs (Projective (op ((ᘁP : A) ⊙ₗ n.unop)))

end DualOp

end TensorCat
