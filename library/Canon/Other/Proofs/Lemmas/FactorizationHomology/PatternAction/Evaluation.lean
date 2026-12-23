import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.ListAppend

/-!
# The evaluation of an algebra on its free module of rank one

For the action from the right on the modules over an algebra, the multiplication is an evaluation
on the free module on the unit: it represents the maps to that module from an object acting on it,
its unit is evaluated as the identity and its product as one evaluation after the other.

## Main definitions

* `Canon.freeModuleEvaluation`: the evaluation.

## Main results

* `Canon.bijective_freeModuleEvaluation`, `Canon.freeModuleEvaluation_one`,
  `Canon.freeModuleEvaluation_mul`
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The algebra acting on its free module of rank one, by multiplication. -/
def freeModuleEvaluation :
    ((moduleRightAction a).obj a.X).obj ((freeModule a).obj (𝟙_ A)) ⟶ (freeModule a).obj (𝟙_ A) :=
  (freeModuleAppendIso a a.X (λ_ a.X).symm).hom ≫ freeModuleExtend a (ρ_ a.X).inv

/-- An object mapped to the algebra, acting on the free module of rank one. -/
theorem map_comp_freeModuleEvaluation {c : A} (f : c ⟶ a.X) :
    ((moduleRightAction a).map f).app ((freeModule a).obj (𝟙_ A)) ≫ freeModuleEvaluation a =
      (freeModuleAppendIso a c (λ_ c).symm).hom ≫ freeModuleExtend a (f ≫ (ρ_ a.X).inv) := by
  have h := freeModuleAppendIso_object a f f (λ_ c).symm (λ_ a.X).symm
    (leftUnitor_inv_naturality f)
  rw [freeModuleEvaluation, ← Category.assoc, h, Category.assoc, map_comp_freeModuleExtend]

/-- The algebra represents the maps to its free module of rank one from an object acting on it. -/
theorem bijective_freeModuleEvaluation (c : A) :
    Function.Bijective fun f : c ⟶ a.X =>
      ((moduleRightAction a).map f).app ((freeModule a).obj (𝟙_ A)) ≫ freeModuleEvaluation a := by
  simp only [map_comp_freeModuleEvaluation]
  refine ⟨fun f g h => ?_, fun ψ => ?_⟩
  · have h' := congrArg (freeModuleValue a) ((cancel_epi _).1 h)
    simp only [freeModuleValue_extend] at h'
    exact (cancel_mono _).1 h'
  · refine ⟨freeModuleValue a ((freeModuleAppendIso a c (λ_ c).symm).inv ≫ ψ) ≫ (ρ_ a.X).hom, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, freeModuleExtend_value,
      Iso.hom_inv_id_assoc]

/-- The unit is evaluated as the identity. -/
theorem freeModuleEvaluation_one :
    ((moduleRightAction a).map η[a.X]).app ((freeModule a).obj (𝟙_ A)) ≫ freeModuleEvaluation a =
      (moduleRightActionUnitIso a).hom.app ((freeModule a).obj (𝟙_ A)) := by
  rw [map_comp_freeModuleEvaluation]
  refine Monad.Algebra.Hom.ext ?_
  show ((α_ a.X (𝟙_ A) (𝟙_ A)).hom ≫ a.X ◁ (λ_ (𝟙_ A)).hom) ≫
      a.X ◁ (η[a.X] ≫ (ρ_ a.X).inv) ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ 𝟙_ A = (ρ_ (a.X ⊗ 𝟙_ A)).hom
  calc
    _ = 𝟙 _ ⊗≫ (a.X ◁ η[a.X] ≫ μ[a.X]) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [MonObj.mul_one]; monoidal

/-- The product is evaluated as one evaluation after the other, the left factor first. -/
theorem freeModuleEvaluation_mul :
    ((moduleRightAction a).map μ[a.X]).app ((freeModule a).obj (𝟙_ A)) ≫ freeModuleEvaluation a =
      (moduleRightActionTensorIso a a.X a.X).inv.app ((freeModule a).obj (𝟙_ A)) ≫
        ((moduleRightAction a).obj a.X).map (freeModuleEvaluation a) ≫
          freeModuleEvaluation a := by
  refine Monad.Algebra.Hom.ext ?_
  show (a.X ⊗ 𝟙_ A) ◁ μ[a.X] ≫ ((α_ a.X (𝟙_ A) a.X).hom ≫ a.X ◁ (λ_ a.X).hom) ≫
      a.X ◁ (ρ_ a.X).inv ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ 𝟙_ A =
    (α_ (a.X ⊗ 𝟙_ A) a.X a.X).inv ≫
      (((α_ a.X (𝟙_ A) a.X).hom ≫ a.X ◁ (λ_ a.X).hom) ≫
        a.X ◁ (ρ_ a.X).inv ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ 𝟙_ A) ▷ a.X ≫
      ((α_ a.X (𝟙_ A) a.X).hom ≫ a.X ◁ (λ_ a.X).hom) ≫
        a.X ◁ (ρ_ a.X).inv ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ 𝟙_ A
  calc
    _ = 𝟙 _ ⊗≫ (a.X ◁ μ[a.X] ≫ μ[a.X]) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [MonObj.mul_assoc_flip]; monoidal

end Canon

end
