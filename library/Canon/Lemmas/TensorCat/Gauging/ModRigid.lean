/-
Duals of modules over the algebra of a de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.Lemmas.TensorCat.Gauging.ModuleCategory
import Canon.Lemmas.TensorCat.ExactPairingRetract
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Modules over the regular algebra have duals

A module over a separable algebra is a retract of the free module on its underlying object.  Over
the algebra of a central functor given by a braiding the free module functor is monoidal, so it
carries duals to duals; where idempotents of modules split, a retract of an object with a dual
has a dual.  So the modules form a rigid category when `D` is rigid.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj
open CategoryTheory.Separable

namespace TensorCat.Gauging

/-- A module over a separable algebra is a retract of the free module on its underlying
object. -/
theorem exists_retract_freeMod {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C}
    [MonObj A] {s : A ⟶ A ⊗ A} (hs : IsSeparability A s) (M : Mod C A) :
    ∃ (i : M ⟶ (freeMod A).obj M.X) (r : (freeMod A).obj M.X ⟶ M), i ≫ r = 𝟙 M := by
  refine ⟨Mod.Hom.mk' (sepSec A s M.X) (smul_sepSec A s M.X hs),
    (freeHomEquiv A M.X M).symm (𝟙 M.X), Mod.hom_ext _ _ ?_⟩
  change sepSec A s M.X ≫ A ◁ 𝟙 M.X ≫ ModObj.smul (M := A) (X := M.X) = 𝟙 M.X
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, sepSec_smul A s M.X hs.1]

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D} [IsCommMonObj T.regularAlgebra.X]
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

/-- The modules over the algebra of a central functor given by the braiding have duals for a
relative tensor product, when `D` is rigid and has split idempotents. -/
theorem nonempty_rigidCategory_mod [RigidCategory D] [IsIdempotentComplete D]
    (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
    (h : T.IsRelativeTensor inferInstance inferInstance) :
    Nonempty (RigidCategory (Mod D T.regularAlgebra.X)) := by
  obtain ⟨s, hs⟩ := sep_D T
  let := freeModMonoidal hβ h
  have : IsIdempotentComplete (Mod D T.regularAlgebra.X) := Mod.isIdempotentComplete_of _
  have hR : ∀ M : Mod D T.regularAlgebra.X, Nonempty (HasRightDual M) := fun M => by
    obtain ⟨i, r, hir⟩ := exists_retract_freeMod (A := T.regularAlgebra.X) hs M
    let := Functor.Monoidal.mapExactPairing (freeModule T) M.X (M.Xᘁ)
    let e : HasRightDual ((freeMod T.regularAlgebra.X).obj M.X) := ⟨(freeModule T).obj (M.Xᘁ)⟩
    exact @HasRightDual.nonempty_of_retract _ _ _ _ _ _ e i r hir
  have hL : ∀ M : Mod D T.regularAlgebra.X, Nonempty (HasLeftDual M) := fun M => by
    obtain ⟨i, r, hir⟩ := exists_retract_freeMod (A := T.regularAlgebra.X) hs M
    let := Functor.Monoidal.mapExactPairing (freeModule T) (ᘁM.X) M.X
    let e : HasLeftDual ((freeMod T.regularAlgebra.X).obj M.X) := ⟨(freeModule T).obj (ᘁM.X)⟩
    exact @HasLeftDual.nonempty_of_retract _ _ _ _ _ _ e i r hir
  exact ⟨{ rightDual := fun M => (hR M).some, leftDual := fun M => (hL M).some }⟩

end TensorCat.Gauging
