/-
Natural transformations between functors of two variables on finitely generated modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Functors of two variables on finitely generated modules

For Noetherian rings `A` and `B`, a functor of two variables
`F : FGModuleCat A ⥤ FGModuleCat B ⥤ L` that is additive and right exact in each variable is
determined by its value at the pair `(A, B)` with the two actions of the endomorphisms of
`A` and `B`:

* `natTrans_ext_of_app_ring₂`: a natural transformation out of `F` is determined by its
  component at `(A, B)`;
* `exists_natTrans_of_commute₂`: a map `F (A, B) ⟶ F' (A, B)` commuting with both actions
  extends to a natural transformation `F ⟶ F'`.

Both follow from the statements in one variable, applied once with values in `L` and once
with values in the functor category `FGModuleCat B ⥤ L`.
-/

open CategoryTheory CategoryTheory.Limits

universe v v₂ u₂

namespace TensorCat.FiniteModules

section TwoVariables

variable {A B : Type v} [Ring A] [Ring B]
variable {L : Type u₂} [Category.{v₂} L]

/-- A functor of two variables that preserves finite colimits in its first variable
preserves them as a functor into the functor category. -/
theorem preservesFiniteColimits_of_flip (F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ L)
    (h : ∀ Y, PreservesFiniteColimits (F.flip.obj Y)) : PreservesFiniteColimits F where
  preservesFiniteColimits J _ _ :=
    preservesColimitsOfShape_of_evaluation F J fun Y =>
      (h Y).preservesFiniteColimits J

variable [Preadditive L]

/-- A functor of two variables that is additive in its first variable is additive as a
functor into the functor category. -/
theorem additive_of_flip (F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ L)
    (h : ∀ Y, (F.flip.obj Y).Additive) : F.Additive where
  map_add {X X' f g} := by
    apply NatTrans.ext
    funext Y
    exact (h Y).map_add

variable [IsNoetherianRing A] [IsNoetherianRing B]
variable {F F' : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ L}

/-- A natural transformation between functors of two variables on finitely generated
modules, the first of which is additive and right exact in each variable, is determined by
its component at the pair of rings. -/
theorem natTrans_ext_of_app_ring₂ (h₁ : (F.obj (FGModuleCat.of A A)).Additive)
    (h₁' : PreservesFiniteColimits (F.obj (FGModuleCat.of A A)))
    (h₂ : ∀ Y, (F.flip.obj Y).Additive) (h₂' : ∀ Y, PreservesFiniteColimits (F.flip.obj Y))
    {α β : F ⟶ F'}
    (h : (α.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) =
      (β.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)) : α = β := by
  have hA : α.app (FGModuleCat.of A A) = β.app (FGModuleCat.of A A) :=
    natTrans_ext_of_app_ring h
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext Y
  have := h₂ Y
  have := h₂' Y
  have hY : NatTrans.flipApp α Y = NatTrans.flipApp β Y :=
    natTrans_ext_of_app_ring (congrArg (fun t => t.app Y) hA)
  exact congrArg (fun t => t.app X) hY

/-- Let `F` and `F'` be functors of two variables on finitely generated modules over
Noetherian rings `A` and `B`, additive in each variable, with `F` right exact in each
variable. A map `F (A, B) ⟶ F' (A, B)` that commutes with the endomorphisms of `A` and with
those of `B` is the component at `(A, B)` of a natural transformation `F ⟶ F'`. -/
theorem exists_natTrans_of_commute₂ (h₁ : (F.obj (FGModuleCat.of A A)).Additive)
    (h₁' : PreservesFiniteColimits (F.obj (FGModuleCat.of A A)))
    (h₂ : ∀ Y, (F.flip.obj Y).Additive) (h₂' : ∀ Y, PreservesFiniteColimits (F.flip.obj Y))
    (k₁ : (F'.obj (FGModuleCat.of A A)).Additive) (k₂ : ∀ Y, (F'.flip.obj Y).Additive)
    {φ : (F.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ⟶
      (F'.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)}
    (hA : ∀ e : FGModuleCat.of A A ⟶ FGModuleCat.of A A,
      (F.map e).app (FGModuleCat.of B B) ≫ φ = φ ≫ (F'.map e).app (FGModuleCat.of B B))
    (hB : ∀ e : FGModuleCat.of B B ⟶ FGModuleCat.of B B,
      (F.obj (FGModuleCat.of A A)).map e ≫ φ = φ ≫ (F'.obj (FGModuleCat.of A A)).map e) :
    ∃ α : F ⟶ F', (α.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) = φ := by
  obtain ⟨ψ, hψ⟩ := exists_natTrans_of_commute (G := F.obj (FGModuleCat.of A A))
    (G' := F'.obj (FGModuleCat.of A A)) hB
  have := additive_of_flip F h₂
  have := additive_of_flip F' k₂
  have := preservesFiniteColimits_of_flip F h₂'
  obtain ⟨α, hα⟩ := exists_natTrans_of_commute (G := F) (G' := F') (φ := ψ) (fun e => by
    apply natTrans_ext_of_app_ring
    rw [NatTrans.comp_app, NatTrans.comp_app, hψ]
    exact hA e)
  exact ⟨α, by rw [hα, hψ]⟩

end TwoVariables

end TensorCat.FiniteModules
