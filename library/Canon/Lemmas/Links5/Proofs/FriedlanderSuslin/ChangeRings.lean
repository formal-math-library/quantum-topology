import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Universal
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The complex of the universal class under a change of rings

Along a map of algebras that respects the actions on polynomials the restriction of the complex that
gives the universal classes is the complex of the restricted data.

## Main statement

* `Published5.FriedlanderSuslin.mapExactFunctor_iterated`: the restriction of the composed classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits TensorProduct GarsideBaxter.FiniteGeneration
open scoped ModuleCat

namespace Published5.FriedlanderSuslin

variable {k H H' O O' : Type u} [Field k] [Ring H] [Algebra k H] [Ring H'] [Algebra k H']
  [CommRing O] [Bialgebra k O] [CommRing O'] [Bialgebra k O'] {ι : Type} [Fintype ι]
  [DecidableEq ι] (c : MatrixCoaction k H O ι) (c' : MatrixCoaction k H' O' ι) (χ : H' →+* H)
  (p r : ℕ) (hχ : ∀ h, c.act (Fin r → Fin p) (χ h) = c'.act (Fin r → Fin p) h) (m : ℕ)

/-- A term of the complex, restricted. -/
def changeT (N : ℕ) : (ModuleCat.restrictScalars.{u} χ).obj (Universal.T c p r m N) ⟶
    Universal.T c' p r m N :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} χ).obj (Universal.T c p r m N))
    (Y := Universal.T c' p r m N)
    { toFun := fun f => ⟨(show Universal.T c p r m N from f).1,
        (show Universal.T c p r m N from f).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun h f => Subtype.ext (funext fun a =>
        LinearMap.congr_fun (hχ h) ((show Universal.T c p r m N from f).1 a)) }

variable [Fact p.Prime] [CharP k p]

/-- The cycles of the complex, restricted. -/
def changeZ (N : ℕ) : (ModuleCat.restrictScalars.{u} χ).obj (Universal.Z c p r m N) ⟶
    Universal.Z c' p r m N :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} χ).obj (Universal.Z c p r m N))
    (Y := Universal.Z c' p r m N)
    { toFun := fun f => ⟨(show Universal.Z c p r m N from f).1,
        (show Universal.Z c p r m N from f).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun h f => Subtype.ext (funext fun a =>
        LinearMap.congr_fun (hχ h) ((show Universal.Z c p r m N from f).1 a)) }

/-- **The composed classes restrict to the composed classes.** -/
theorem mapExactFunctor_iterated (N : ℕ) :
    ((Universal.iterated c p r m N).mapExactFunctor (ModuleCat.restrictScalars.{u} χ)).comp
        (Ext.mk₀ (changeZ c c' χ p r hχ m 0)) (add_zero N) =
      (Ext.mk₀ (changeZ c c' χ p r hχ m N)).comp (Universal.iterated c' p r m N) (zero_add N) := by
  induction N with
  | zero =>
    rw [Universal.iterated_zero, Universal.iterated_zero, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  | succ N ih =>
    have h : ((Universal.connecting c p r m N).mapExactFunctor
        (ModuleCat.restrictScalars.{u} χ)).comp (Ext.mk₀ (changeZ c c' χ p r hχ m N))
          (add_zero 1) = (Ext.mk₀ (changeZ c c' χ p r hχ m (N + 1))).comp
            (Universal.connecting c' p r m N) (zero_add 1) := by
      rw [Universal.connecting, Ext.mapExactFunctor_extClass]
      exact ShortComplex.ShortExact.extClass_naturality
        ((Universal.shortExact c p r m N).map_of_exact (ModuleCat.restrictScalars.{u} χ))
        (Universal.shortExact c' p r m N)
        { τ₁ := changeZ c c' χ p r hχ m N
          τ₂ := changeT c c' χ p r hχ m N
          τ₃ := changeZ c c' χ p r hχ m (N + 1)
          comm₁₂ := rfl
          comm₂₃ := rfl }
    rw [Universal.iterated_succ, Universal.iterated_succ, Ext.mapExactFunctor_comp,
      Ext.comp_assoc_of_third_deg_zero, ih, ← Ext.comp_assoc_of_second_deg_zero, h,
      Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 N) (by omega)]

end Published5.FriedlanderSuslin
