/-
The trivial modules of the Yangian of sl(2).
-/
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.Yangian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Analysis.Complex.Basic

/-!
# The trivial modules of the Yangian of `sl(2)`

`YangianTrivial.module n` is `Fin n → ℂ` with all generators acting as `0`, at `ħ = i`.
-/

noncomputable section

open scoped ModuleCat

namespace QuantumGroup.YangianTrivial

open Yangian

/-- Zero values respect the relations of the Yangian of `sl(2)`. -/
theorem zero_rel ⦃a b : FreeAlgebra ℂ (Gen (Fin 1))⦄
    (h : Rel CartanDatum.slTwo Complex.I a b) :
    FreeAlgebra.lift ℂ (fun _ : Gen (Fin 1) => (0 : ℂ)) a =
      FreeAlgebra.lift ℂ (fun _ => (0 : ℂ)) b := by
  cases h with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | _ => simp [free, Ring.lie_def]

/-- The action on any space by which all generators act as `0`. -/
def zeroAction (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Yangian CartanDatum.slTwo Complex.I →ₐ[ℂ] Module.End ℂ M :=
  (Algebra.ofId ℂ (Module.End ℂ M)).comp
    (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun _ => (0 : ℂ), zero_rel⟩)

/-- All generators act as `0` on a space with the zero action. -/
theorem zeroAction_gen (M : Type*) [AddCommGroup M] [Module ℂ M] (i : Fin 1) (r : ℕ) :
    zeroAction M (xi CartanDatum.slTwo Complex.I i r) = 0 ∧
      ∀ s, zeroAction M (x CartanDatum.slTwo Complex.I s i r) = 0 := by
  refine ⟨?_, fun s => ?_⟩ <;> simp [zeroAction, xi, x]

/-- The trivial action on `Fin n → ℂ`. -/
def trivialAction (n : ℕ) :
    Yangian CartanDatum.slTwo Complex.I →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
  zeroAction (Fin n → ℂ)

/-- The trivial module on `Fin n → ℂ`. -/
def module (n : ℕ) : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I) :=
  ModuleCat.of _ (RepModule (trivialAction n))

/-- The trivial module is `Fin n → ℂ`. -/
def moduleEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] module n where
  toFun v := RepModule.of (trivialAction n) v
  invFun v := (RepModule.of (trivialAction n)).symm v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    change r • v = trivialAction n (algebraMap ℂ _ r) v
    rw [AlgHom.commutes]
    rfl

/-- The dimension of the trivial module. -/
theorem finrank_module (n : ℕ) : Module.finrank ℂ (module n) = n := by
  rw [← (moduleEquiv n).finrank_eq, Module.finrank_fin_fun]

/-- All generators act as `0`. -/
theorem smul_module (n : ℕ) (v : module n) (i : Fin 1) (r : ℕ) :
    xi CartanDatum.slTwo Complex.I i r • v = 0 ∧
      ∀ s, x CartanDatum.slTwo Complex.I s i r • v = 0 := by
  refine ⟨?_, fun s => ?_⟩
  · change trivialAction n (xi _ _ i r) v = 0
    rw [trivialAction, (zeroAction_gen _ i r).1]
    rfl
  · change trivialAction n (x _ _ s i r) v = 0
    rw [trivialAction, (zeroAction_gen _ i r).2 s]
    rfl

end QuantumGroup.YangianTrivial

end
