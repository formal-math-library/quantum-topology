import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Neighbouring factors change places

The tensor product of a tuple is a functor, and in a braided category two neighbouring factors may
change places.

## Main definitions

* `SatakeTheory.MainEquivalence.tensorTuples`: tensor products of tuples, as a functor.
* `SatakeTheory.MainEquivalence.exchangeIndex`: the exchange of two neighbours.
* `SatakeTheory.MainEquivalence.exchangeFactors`: two neighbouring factors change places.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

/-- **The exchange** of the neighbours `i` and `i + 1`. -/
def exchangeIndex : {n : ℕ} → Fin n → Fin (n + 1) → Fin (n + 1)
  | 0 => Fin.elim0
  | _ + 1 => Fin.cases (Fin.cons 1 (Fin.cons 0 fun j => j.succ.succ))
      fun i => Fin.cons 0 fun j => (exchangeIndex i j).succ

theorem exchangeIndex_eq_swap {n : ℕ} (i : Fin n) :
    exchangeIndex i = Equiv.swap i.castSucc i.succ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases (funext fun j => ?_) fun i => funext fun j => ?_
    · refine j.cases (Equiv.swap_apply_left _ _).symm fun j => j.cases
        (Equiv.swap_apply_right _ _).symm fun j => ?_
      exact (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))).symm
    · refine j.cases ?_ fun j => ?_
      · exact (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.castSucc).symm
          (Fin.succ_ne_zero i.succ).symm).symm
      · exact (congrArg Fin.succ (congrFun (ih i) j)).trans
          ((Fin.succ_injective _).map_swap _ _ _)

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- The tensor product of a tuple, as a functor. -/
@[simps]
def tensorTuples (n : ℕ) : (Fin n → C) ⥤ C where
  obj := tensorTuple
  map f := tensorTupleMap f
  map_id a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (𝟙 (a 0) ⊗ₘ ·) (ih _)).trans (id_tensorHom_id _ _)
  map_comp f g := by
    induction n with
    | zero => exact (Category.id_comp _).symm
    | succ n ih =>
      exact (congrArg (f 0 ≫ g 0 ⊗ₘ ·) (ih _ _)).trans (tensorHom_comp_tensorHom _ _ _ _).symm

variable {C} [BraidedCategory C]

/-- **Two neighbouring factors change places.** -/
def exchangeFactors : {n : ℕ} → (i : Fin n) → (a : Fin (n + 1) → C) →
    (tensorTuple a ⟶ tensorTuple fun j => a (exchangeIndex i j))
  | 0 => fun i => i.elim0
  | _ + 1 => Fin.cases (fun a => (α_ (a 0) (a 1) _).inv ≫ (β_ (a 0) (a 1)).hom ▷ _ ≫ (α_ _ _ _).hom)
      fun i a => a 0 ◁ exchangeFactors i fun j => a j.succ

end SatakeTheory.MainEquivalence

end
