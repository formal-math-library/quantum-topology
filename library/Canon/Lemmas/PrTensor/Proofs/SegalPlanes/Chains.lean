/-
Chains of at most five elements of a preorder, as monotone maps.
-/
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Short chains in a preorder

The chains of two, three, four and five elements of a preorder, as monotone maps.
-/

namespace BraidedDualizability.TensModel

variable {P : Type} [Preorder P]

/-- A sequence in a preorder is monotone if its successive elements are related. -/
theorem monotone_of_steps {r : ℕ} {x : Fin (r + 1) → P} (h : ∀ s : Fin r, x s.castSucc ≤ x s.succ) :
    Monotone x :=
  Fin.monotone_iff_le_succ.2 h

theorem le₀₁' : (0 : Fin 2) ≤ 1 := by decide

theorem le₀₁ : (0 : Fin 3) ≤ 1 := by decide

theorem le₁₂ : (1 : Fin 3) ≤ 2 := by decide

theorem le₀₂ : (0 : Fin 3) ≤ 2 := by decide

/-- The chain of one element. -/
def chain₀ (i : P) : Fin 1 →o P where
  toFun := ![i]
  monotone' := monotone_of_steps fun s => s.elim0

/-- The chain of two elements. -/
def chain₁ {i j : P} (h : i ≤ j) : Fin 2 →o P where
  toFun := ![i, j]
  monotone' := monotone_of_steps fun s => match s with
    | 0 => h

/-- The chain of three elements. -/
def chain₂ {i j l : P} (h : i ≤ j) (h' : j ≤ l) : Fin 3 →o P where
  toFun := ![i, j, l]
  monotone' := monotone_of_steps fun s => match s with
    | 0 => h
    | 1 => h'

/-- The chain of four elements. -/
def chain₃ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) : Fin 4 →o P where
  toFun := ![i, j, l, p]
  monotone' := monotone_of_steps fun s => match s with
    | 0 => h
    | 1 => h'
    | 2 => h''

/-- The chain of five elements. -/
def chain₄ {i j l p q : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (e : p ≤ q) : Fin 5 →o P where
  toFun := ![i, j, l, p, q]
  monotone' := monotone_of_steps fun s => match s with
    | 0 => h
    | 1 => h'
    | 2 => h''
    | 3 => e

/-- Every monotone map from one element is a chain of one element. -/
theorem chain₀_eta (x : Fin 1 →o P) : chain₀ (x 0) = x :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl)

/-- Every monotone map from two elements is a chain of two elements. -/
theorem chain₁_eta (x : Fin 2 →o P) (h : x 0 ≤ x 1) : chain₁ h = x :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl)

/-- Every monotone map from three elements is a chain of three elements. -/
theorem chain₂_eta (x : Fin 3 →o P) (h : x 0 ≤ x 1) (h' : x 1 ≤ x 2) : chain₂ h h' = x :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl)

/-- Every monotone map from four elements is a chain of four elements. -/
theorem chain₃_eta (x : Fin 4 →o P) (h : x 0 ≤ x 1) (h' : x 1 ≤ x 2) (h'' : x 2 ≤ x 3) :
    chain₃ h h' h'' = x :=
  OrderHom.ext _ _ (funext fun s => match s with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl)

end BraidedDualizability.TensModel
