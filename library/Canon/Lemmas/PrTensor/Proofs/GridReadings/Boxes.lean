/-
The unit boxes of a pair of chains.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Binary
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Pairs
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Chains

/-!
# The unit boxes of a pair of chains

The unit boxes of a pair of chains are the pairs of steps.  A chain of two elements and a chain of
three elements form a grid of two boxes.

## Main definitions and results

* `PrTensor.pairCellEquiv`: the unit boxes are the pairs of steps.
* `PrTensor.cutCell_pairMap`: the unit box of a restriction that contains a unit box.
* `PrTensor.isHalving_fst`, `PrTensor.isHalving_snd`: a box that is divided by a line.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite
open BraidedDualizability.TensModel (chain₀ chain₁ chain₂ le₀₁ le₁₂ le₀₂)

namespace PrTensor

variable {m n m' n' : ℕ}

/-- The unit box over two steps. -/
def pairCell (i : Fin m) (j : Fin n) : DeltaN.Cell (pairShape m n) := fun l => match l with
  | 0 => i
  | 1 => j

/-- The unit boxes of a pair of chains are the pairs of steps. -/
@[simps]
def pairCellEquiv (m n : ℕ) : Fin m × Fin n ≃ DeltaN.Cell (pairShape m n) where
  toFun p := pairCell p.1 p.2
  invFun c := (c 0, c 1)
  left_inv _ := rfl
  right_inv _ := funext fun l => match l with
    | 0 => rfl
    | 1 => rfl

variable {I : Fin 2 → SimplexCategory}

/-- A pair of chains of two elements is a grid of one box. -/
theorem len_pairGrid (x : Fin 2 →o Fin ((I 0).len + 1)) (y : Fin 2 →o Fin ((I 1).len + 1))
    (i : Fin 2) : ((pairGrid.{u} x y).shape i).len = 1 := match i with
  | 0 => rfl
  | 1 => rfl

section

variable {x : Fin (m + 1) →o Fin ((I 0).len + 1)} {y : Fin (n + 1) →o Fin ((I 1).len + 1)}
  {x' : Fin (m' + 1) →o Fin ((I 0).len + 1)} {y' : Fin (n' + 1) →o Fin ((I 1).len + 1)}

/-- A restriction of pairs of chains is inert if both monotone maps are inclusions of intervals. -/
theorem isInert_pairMap {f : Fin (m' + 1) →o Fin (m + 1)} {e : Fin (n' + 1) →o Fin (n + 1)}
    (h : x.comp f = x') (g : y.comp e = y') (hf : ∀ i, (f i : ℕ) = f 0 + i)
    (he : ∀ i, (e i : ℕ) = e 0 + i) : DeltaN.IsInert (pairMap.{u} f e h g).unop.left :=
  fun l => match l with
  | 0 => hf
  | 1 => he

/-- The unit box over two steps lies in a box if the steps lie in its sides. -/
theorem cutCell_pairMap {x' : Fin 2 →o Fin ((I 0).len + 1)} {y' : Fin 2 →o Fin ((I 1).len + 1)}
    {f : Fin 2 →o Fin (m + 1)} {e : Fin 2 →o Fin (n + 1)} (h : x.comp f = x') (g : y.comp e = y')
    {i : Fin m} {j : Fin n} (hf : f 0 ≤ i.castSucc ∧ i.succ ≤ f 1)
    (he : e 0 ≤ j.castSucc ∧ j.succ ≤ e 1) :
    DeltaN.cutCell (pairMap.{u} f e h g).unop.left (pairCell i j) =
      some (IsSegalDiagram.onlyBox (len_pairGrid x' y')) :=
  (DeltaN.cutCell_eq_some_iff _ _ _).2 fun l => match l with
    | 0 => hf
    | 1 => he

end

/-- A pair of chains of three and two elements has two unit boxes, next to each other in the first
direction. -/
theorem isHalving_fst {x : Fin 3 →o Fin ((I 0).len + 1)} {y : Fin 2 →o Fin ((I 1).len + 1)}
    {x₁ x₂ x₃ : Fin 2 →o Fin ((I 0).len + 1)} (h₁ : x.comp (chain₁ le₀₁) = x₁)
    (h₂ : x.comp (chain₁ le₁₂) = x₂) (h₃ : x.comp (chain₁ le₀₂) = x₃) :
    IsSegalDiagram.IsHalving (len_pairGrid x₁ y) (len_pairGrid x₂ y) (len_pairGrid x₃ y)
      (pairMap.{u} (chain₁ le₀₁) OrderHom.id h₁ rfl) (pairMap (chain₁ le₁₂) OrderHom.id h₂ rfl)
        (pairMap (chain₁ le₀₂) OrderHom.id h₃ rfl) where
  exists_equiv := ⟨finTwoEquiv.symm.trans ((Equiv.prodUnique _ _).symm.trans (pairCellEquiv 2 1)),
    fun c => match c with
      | false => ⟨isInert_pairMap h₁ rfl (by decide) (by decide),
        cutCell_pairMap (i := 0) (j := 0) h₁ rfl (by decide) (by decide)⟩
      | true => ⟨isInert_pairMap h₂ rfl (by decide) (by decide),
        cutCell_pairMap (i := 1) (j := 0) h₂ rfl (by decide) (by decide)⟩⟩
  cutCell_eq c := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (pairCellEquiv 2 1).surjective c
    exact cutCell_pairMap h₃ rfl ⟨Fin.zero_le _, Fin.le_last _⟩ ⟨Fin.zero_le _, Fin.le_last _⟩

/-- A pair of chains of two and three elements has two unit boxes, next to each other in the second
direction. -/
theorem isHalving_snd {x : Fin 2 →o Fin ((I 0).len + 1)} {y : Fin 3 →o Fin ((I 1).len + 1)}
    {y₁ y₂ y₃ : Fin 2 →o Fin ((I 1).len + 1)} (h₁ : y.comp (chain₁ le₀₁) = y₁)
    (h₂ : y.comp (chain₁ le₁₂) = y₂) (h₃ : y.comp (chain₁ le₀₂) = y₃) :
    IsSegalDiagram.IsHalving (len_pairGrid x y₁) (len_pairGrid x y₂) (len_pairGrid x y₃)
      (pairMap.{u} OrderHom.id (chain₁ le₀₁) rfl h₁) (pairMap OrderHom.id (chain₁ le₁₂) rfl h₂)
        (pairMap OrderHom.id (chain₁ le₀₂) rfl h₃) where
  exists_equiv := ⟨finTwoEquiv.symm.trans ((Equiv.uniqueProd _ _).symm.trans (pairCellEquiv 1 2)),
    fun c => match c with
      | false => ⟨isInert_pairMap rfl h₁ (by decide) (by decide),
        cutCell_pairMap (i := 0) (j := 0) rfl h₁ (by decide) (by decide)⟩
      | true => ⟨isInert_pairMap rfl h₂ (by decide) (by decide),
        cutCell_pairMap (i := 0) (j := 1) rfl h₂ (by decide) (by decide)⟩⟩
  cutCell_eq c := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (pairCellEquiv 1 2).surjective c
    exact cutCell_pairMap rfl h₃ ⟨Fin.zero_le _, Fin.le_last _⟩ ⟨Fin.zero_le _, Fin.le_last _⟩

/-- A pair of chains whose first chain has one element has no unit boxes. -/
theorem isEmpty_cell_fst (x : Fin 1 →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) : IsEmpty (DeltaN.Cell (pairGrid.{u} x y).shape) :=
  ⟨fun c => (c 0).elim0⟩

/-- A pair of chains whose second chain has one element has no unit boxes. -/
theorem isEmpty_cell_snd (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin 1 →o Fin ((I 1).len + 1)) : IsEmpty (DeltaN.Cell (pairGrid.{u} x y).shape) :=
  ⟨fun c => (c 1).elim0⟩

end PrTensor
