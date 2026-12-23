import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping

/-!
# `E_n`-monoidal quasicategories

An `E_n`-monoidal quasicategory is a strict diagram of quasicategories on `(Δ^op)^n` whose value at
a multi-simplex is the product of the values at its unit cells: an iterated monoid in
quasicategories. Every symmetric monoidal quasicategory has an underlying one.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- The multi-simplex `([1], …, [1])`. -/
abbrev one (n : ℕ) : MultiSimplex n := fun _ ↦ ⦋1⦌

/-- The unit cells of a multi-simplex: a choice of an edge `{j, j + 1}` in each direction. -/
abbrev Cell (k : MultiSimplex n) : Type := ∀ i, Fin (k i).len

/-- The inclusion of a unit cell. -/
def cellMap {k : MultiSimplex n} (c : Cell k) : one n ⟶ k :=
  fun i ↦ SimplexCategory.mkOfSucc (c i)

/-- A map of multi-simplices is inert if in each direction it is the inclusion of an interval of
consecutive vertices.

-/
def IsInert {k l : MultiSimplex n} (g : k ⟶ l) : Prop :=
  ∀ i (j : Fin (k i).len),
    ((g i).toOrderHom j.succ : ℕ) = ((g i).toOrderHom j.castSucc : ℕ) + 1

end MultiSimplex

/-- An `E_n`-monoidal quasicategory: a diagram of quasicategories on `(Δ^op)^n` whose maps to the
products over the unit cells are categorical equivalences.


-/
structure EnMonoidalQuasicategory (n : ℕ) where
  /-- The diagram of quasicategories. -/
  diagram : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}
  /-- Its values are quasicategories. -/
  isQuasicategory : ∀ k, SSet.Quasicategory (diagram.obj k)
  /-- The maps to the products over unit cells are categorical equivalences. -/
  segal : ∀ k : MultiSimplex n, SSet.IsCategoricalEquivalence_o
    (Pi.lift fun c : MultiSimplex.Cell k ↦ diagram.map (MultiSimplex.cellMap c).op)

namespace EnMonoidalQuasicategory

/-- The underlying quasicategory, at `([1], …, [1])`. -/
abbrev underlying {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) : SSet.{u} :=
  C.diagram.obj (op (MultiSimplex.one n))

end EnMonoidalQuasicategory

end Canon
