/-
Flags of cellular surfaces, and labels of products with an interval over them.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Card

/-!
# Flags of cellular surfaces

A cellular surface is given by three involutions of its flags (vertex, edge, face): they change
the vertex, the edge or the face and keep the other two.  Flags fixed by the third lie on the
boundary.  A product with an interval over the surface, possibly twisted, is given by the labels
of the cells over the vertex, the edge and the face of a flag, the lower end, the whole and the
upper end, each face having its own upper side.  A list of simplices has such a part if its
simplices without a label outside are the chains of these cells.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.FlagSurface`, `Cell`, `eulerDefect`.
* `LowDimensionalTopology.Tower.Bundle.ProductLabels`, `ProductLabels.IsPartOf`.
-/

namespace LowDimensionalTopology.Tower.Bundle

/-- A cellular surface with boundary, by its flags. -/
structure FlagSurface (Φ : Type) where
  /-- The flag with the other vertex of the edge. -/
  sv : Φ → Φ
  /-- The flag with the other edge of the face at the vertex. -/
  se : Φ → Φ
  /-- The flag with the other face at the edge; itself on the boundary. -/
  sf : Φ → Φ
  sv_sv : ∀ φ, sv (sv φ) = φ
  se_se : ∀ φ, se (se φ) = φ
  sf_sf : ∀ φ, sf (sf φ) = φ
  sv_ne : ∀ φ, sv φ ≠ φ
  se_ne : ∀ φ, se φ ≠ φ
  sv_sf : ∀ φ, sv (sf φ) = sf (sv φ)
  /-- A flag is known from its vertex, its edge and its face. -/
  eq_of_cells : ∀ φ ψ, Relation.EqvGen (fun a b => b = se a ∨ b = sf a) φ ψ →
    Relation.EqvGen (fun a b => b = sv a ∨ b = sf a) φ ψ →
      Relation.EqvGen (fun a b => b = sv a ∨ b = se a) φ ψ → φ = ψ

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- Flags with one cell of the kind: vertex `0`, edge `1` or face `2`. -/
def SameCell (k : Fin 3) : Φ → Φ → Prop :=
  Relation.EqvGen fun a b =>
    (k ≠ 0 ∧ b = B.sv a) ∨ (k ≠ 1 ∧ b = B.se a) ∨ (k ≠ 2 ∧ b = B.sf a)

/-- The cells of a kind. -/
def Cell (k : Fin 3) : Type :=
  Quotient (Relation.EqvGen.setoid fun a b : Φ =>
    (k ≠ 0 ∧ b = B.sv a) ∨ (k ≠ 1 ∧ b = B.se a) ∨ (k ≠ 2 ∧ b = B.sf a))

/-- The cell of a flag. -/
def cellOf (k : Fin 3) (φ : Φ) : B.Cell k :=
  Quotient.mk _ φ

theorem cellOf_eq_iff {k : Fin 3} {φ ψ : Φ} :
    B.cellOf k φ = B.cellOf k ψ ↔ B.SameCell k φ ψ :=
  Quotient.eq

theorem cellOf_surjective (k : Fin 3) : Function.Surjective (B.cellOf k) :=
  Quotient.mk_surjective

instance [Finite Φ] (k : Fin 3) : Finite (B.Cell k) :=
  Finite.of_surjective _ (B.cellOf_surjective k)

/-- Edges less vertices and faces: minus the Euler characteristic. -/
noncomputable def eulerDefect : ℤ :=
  (Nat.card (B.Cell 1) : ℤ) - Nat.card (B.Cell 0) - Nat.card (B.Cell 2)

/-- The components. -/
def Component : Type :=
  Quotient (Relation.EqvGen.setoid fun a b : Φ => b = B.sv a ∨ b = B.se a ∨ b = B.sf a)

instance [Finite Φ] : Finite B.Component :=
  Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective

end FlagSurface

/-- The upper end is `some true`, the lower `some false` and the whole `none`. -/
abbrev Level := Option Bool

/-- The ends exchanged if the bit is set. -/
def flipLevel (ε : Bool) (l : Level) : Level :=
  l.map (xor ε)

/-- Labels of the cells of a product with an interval over the cells of flags. -/
structure ProductLabels {Φ : Type} (B : FlagSurface Φ) (n : ℕ) where
  /-- The label of the cell over the cell of the kind of a flag, at a level. -/
  lab : Φ → Fin 3 → Level → Fin n
  /-- Whether the upper sides of the two faces at an edge differ. -/
  twist : Φ → Bool
  lab_sv : ∀ φ k, k ≠ 0 → lab (B.sv φ) k = lab φ k
  lab_se : ∀ φ k, k ≠ 1 → lab (B.se φ) k = lab φ k
  lab_sf : ∀ φ k, k ≠ 2 → ∀ l, lab (B.sf φ) k l = lab φ k (flipLevel (twist φ) l)
  lab_injective : ∀ φ, Function.Injective fun p : Fin 3 × Level => lab φ p.1 p.2

/-- Cells in the order of incidence: the base increases and the level does not drop. -/
def IsBelow (p q : Fin 3 × Level) : Prop :=
  p.1 ≤ q.1 ∧ (q.2 = none ∨ p.2 = q.2)

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n)

/-- The labels of the product. -/
def range : Set (Fin n) :=
  {i | ∃ φ k l, L.lab φ k l = i}

/-- A set of labels is a chain of cells over one flag. -/
def IsChainOver (s : Set (Fin n)) : Prop :=
  ∃ (φ : Φ) (c : List (Fin 3 × Level)), c.Pairwise IsBelow ∧ s = {i | i ∈ c.map fun p =>
    L.lab φ p.1 p.2}

/-- The cell of the kind of a flag meets a simplex with a label outside the product. -/
def IsSpecial (M : List (List ℕ)) (k : Fin 3) (φ : Φ) : Prop :=
  ∃ m ∈ M, (∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j) ∧ ∃ l, (L.lab φ k l : ℕ) ∈ m

/-- The labels are a part of a list of simplices: the simplices inside it are the chains over
flags, those reaching outside meet it in chains, and one label over cells of two flags means one
cell, unless both are special. -/
structure IsPartOf (M : List (List ℕ)) : Prop where
  /-- Every chain is in a simplex. -/
  chain_mem : ∀ φ (c : List (Fin 3 × Level)), c.Pairwise IsBelow →
    ∃ m ∈ M, ∀ p ∈ c, (L.lab φ p.1 p.2 : ℕ) ∈ m
  /-- A simplex inside is a chain. -/
  mem_chain : ∀ m ∈ M, (∃ i ∈ L.range, (i : ℕ) ∈ m) →
    L.IsChainOver {i | i ∈ L.range ∧ (i : ℕ) ∈ m}
  /-- A label determines the kind of its cell. -/
  kind_eq : ∀ φ ψ k k' l l', L.lab φ k l = L.lab ψ k' l' → k = k'
  /-- A label determines its cell away from the special cells. -/
  cell_eq : ∀ φ ψ k l l', L.lab φ k l = L.lab ψ k l' →
    B.cellOf k φ = B.cellOf k ψ ∨ L.IsSpecial M k φ ∧ L.IsSpecial M k ψ
  /-- A label is over the whole interval at every flag or at none. -/
  level_eq : ∀ φ ψ k l l', L.lab φ k l = L.lab ψ k l' → (l = none ↔ l' = none)
  /-- A special cell is no face. -/
  special_ne : ∀ φ k, L.IsSpecial M k φ → k ≠ 2

end ProductLabels

end LowDimensionalTopology.Tower.Bundle
