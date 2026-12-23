/-
The number of crossings of a planar diagram composed of elementary diagrams, and of products.
-/
import Canon.Kirby.TangleCategory
import Canon.Lemmas.Tangle.TensorCrossings

/-!
# Counting the crossings of a diagram

Crossings add up when tangles are put on top of each other or side by side.

## Main definitions and results

* `StatementNotions.numCrossings D`: the number of crossings of the expression `D`.
* `StatementNotions.encard_crossings_of_isProduct`, `StatementNotions.encard_crossings_of_isTensor`.
-/

open Kirby Set TangleB

namespace StatementNotions

variable {a c a₁ c₁ a₂ c₂ : ℕ} {T : TangleB a c} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}

/-- The number of crossings of a planar diagram that is composed of elementary diagrams.  Each
strand through the disk of a dotted unknot crosses the unknot twice. -/
def numCrossings : {a b : ℕ} → KirbyDiagram a b → ℕ
  | _, _, .comp D E => numCrossings D + numCrossings E
  | _, _, .tensor D E => numCrossings D + numCrossings E
  | _, _, .crossing m n => m * n
  | _, _, .crossingInv m n => m * n
  | _, _, .ring n => 2 * n
  | _, _, _ => 0

/-- Crossings add up when tangles are put on top of each other. -/
theorem encard_crossings_of_isProduct (h : IsProduct T₁ T₂ T) :
    T.crossings.encard = T₁.crossings.encard + T₂.crossings.encard := by
  rw [h.crossings_eq, encard_union_eq, add_comm]
  · congr 1
    refine Function.Injective.encard_image (fun x x' e => ?_) _
    simp only [Prod.mk.injEq, add_left_inj] at e
    exact Prod.ext e.1 e.2
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, q, hq, hne, rfl, hq'⟩ ⟨_, ⟨p₁, hp₁, -, -, -, rfl, -⟩, e⟩
    replace e := (proj_add_height p₁ T₂.height).trans e
    exact hne ((eq_add_of_proj_eq_of_mem_carrier hp hp₁ e.symm).trans
      (eq_add_of_proj_eq_of_mem_carrier hq hp₁ (hq'.trans e.symm)).symm)

/-- Crossings add up when tangles are put side by side. -/
theorem encard_crossings_of_isTensor (h : IsTensor T₁ T₂ T) :
    T.crossings.encard = T₁.crossings.encard + T₂.crossings.encard := by
  rw [h.crossings_eq, encard_union_eq, (add_left_injective _).encard_image]
  refine disjoint_left.2 ?_
  rintro _ hx ⟨x, hx', rfl⟩
  obtain ⟨q, hq, -, -, -, e, -⟩ := (mem_crossings_iff_orientedCarrier _ _).1 hx
  obtain ⟨q', hq', -, -, -, rfl, -⟩ := (mem_crossings_iff_orientedCarrier _ _).1 hx'
  have h1 := (T₁.fst_mem_Ioo_of_mem_orientedCarrier hq).2
  have h2 := (T₂.fst_mem_Ioo_of_mem_orientedCarrier hq').1
  have h3 : q.1.1 = q'.1.1 + T₁.width := congrArg Prod.fst e
  linarith

end StatementNotions
