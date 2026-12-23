/-
Operators with a covector of the shape of a Young diagram, and the flags adapted to them.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.ZMod.Basic

/-!
# Good pairs and their flags

The pattern of a Young diagram: the operator moves a cell one step to the left above the diagonal
and one step down elsewhere, so it lowers the content by one, and the covector is one on the
diagonal.  A pair with a basis following the pattern is good.  A level flag of a pair is spanned,
level by level of the signed content, by a basis in which the pair follows the pattern up to
higher levels.  These flags form the fibres of the maps between neighbouring sets of chains in
`SkeinStructure.PlaneCurve.goodChains`.

## Main definitions

* `SkeinStructure.PlaneCurve.IsGoodBasis`, `SkeinStructure.PlaneCurve.schurSign`.
* `SkeinStructure.PlaneCurve.tupleSubspace`, `SkeinStructure.PlaneCurve.pairSubspace`.
* `SkeinStructure.PlaneCurve.gradePiece`, `SkeinStructure.PlaneCurve.levelFlags`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The content `j - i` of the cell in row `i` and column `j`. -/
def content (p : ℕ × ℕ) : ℤ :=
  (p.2 : ℤ) - p.1

/-- The next cell of the pattern: one to the left above the diagonal, one down elsewhere. -/
def nextCell (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < p.2 then (p.1, p.2 - 1) else (p.1 + 1, p.2)

/-- The value of the covector of the pattern. -/
def diagValue (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then 1 else 0

/-- The image of a cell of `μ` under the pattern. -/
def goodNext {V : Type*} [Zero V] (μ : YoungDiagram) (b : μ.cells → V) (p : μ.cells) : V :=
  if h : nextCell p.1 ∈ μ.cells then b ⟨_, h⟩ else 0

/-- A basis in which the pair follows the pattern of `μ`. -/
def IsGoodBasis {V : Type*} [AddCommGroup V] [Module ℂ V] (μ : YoungDiagram) (a : End ℂ V)
    (η : Dual ℂ V) (b : Basis μ.cells ℂ V) : Prop :=
  (∀ p : μ.cells, a (b p) = goodNext μ b p) ∧ ∀ p : μ.cells, η (b p) = diagValue p.1

/-- The sign `(-1) ^ k` for `k` cells below the diagonal. -/
def schurSign (μ : YoungDiagram) : ℤ :=
  (-1) ^ (μ.cells.filter fun p => p.2 < p.1).card

/-- The product of a family of subspaces, in the product of the coordinates. -/
def tupleSubspace {β ι : Type*} (F : β → Submodule ℂ (ι → ℂ)) : Submodule ℂ (β × ι → ℂ) :=
  ⨅ i, (F i).comap (LinearMap.funLeft ℂ ℂ (Prod.mk i))

/-- The product of two subspaces, in the disjoint union of the coordinates. -/
def pairSubspace {ι κ : Type*} (W : Submodule ℂ (ι → ℂ)) (U : Submodule ℂ (κ → ℂ)) :
    Submodule ℂ (ι ⊕ κ → ℂ) :=
  W.comap (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ U.comap (LinearMap.funLeft ℂ ℂ Sum.inr)

/-- The vectors in the coordinates of degree `r`. -/
def gradePiece {ι : Type*} {D : ℕ} (deg : ι → ZMod D) (r : ZMod D) : Submodule ℂ (ι → ℂ) :=
  ⨅ (i) (_ : deg i ≠ r), LinearMap.ker (LinearMap.proj i)

/-- The span of the cells of signed content at least `c`. -/
def levelSpan {V : Type*} [AddCommGroup V] [Module ℂ V] (μ : YoungDiagram) (σ : ℤ)
    (b : μ.cells → V) (c : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ (b '' {p | c ≤ σ * content p.1})

/-- The level flags of `(a, η)`: the tuples of the spans of the levels `σ c`, `c` the content, of
the bases in which the pair follows the pattern of `μ` up to higher levels, a cell of content `c`
lying in `G c`. -/
def levelFlags {ι : Type} (μ : YoungDiagram) (σ : ℤ) (G : ℤ → Submodule ℂ (ι → ℂ))
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) : Set (Submodule ℂ (μ.cells × ι → ℂ)) :=
  {P | ∃ b : Basis μ.cells ℂ (ι → ℂ),
    (∀ p : μ.cells, b p ∈ G (content p.1)) ∧
    (∀ p : μ.cells,
      a (b p) - goodNext μ b p ∈ levelSpan μ σ b (σ * (content p.1 - 1) + 1)) ∧
    (∀ p : μ.cells, 0 ≤ σ * content p.1 → η (b p) = diagValue p.1) ∧
    P = tupleSubspace fun q : μ.cells => levelSpan μ σ b (σ * content q.1)}

end SkeinStructure.PlaneCurve

end
