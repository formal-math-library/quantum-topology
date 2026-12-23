/-
The nerve of the opposite of the category of objects of the n-fold simplex category over one of
them.
-/
import Canon.InfinityCat.DeltaAlgebra

/-!
# Grids in a product of simplices

The objects of `Δⁿ` over `I = ([i₁], …, [iₙ])` are the *grids* in the product of the ordinals
`[i₁], …, [iₙ]`: families of `n` chains, one of elements of each of them.  The morphisms restrict
the chains.  This file describes the vertices of the nerve of the opposite of the category of grids
and the maps that its edges are.

## Main definitions and results

* `PrTensor.gridChain`, `PrTensor.gridMap`: the chains of a vertex and the maps of an edge.
* `PrTensor.gridVertex`, `PrTensor.exists_gridVertex_eq`: the vertex of a grid, and there are no
  others.
-/

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat

namespace PrTensor

variable {n : ℕ} {I : Fin n → SimplexCategory}

section

/-- The shape of a grid: the ordinals that index its chains. -/
def gridShape (s : (NDelta.over.{u} I) _⦋0⦌) : Fin n → SimplexCategory :=
  (nerveEquiv s).unop.left.shape

/-- The `i`-th chain of a grid. -/
def gridChain (s : (NDelta.over.{u} I) _⦋0⦌) (i : Fin n) :
    Fin ((gridShape s i).len + 1) →o Fin ((I i).len + 1) :=
  ((nerveEquiv s).unop.hom i).toOrderHom

variable {s s' s'' : (NDelta.over.{u} I) _⦋0⦌}

/-- The monotone map, from the positions in the `i`-th chain of the second grid to those in that of
the first one, that an edge of the nerve is. -/
def gridMap (e : Edge s s') (i : Fin n) :
    Fin ((gridShape s' i).len + 1) →o Fin ((gridShape s i).len + 1) :=
  ((nerve.homEquiv e).unop.left i).toOrderHom

/-- An edge of the nerve restricts the chains of the first grid to those of the second one. -/
theorem gridChain_comp (e : Edge s s') (i : Fin n) :
    (gridChain s i).comp (gridMap e i) = gridChain s' i :=
  congrArg (fun f : (nerveEquiv s').unop.left ⟶ DeltaN.of I => (f i).toOrderHom)
    (Over.w (nerve.homEquiv e).unop)

/-- A triangle of the nerve is a composite of restrictions. -/
theorem gridMap_comp {e : Edge s s'} {f : Edge s' s''} {g : Edge s s''}
    (t : Edge.CompStruct e f g) (i : Fin n) : (gridMap e i).comp (gridMap f i) = gridMap g i :=
  congrArg (fun f : nerveEquiv s ⟶ nerveEquiv s'' => (f.unop.left i).toOrderHom)
    (nerve.homEquiv_comp t)

end

section

variable {r : Fin n → ℕ}

/-- A grid as an object over `I`. -/
abbrev gridOver (x : ∀ i, Fin (r i + 1) →o Fin ((I i).len + 1)) : Over (DeltaN.of.{u} I) :=
  Over.mk (Y := DeltaN.of fun i => ⦋r i⦌) fun i => SimplexCategory.Hom.mk (x i)

/-- The vertex of the nerve that a grid is. -/
def gridVertex (x : ∀ i, Fin (r i + 1) →o Fin ((I i).len + 1)) : (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op (gridOver x))

/-- Every vertex of the nerve is a grid. -/
theorem exists_gridVertex_eq (s : (NDelta.over.{u} I) _⦋0⦌) :
    ∃ (r : Fin n → ℕ) (x : ∀ i, Fin (r i + 1) →o Fin ((I i).len + 1)), gridVertex x = s := by
  obtain ⟨⟨⟨⟨a⟩, b, f⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  exact ⟨fun i => (a i).len, fun i => (f i).toOrderHom, rfl⟩

end

end PrTensor
