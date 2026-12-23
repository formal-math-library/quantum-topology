import Canon.AlgebraicSet.Curve
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves

/-!
# Bundles on a curve in terms of a Borel subgroup

A torsor under a split reductive group on a curve has a point over the field of functions that
becomes regular at each place after a translation by a point of a Borel subgroup over this field.
The parts of these points in the torus give the degree of each character.

## Main definitions

* `HopfAlgebra.CellDatum.BorelForm`: points of a Borel subgroup at the places.
* `HopfAlgebra.CellDatum.BorelForm.degree`: their degrees.
* `HopfAlgebra.CellDatum.FundamentalRep`: coordinates in a representation whose highest weight is
  orthogonal to all simple coroots but one.
* `HopfAlgebra.CellDatum.weightMatrix`: the simple roots in terms of these highest weights.
-/

noncomputable section

universe u

open AlgebraicSet CurveField
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H : Type u} (F : Type u) {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] (D : CellDatum k H ι X Y)
  (b : D.P.Base)

/-- Points of a Borel subgroup over a field of functions, one for each place and almost all of them
trivial. -/
structure BorelForm where
  /-- The unipotent parts. -/
  unipotent : Place k F → Points k H F
  /-- The parts in the torus. -/
  torus : Place k F → Multiplicative X →* F
  unipotent_mem : ∀ x, unipotent x ∈ D.rootSubgroup {i | b.IsPos i}
  finite_unipotent : {x | unipotent x ≠ 1}.Finite
  finite_torus : {x | torus x ≠ 1}.Finite

variable {F D b}

/-- The point at a place. -/
def BorelForm.point (β : D.BorelForm F b) (x : Place k F) : Points k H F :=
  β.unipotent x * D.tor (β.torus x)

/-- The degrees of the lines of the characters, for an algebraically closed field `k`. Over another
field the order at a place would be multiplied by the degree of the residue field over `k`; this
factor is left out here. -/
def BorelForm.degree (β : D.BorelForm F b) : X →+ ℤ where
  toFun χ := -∑ᶠ x, ord x (β.torus x (ofAdd χ))
  map_zero' := by simp
  map_add' χ χ' := by
    have h (χ : X) : (Function.support fun x ↦ ord x (β.torus x (ofAdd χ))).Finite :=
      β.finite_torus.subset fun x hx h ↦ hx (by simp [h])
    have h0 x (χ : X) : β.torus x (ofAdd χ) ≠ 0 := ((β.torus x).toHomUnits (ofAdd χ)).ne_zero
    rw [← neg_add, ← finsum_add_distrib (h χ) (h χ')]
    simp only [ofAdd_add, map_mul, ord_mul _ (h0 _ _) (h0 _ _)]

variable (D b) in
/-- A representation in coordinates by weights, the first of which is the highest. It is orthogonal
to all simple coroots but one, and a multiple of it is a sum of roots. -/
structure FundamentalRep (i : ι) (n : ℕ) where
  /-- The matrix of coefficients. -/
  c : Fin (n + 1) → Fin (n + 1) → H
  /-- The weights. -/
  weight : Fin (n + 1) → X
  isComatrix : FDComod.IsComatrix (k := k) c
  torus_c : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (weight p) 1 else 0
  coroot'_pos : 0 < D.P.coroot' i (weight 0)
  coroot'_eq_zero : ∀ j ∈ b.support, j ≠ i → D.P.coroot' j (weight 0) = 0
  exists_eq_add : ∀ p ≠ 0, ∃ m : ι → ℕ, 0 < m i ∧
    weight 0 = weight p + ∑ j ∈ b.support, m j • D.P.root j
  exists_nsmul_mem : ∃ N : ℕ, 0 < N ∧ N • weight 0 ∈ AddSubgroup.closure (Set.range D.P.root)

/-- The simple roots in terms of the highest weights of representations for all of them: the root
`i` is the sum over `j` of the highest weight of `V j` times the entry at `i` and `j`. -/
def weightMatrix {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
    (i j : b.support) : ℚ :=
  D.P.coroot' j (D.P.root i) / D.P.coroot' j ((V j).weight 0)

end HopfAlgebra.CellDatum

end
