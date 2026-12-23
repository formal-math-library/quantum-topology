import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Pointing
import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# Pointings are 1-cells of a lax slice

The proofs about framed field theories use pointings: for points `p : a ⟶ b` and `q : a ⟶ c` of two
objects of a bicategory, a pointing of `f : b ⟶ c` is a 2-cell from `q` to the composite of `p` and
`f`. In the opposite bicategory the points are the objects of the official lax slice over `a`, and
the pointings are its 1-cells.

## Main definitions

* `Published3.Links.Pointing.slicePoint`: a point as an object of the lax slice.
* `Published3.Links.Pointing.sliceEquiv`: the 1-cells of the lax slice are the 1-morphisms with a
  pointing.

## Main results

* `Published3.Links.Pointing.eq_moveTo_iff`: moved pointings are the 2-cells of the lax slice.
* `Published3.Links.Pointing.sliceEquiv_compPointing`: pointings compose as in the lax slice.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Bicategory.Opposite
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.FFT

universe u

noncomputable section

namespace Published3.Links.Pointing

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}
  {p : MarkedArr h a b} {q : MarkedArr h a c} {r : MarkedArr h a d}

/-- A point as an object of the lax slice of the opposite bicategory. -/
def slicePoint (p : MarkedArr h a b) : Bicategory.LaxSlice (op a) :=
  ⟨op b, Quiver.Hom.op (show a ⟶ b from p)⟩

/-- **Pointings.** A 1-morphism with a pointing is a 1-cell of the lax slice. -/
def sliceEquiv (p : MarkedArr h a b) (q : MarkedArr h a c) :
    (Σ f : MarkedArr h b c, Pointing p q f) ≃
      Bicategory.LaxSlice.Hom (slicePoint q) (slicePoint p) where
  toFun x := ⟨Quiver.Hom.op (show b ⟶ c from x.1), op2 x.2⟩
  invFun F := ⟨F.map.unop, F.cell.unop2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Moved pointings.** A pointing is another one moved along a 2-cell exactly when the 2-cell is
one of the lax slice. -/
theorem eq_moveTo_iff {f f' : MarkedArr h b c} (π : Pointing p q f) (π' : Pointing p q f')
    (φ : f.point ⟶ f'.point) :
    π' = moveTo π φ ↔ ∃ Φ : Bicategory.LaxSlice.Hom₂ (sliceEquiv p q ⟨f, π⟩)
      (sliceEquiv p q ⟨f', π'⟩), Φ.cell.unop2 = φ := by
  constructor
  · rintro rfl
    exact ⟨⟨op2 φ, rfl⟩, rfl⟩
  · rintro ⟨Φ, rfl⟩
    exact (congrArg Hom2.unop2 Φ.w).symm

/-- **Composites.** Pointings compose as the 1-cells of the lax slice. -/
theorem sliceEquiv_compPointing {f : MarkedArr h b c} {g : MarkedArr h c d} (π : Pointing p q f)
    (π' : Pointing q r g) :
    sliceEquiv p r ⟨compArr f g, compPointing π π'⟩ =
      (show slicePoint r ⟶ slicePoint q from sliceEquiv q r ⟨g, π'⟩) ≫
        (show slicePoint q ⟶ slicePoint p from sliceEquiv p q ⟨f, π⟩) :=
  rfl

end Published3.Links.Pointing
