import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Bending
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Grid

/-!
# The cabled clasp in the Temperley–Lieb category

The clasp of a doubled diagram, with `j` parallels of each strand, as an endomorphism of `j + j`
points: nested cups in the middle, the two grids of crossings, nested caps in the middle.

## Main definitions

* `Canon.WhiteheadDouble.claspTangle`
-/

noncomputable section

namespace Canon.WhiteheadDouble

open CategoryTheory

variable {R : Type*} [CommRing R] (a b d : R)

/-- A crossing of the lines `i` and `i + 1` of `m` as a combination of the two smoothings; for
`σ` false the strand from the lower left is the upper one. -/
def crossingAt (σ : Bool) (m i : ℕ) : TLCat.of d m ⟶ TLCat.of d m :=
  if h : i < m - 1 then
    (if σ then b else a) • 𝟙 (TLCat.of d m) +
      (if σ then a else b) • TL.diagram d (PlanarMatching.capCup ⟨i, h⟩)
  else 𝟙 _

/-- The crossings at the lines `l`, the first one lowest. -/
def crossingWord (σ : Bool) (m : ℕ) (l : List ℕ) : TLCat.of d m ⟶ TLCat.of d m :=
  l.foldr (fun i f => crossingAt a b d σ m i ≫ f) (𝟙 _)

/-- The lines of the crossings of a grid of `j` parallels with `j` parallels, counted from the
left, from the bottom up. -/
def gridLines (j : ℕ) : List ℕ :=
  (CableFormula.gridLetters j j).map fun i => j + j - 2 - i

/-- Nested cups in the middle of `j + j` points. -/
def middleCup (j : ℕ) : PlanarMatching (j + 0 + j) (j + (j + j) + j) :=
  ((PlanarMatching.id j).tensor (PlanarMatching.nestedCup j)).tensor (PlanarMatching.id j)

/-- The clasp of `j` parallels: cups, two grids of crossings, caps. -/
def claspTangle (σ : Bool) (j : ℕ) : TLCat.of d (j + 0 + j) ⟶ TLCat.of d (j + 0 + j) :=
  TL.diagram d (middleCup j) ≫
    crossingWord a b d σ (j + (j + j) + j) (gridLines j ++ (gridLines j).map (j + j + ·)) ≫
      TL.diagram d (middleCup j).reflect

end Canon.WhiteheadDouble
