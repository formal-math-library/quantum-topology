import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule

/-!
# The degrees of the values of a crystal on the affine Grassmannian

## Main definitions

* `SatakeTheory.MainEquivalence.IsUnitIn`: a crystal over the spectrum of the ground field is the unit
  in one degree.
* `SatakeTheory.MainEquivalence.pointDegrees`: the degrees in which such a crystal has cohomology.
* `SatakeTheory.MainEquivalence.orbitDegrees`: those of the value at `t ^ ν`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsSpectral
  HopfAlgebra SatakeTheory.OneLabel
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- A crystal over the spectrum of the ground field is the unit in the degree `n`. -/
def IsUnitIn (n : ℤ) (N : sheafColours (ClassicalPrestack.base k).deRham) : Prop :=
  ∃ M : StableHomotopy (Prestack.isStableCategory_qcoh (ClassicalPrestack.base k).deRham),
    Nonempty ((toSheafColours _).obj M ≅ N) ∧
      Nonempty ((toSheafColours _).obj (M⟦n⟧ : StableHomotopy _) ≅ 𝟙_ _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The degrees in which a crystal over the spectrum of the ground field has cohomology. -/
def pointDegrees (N : sheafColours (ClassicalPrestack.base k).deRham) : Set ℤ :=
  have : Algebra.Smooth k ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) :=
    inferInstanceAs (Algebra.Smooth k k)
  {n | ∃ M : StableHomotopy (Prestack.isStableCategory_qcoh (ClassicalPrestack.base k).deRham),
    Nonempty ((toSheafColours _).obj M ≅ N) ∧ ¬ IsZero
      ((CoarseFunctor.Joint.chartModule (X := ClassicalPrestack.base k) (CommAlgCat.of k k)).obj
        (M⟦n⟧))}

variable [IsAlgClosed k] {H X ι : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The degrees of the cohomology at `t ^ ν`, counted from `⟨2 ρ, ν⟩`. -/
def orbitDegrees (P : BorelTorus k H X) (D : CellDatum k H ι X (X →+ ℤ))
    (W : sheafColours (framedChains k H 1).deRham) (ν : X →+ ℤ) : Set ℤ :=
  {n | n + ν P.twoRho ∈ pointDegrees (loopValue W (D.tpow (ofAdd ν)))}

end SatakeTheory.MainEquivalence

end
