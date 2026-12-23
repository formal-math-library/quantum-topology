import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistExponential
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LoopImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Images of the exponentials on the Whittaker orbits

The exponential of the character on the orbit of `t ^ ν` has unit values.  So it has a universal
arrow to inverse image from the affine Grassmannian: its `!` image.

## Main definitions and results

* `SatakeTheory.MainEquivalence.orbitExponential`
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_orbitExponential`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsSpectral
  LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open Multiplicative (ofAdd)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {X ι : Type u}
  [AddCommGroup X]

/-- The exponential of the character on the orbit of `t ^ ν`. -/
abbrev orbitExponential (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
    (e : sheafColours (affineLine k).deRham) (ν : X →+ ℤ) :
    sheafColours (orbitSpace D b b.height ν).deRham :=
  (colourPullback (deRhamMap (functionMap (D.orbitCharacter b b.height ν k)))).obj e

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)}
  {b : D.P.Base}

include hH P in
/-- **The exponentials on the orbits have `!` images** on the affine Grassmannian. -/
theorem exists_isUniversalArrowTo_orbitExponential
    {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
    (ν : X →+ ℤ) : ∃ (W : sheafColours (framedChains k H 1).deRham)
      (η : orbitExponential D b ((toSheafColours _).obj (hoObj e₀)) ν ⟶
        (colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj W),
      (colourPullback (deRhamMap (orbitPoint D b b.height ν))).IsUniversalArrowTo η := by
  let A : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b b.height ν) k)
  let c := deRhamMap (functionMap (A := A) (D.orbitCharacter b b.height ν k))
  have : Algebra.Smooth k A := ⟨inferInstance, inferInstance⟩
  obtain ⟨W, η, hη⟩ := exists_isUniversalArrowTo_ofLoop hH (P := P) (A := A)
    (D.orbitLoop b b.height ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν)))
    (M := (Prestack.underlyingPullback c).app _ e₀) fun y =>
      Prestack.nonempty_iso_value_structureSheaf_of_isFrame y fun M hM j =>
        he₀.1.exists_isFrame_pullback c y M hM j
  exact ⟨W, ((toSheafColoursIso c).app _).inv ≫ η,
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hη⟩

end SatakeTheory.MainEquivalence

end
