import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.AvoidedSets
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.EquivariantImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.EquivariantSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitExponentials
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SeparatedOrbits
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts

/-!
# The Whittaker crystal of `1` is a `!` image

The `!` image of the exponential on the orbit of `1` is equivariant, and its values at the other
dominant coweights vanish, as these do not lie in the closure of the orbit.  So it vanishes off the
orbit: it is the Whittaker crystal.

## Main results

* `SatakeTheory.OneLabel.IsEquivalenceOnto.isUniversalArrowTo_inv`: isomorphisms are universal arrows.
* `SatakeTheory.MainEquivalence.IsWhittakerCrystal.exists_isUniversalArrowTo_zero`
-/

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open SSet (hoObj)
open scoped Simplicial

/-- An isomorphism from an object to a value of a functor is a universal arrow, if the functor is
fully faithful on a class of objects with the value and the end of a universal arrow. -/
theorem SatakeTheory.OneLabel.IsEquivalenceOnto.isUniversalArrowTo_inv {A B : Type*} [Category* A]
    [Category* B] {F : A ⥤ B} {Z : ObjectProperty A} {L : ObjectProperty B}
    (hF : IsEquivalenceOnto F Z L) {M : B} {Y W : A} (hY : Z Y) (hW : Z W) {η : M ⟶ F.obj Y}
    (hη : F.IsUniversalArrowTo η) (i : F.obj W ≅ M) : F.IsUniversalArrowTo i.inv := by
  obtain ⟨φ, hφ⟩ := (hη W).2 i.inv
  obtain ⟨ψ, hψ⟩ := (hF.bijective hW hY).2 (i.hom ≫ η)
  dsimp only at hφ
  have : IsIso φ := ⟨ψ, (hη Y).1 (by simp [reassoc_of% hφ, hψ]),
    (hF.bijective hW hW).1 (by simp [hφ, hψ])⟩
  exact hφ ▸ (Functor.IsUniversalArrowTo.postcomp_iff φ η).2 hη

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hpos hlpos in
/-- **The Whittaker crystal of `1` is the `!` image of the exponential** on the orbit of `1`. -/
theorem IsWhittakerCrystal.exists_isUniversalArrowTo_zero
    {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) 0 W) :
    ∃ η : orbitExponential D b ((toSheafColours _).obj (hoObj e₀)) 0 ⟶
        (colourPullback (deRhamMap (orbitPoint D b b.height (0 : X →+ ℤ)))).obj W,
      (colourPullback (deRhamMap (orbitPoint D b b.height (0 : X →+ ℤ)))).IsUniversalArrowTo η := by
  have he := isCharacterSheaf he₀
  obtain ⟨Y, η, hη⟩ := exists_isUniversalArrowTo_orbitExponential hH (P := P) (D := D) (b := b)
    he₀ (0 : X →+ ℤ)
  have hY := (isEquivariantCrystal_of_isUniversalArrowTo hH R hroot hev htor hlpos he hη
    fun i hi => by simp).zeroColours hH R hroot hev htor hlpos he (κ := 0) fun ν hν hν0 => by
      obtain ⟨S, O, hS, hS', h₀, hO⟩ := exists_cutOut_orbitPoint_zero hH hev htor hpos
        ((BorelTorus.isDominant_iff hev hpos).2 hν) hν0
      refine (isZero_colourPullback_iff _).2 (zeroColours_of_isReduced ?_
        (zeroColours_of_isUniversalArrowTo hS hS' h₀ hη))
      rintro _ ⟨(A : CommAlgCat k), rfl⟩ hA
      exact hS.mem_open_of_hom ((LoopFamily.ofGround _).point.map
        (CommAlgCat.ofHom (Algebra.ofId k A) : CommAlgCat.of k k ⟶ A))
        (inferInstanceAs (IsReduced k)) hA hO
  obtain ⟨i⟩ := hW.nonempty_iso
  exact ⟨i.inv, (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos
    (0 : X →+ ℤ)).isUniversalArrowTo_inv hY hW.zeroColours hη i⟩

end SatakeTheory.MainEquivalence
