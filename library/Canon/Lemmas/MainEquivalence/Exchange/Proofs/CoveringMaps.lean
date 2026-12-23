import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# Inverse images along maps that reach all points

A crystal on a scheme is zero if its inverse images along a jointly surjective family of maps are.
On smooth affine schemes crystals are complexes of modules over the differential operators.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_forall_inverseImage`: crystals.
* `SatakeTheory.MainEquivalence.isZero_of_derivedPullback`: complexes of modules.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.Prestack AlgebraicGeometry
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Inverse images along a jointly surjective family detect zero crystals.** -/
theorem isZero_of_forall_inverseImage {X : Over (Spec (CommRingCat.of k))}
    [LocallyOfFinitePresentation X.hom] {ι : Type*} {Z : ι → Over (Spec (CommRingCat.of k))}
    (g : ∀ i, Z i ⟶ X) (hg : ∀ x : X.left, ∃ i z, (g i).left z = x)
    {M : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hM : ∀ i, IsZero ((sheafPullback ((schemeDeRham k).map (g i))).obj M)) : IsZero M := by
  let V := (schemeDeRham k).obj X
  have := quasicategory_dgAlgebra k
  have hz {S T : Prestack k} (φ : S ⟶ T) {N : qcohHo.obj (op T)} (hN : IsZero N) :
      IsZero ((sheafPullback φ).obj N) := by
    obtain ⟨_, _, _, _, _, _, -, hφ, -⟩ := exists_triangulated_qcohHo (k := k)
    have := hφ φ
    exact (qcohHo.map φ.op).toFunctor.map_isZero hN
  have h : IsZero ((sheafPullback (fibreProduct.fst (𝟙 V) (𝟙 V))).obj M) := by
    refine isZero_of_pullback_mapLeft_schemeDeRham g hg (𝟙 V) (𝟙 V)
      (fun T => isStableCategory_qcoh T) (fun T => (qcoh_stable_cocomplete
        (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
        (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange T).2.2) _
      fun i => (hz (fibreProduct.fst _ (𝟙 V)) (hM i)).of_iso (eqToIso ?_)
    have e := congrArg (fun f => (sheafPullback f).obj M)
      (fibreProduct.mapLeft_fst (g := 𝟙 V) (f' := 𝟙 V) ((schemeDeRham k).map (g i)) rfl)
    rwa [sheafPullback_comp, sheafPullback_comp] at e
  let s : V ⟶ fibreProduct (𝟙 V) (𝟙 V) := fibreProduct.lift (𝟙 V) (𝟙 V) rfl
  have e := congrArg (fun f => (sheafPullback f).obj M)
    (show s ≫ fibreProduct.fst (𝟙 V) (𝟙 V) = 𝟙 V from fibreProduct.lift_fst _ _ _)
  rw [sheafPullback_comp, sheafPullback_id] at e
  exact (hz s h).of_iso (eqToIso e.symm)

/-- **A complex over the operators is zero if its inverse images are**, along maps that reach all
points. -/
theorem isZero_of_derivedPullback [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (h : ∀ p : PrimeSpectrum R, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B)
      (_ : Algebra.Smooth k B) (f : R →ₐ[k] B), p ∈ Set.range (PrimeSpectrum.comap f.toRingHom) ∧
        IsZero ((derivedPullback f).obj M)) : IsZero M := by
  choose B _ _ _ f hp hM using h
  let X := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))
  have : LocallyOfFinitePresentation X.hom := HasRingHomProperty.Spec_iff.2
    (RingHom.finitePresentation_algebraMap.2 (inferInstance : Algebra.FinitePresentation k R))
  refine IsZero.of_full_of_faithful_of_isZero (crystal k R) M
    (isZero_of_forall_inverseImage (X := X)
      (fun p => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (f p)).op)
      (fun p => ⟨p, hp p⟩) fun p => IsZero.of_iso ?_
        ((derivedPullbackCompCrystal (f p)).symm.app M))
  exact IsZero.of_full_of_faithful_of_isZero (crystal k (B p)).inv _
    ((hM p).of_iso ((crystal k (B p)).asEquivalence.unitIso.symm.app _))

end SatakeTheory.MainEquivalence

end
