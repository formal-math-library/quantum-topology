import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.OpenRestriction

/-!
# Covectors lie over the support

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.not_isZero`: the crystal zero has no covectors.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.range_subset`: the covectors of a crystal without
  values off a closed subset lie over this subset.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry LanglandsTheory
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A]

/-- **The crystal zero has no covectors.** -/
theorem IsCharacteristic.not_isZero {X : ClassicalPrestack k}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {α : A →ₐ[k] End F} {x : X.obj}
    [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} (h : IsCharacteristic α χ ξ) :
    ¬ IsZero F := fun hF => by
  obtain ⟨w, _, n, c, g, i, -, h⟩ := h
  have hs : Subsingleton ((chartModule w).obj (F⟦i⟧)) := ModuleCat.isZero_iff_subsingleton.1
    ((chartModule w).map_isZero ((shiftFunctor _ i).map_isZero hF))
  let := coefficientModule (chartAction α w i)
  exact (DifferentialFrame.characteristicPrimes_eq_empty_iff.2 hs).le h

variable [IsNoetherianRing A] {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  [IsSeparated Y.hom] {G : Crystals ((Scheme.schemePoints (.of k)).obj Y)}
  {α : A →ₐ[k] End G} {K : CommAlgCat.{u} k} [IsDomain K] {χ : A →ₐ[k] K}
  {y : ((Scheme.schemePoints (.of k)).obj Y).obj K} {ξ : FunctorCovector y}

/-- **Covectors lie over the support**: if a crystal has no values at the field points off a closed
subset, its covectors over fields lie over this subset. -/
theorem IsCharacteristic.range_subset (hK : IsField K) {S : Set Y.left} (hS : IsClosed S)
    (hG : vanishesOff Y S G)
    (h : IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (.of k)).obj Y))
      (x := (⟨K, y⟩ : ((Scheme.schemePoints (.of k)).obj Y).Elements)) α χ ξ) :
    Set.range (Over.Hom.left (y : (algSpec (CommRingCat.of k)).obj (op K) ⟶ Y)) ⊆ S := by
  by_contra hy
  let O : Y.left.Opens := ⟨Sᶜ, hS.isOpen_compl⟩
  let U : Over (Spec (CommRingCat.of k)) := Over.mk (O.ι ≫ Y.hom)
  let j : U ⟶ Y := Over.homMk O.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  have : IsSeparated U.hom := inferInstanceAs (IsSeparated (O.ι ≫ Y.hom))
  have : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType (O.ι ≫ Y.hom))
  have hU : IsZero ((inverse ((Scheme.schemePoints (.of k)).map j)).obj G) :=
    isZero_of_forall_fieldBound _ fun m R p hp hR n _ =>
      vanishesOff_sheafPullback j hG R p hp hR (fun x _ hx => x.2 hx) n
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Set.not_subset.1 hy
  have : Subsingleton (PrimeSpectrum K) :=
    let := hK.toField
    inferInstance
  obtain ⟨y', hy'⟩ := exists_factor_of_isOpenImmersion j y (by
    rintro _ ⟨q, rfl⟩
    obtain rfl : q = p := Subsingleton.elim (α := PrimeSpectrum K) q p
    exact ⟨⟨_, hp⟩, rfl⟩)
  let y' : ((Scheme.schemePoints (.of k)).obj U).obj K := y'
  exact ((isCharacteristic_comap_iff_of_smooth hK χ j α (x := y') hy' ξ).2 h).not_isZero hU

end SatakeTheory.CoarseFunctor.Joint

end
