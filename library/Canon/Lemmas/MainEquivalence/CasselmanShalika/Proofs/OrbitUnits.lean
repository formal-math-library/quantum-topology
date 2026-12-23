import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitIntegrals
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerUnits

/-!
# Integrals of the unit over an orbit of loops

The integral of the unit over the orbit of a power of `t`, an affine space of dimension `d`, is the
unit in degree `-2 d`.

## Main result

* `SatakeTheory.MainEquivalence.isUnitIn_of_isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.OneLabel MonoidalCategory
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap base)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {m : ι → ℤ}
  (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)

include hH hroot hev htor hlpos hm

/-- **The integral of the unit over an orbit.** -/
theorem isUnitIn_of_isUniversalArrowTo {ν : X →+ ℤ} {C : sheafColours (framedChains k H 1).deRham}
    (hC : zeroColours (avoiding _ {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)}) C)
    (i : (colourPullback (deRhamMap (orbitPoint D b m ν))).obj C ≅ 𝟙_ _)
    {E : sheafColours (base k).deRham}
    {u : C ⟶ (colourPullback (deRhamMap (framedChains k H 1).toFinal)).obj E}
    (hu : (colourPullback (deRhamMap (framedChains k H 1).toFinal)).IsUniversalArrowTo u) :
    IsUnitIn (-2 * Nat.card (D.OrbitIndex b m ν)) E := by
  obtain ⟨e⟩ := nonempty_iso_towerImage hH R hroot hev htor hlpos hm hC hu
  obtain ⟨L, ⟨M, ⟨q⟩, hM⟩, h⟩ :=
    exists_isUnitIn_towerImage (k := k) (Nat.card (D.OrbitIndex b m ν))
  obtain ⟨l⟩ := h (𝟙_ _)
  let S := colourPullback (deRhamMap (affineTowerSpread (base k)
    (Finite.equivFin (D.OrbitIndex b m ν))))
  let F := colourPullback (deRhamMap (prodFst (orbitSpace D b m ν) (base k)))
  let i₁ := eqToIso (colourPullback_obj_eq (deRhamMap_timesMap _ _) C) ≪≫ F.mapIso i ≪≫
    (Functor.Monoidal.εIso F).symm
  exact ⟨M, ⟨q ≪≫ (e ≪≫ (towerImage (base k) _).mapIso (S.mapIso i₁ ≪≫
    (Functor.Monoidal.εIso S).symm ≪≫ Functor.Monoidal.εIso _) ≪≫ l ≪≫ λ_ L).symm⟩, hM⟩

end SatakeTheory.MainEquivalence

end
