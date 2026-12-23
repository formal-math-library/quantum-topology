import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.LineImages.EquivalentImages
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerCharts

/-!
# Orbit integrals as direct images of crystals on lattices

The integral of a crystal over an orbit that is translated by a loop is the direct image of a
crystal on lattices with parameters, along a proper projection.

## Main results

* `SatakeTheory.MainEquivalence.isDirectImageAt_universalOrbitPoint`: direct images along an orbit, at
  its universal point.
* `SatakeTheory.MainEquivalence.exists_orbitCrystal`: the crystal on lattices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Direct images along an orbit** at its universal point. -/
theorem isDirectImageAt_universalOrbitPoint (b : D.P.Base) (m : ι → ℤ) (ν : X →+ ℤ)
    (S : CommAlgCat.{u} k) [Algebra.Smooth k S] :
    IsDirectImageAt (colourPullback (deRhamMap (affineTowerSpread
        (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S)))
          (Finite.equivFin (D.OrbitIndex b m ν)))) ⋙ towerImage _ _)
      (universalPoint S) (universalOrbitPoint D b m ν S) (orbitConstants D b m ν S).hom
      (2 * Nat.card (D.OrbitIndex b m ν)) := by
  let Z := ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S))
  let v := universalOrbitPoint D b m ν S
  let c := orbitConstants D b m ν S
  let f : universalPoint S ⟶ v.snd := ⟨c, Category.comp_id (testHom c)⟩
  have hX (i) : v.fst.2.hom (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ i
  have hb : Function.Bijective (MvPolynomial.aevalTower c.hom fun i => v.fst.2.hom (.X i)) := by
    have h : (MvPolynomial.aevalTower c.hom fun i => v.fst.2.hom (.X i)).toRingHom = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun a => MvPolynomial.aevalTower_C _ _ _)
        fun i => (MvPolynomial.aevalTower_X _ _ _).trans (hX i)
    exact (congrArg (fun t : _ →+* _ => Function.Bijective t) h).mpr Function.bijective_id
  exact isDirectImageAt_affineTowerSpread (Finite.equivFin (D.OrbitIndex b m ν)) f (φ := c)
    (hφ := IsHomLift.map Z.p f) hb

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X]
  [D.P.IsReduced] (hH : IsReductive k H) {P : BorelTorus k H X} (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l) {ν : X →+ ℤ}
  {R S : CommAlgCat.{u} k} [Algebra.Smooth k S] (φ : R ⟶ S) (u : LoopGroup k H S)
  {G : StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)} {A : Type u} [CommRing A]
  [Algebra k A] (γ : A →ₐ[k] End G)

include hH hroot hev htor hlpos hm

/-- **Orbit integrals as direct images.** The integral of a crystal over an orbit translated by a
loop is the direct image of a crystal on lattices, which at each loop is the value of the crystal at
the translated loop, multiplied with a constant crystal. -/
theorem exists_orbitCrystal {ρ : MatrixRealisation k H} {N : ℕ}
    (hN : OneLabel.HasLevel ρ N (D.orbitPoint b m ν k)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme S)) (ε : A →ₐ[k] End E)
      (V : SchemeCrystals (testScheme S)) (δ : A →ₐ[k] End V)
      (η : E ⟶ (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme S))).obj V)
      (e : (chartComplex (universalPoint S)).obj V ≅
        ((directImage (orbitConstants D b m ν S).hom).obj
          ((chartComplex (translatedOrbit D b m ν φ u)).obj G))⟦(2 * Nat.card
            (D.OrbitIndex b m ν) : ℤ)⟧),
      (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme S))).IsUniversalArrowTo η ∧
      (∀ a, ε a ≫ η = η ≫ (schemeInverse (snd _ _)).map (δ a)) ∧
      (∀ a, (chartComplex (universalPoint S)).map (δ a) ≫ e.hom = e.hom ≫
        ((directImage (orbitConstants D b m ν S).hom).map
          ((chartComplex (translatedOrbit D b m ν φ u)).map (γ a)))⟦(2 * Nat.card
            (D.OrbitIndex b m ν) : ℤ)⟧' ) ∧
      LanglandsTheory.vanishesOff _
        ((fst (ρ.latticeAmbient N k) (testScheme S)).left ⁻¹' latticeLocus ρ N N) E ∧
      ∀ (B C : CommAlgCat.{u} k) (g : LoopGroup k H B) (hg : OneLabel.HasLevel ρ N g) (r : B ⟶ C)
        (s : S ⟶ C),
        IsMultipleBy (colourPullback ((Prestack.schemeDeRham k).map (testHom r)))
          (fun a => (toSheafColours _).map
            ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
          (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (φ ≫ s)
            (pointsMap k H (mapCoeffAlgHom s.hom) u *
              pointsMap k H (mapCoeffAlgHom r.hom) g))).map (γ a))) := by
  have : (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme S))).p.Faithful :=
    inferInstanceAs (CategoryOfElements.π _).Faithful
  have h := isDirectImageAt_universalOrbitPoint (D := D) b m ν S
  obtain ⟨J, ⟨eJ⟩, ⟨i⟩⟩ := h
  have h := (hasDirectImage_orbitPoint hH F hroot hev htor hlpos hm ν _).comap (coloursPull _)
    (coloursPull _) eJ
  exact exists_orbitCrystal_of_hasDirectImage hH F hroot hev htor hlpos hm φ u γ h i hN

end SatakeTheory.MainEquivalence

end
