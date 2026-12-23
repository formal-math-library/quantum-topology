import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitMultiples
import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage

/-!
# Orbit integrals as direct images

The integral of a crystal over an orbit that is translated by a loop is the direct image of a
crystal on lattices with parameters, along a proper projection.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitArrow`: a crystal on the affine Grassmannian with the
  integral as its direct image.
* `SatakeTheory.MainEquivalence.exists_orbitCrystal_of_hasDirectImage`: a crystal on lattices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry LanglandsTheory
  MonoidalCategory CartesianMonoidalCategory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- The level of the points of an orbit. -/
theorem lineLevel_orbitPoint {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
    {m : ι → ℤ} {ν : Y} {ρ : MatrixRealisation k H} {N : ℕ}
    (hN : OneLabel.HasLevel ρ N (D.orbitPoint b m ν k)) (z : (orbitSpace D b m ν).obj) :
    lineLevel ρ N ((orbitPoint D b m ν).obj z) :=
  hN.push z.2

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l) {ν : X →+ ℤ}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R S : CommAlgCat.{u} k} [Algebra.Smooth k S] (φ : R ⟶ S) (u : LoopGroup k H S)
  {G : StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)} {A : Type u} [CommRing A]
  [Algebra k A] (γ : A →ₐ[k] End G) {J : _ ⥤ SchemeCrystals (testScheme S)}
  (hJ : ((zeroColours (offOrbit D b m ν _)).inverseImage (colours _)).HasDirectImage
    (hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _)))
    (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))) J)
  {W : DerivedCategory (ModuleCat.{u} (differentialOperators k (orbitAlgebra D b m ν S))) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
  (i : J ⋙ chartComplex (universalPoint S) ≅ chartComplex (universalOrbitPoint D b m ν S) ⋙ W)

include hH hroot hev htor hlpos hm hJ i

/-- **Orbit integrals are direct images** of multiples of translated crystals. -/
theorem exists_orbitArrow :
    ∃ (K : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham))
      (M : StableHomotopy (isStableCategory_qcoh (framedLoops H S).deRham)) (α : A →ₐ[k] End M)
      (V : SchemeCrystals (testScheme S)) (δ : A →ₐ[k] End V)
      (η : M ⟶ (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).obj V)
      (e : (chartComplex (universalPoint S)).obj V ≅
        W.obj ((chartComplex (translatedOrbit D b m ν φ u)).obj G)),
      IsMultiple ((hoPull (deRhamMap (prodFst (framedChains k H 1) _))).obj K)
        (((hoPull (deRhamMap (translateLoops u φ))).mapEndAlgHom G).comp γ) α ∧
      zeroColours (offOrbit D b m ν _) ((colours _).obj M) ∧
      (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).IsUniversalArrowTo η ∧
      (∀ a, (α a : M ⟶ M) ≫ η =
        η ≫ (hoPull (deRhamMap (prodSnd (framedChains k H 1) _))).map (δ a : V ⟶ V)) ∧
      ∀ a, (chartComplex (universalPoint S)).map (δ a) ≫ e.hom =
        e.hom ≫ W.map ((chartComplex (translatedOrbit D b m ν φ u)).map (γ a)) := by
  have h := exists_orbitMultiple hH F hroot hev htor hlpos hm (ν := ν) (u := u) (φ := φ) γ
  obtain ⟨K, M, α, hM, hoff, hz⟩ := h
  obtain ⟨η, hη⟩ := hJ
  have h := (hη ⟨M, hoff⟩).exists_algHom α
  obtain ⟨δ, hδ⟩ := h
  have hδ' (a) : δ a = J.map ((hoPull (deRhamMap (timesMap (orbitPoint D b m ν) _))).map (α a)) :=
    (hη ⟨M, hoff⟩ _).1 ((hδ a).symm.trans
      (η.naturality (X := ⟨M, hoff⟩) (Y := ⟨M, hoff⟩) (ObjectProperty.homMk (α a))))
  have h := exists_iso_translatedOrbit D φ u hz i
  obtain ⟨e, he⟩ := h
  refine ⟨K, M, α, _, δ, _, e, hM, hoff, hη ⟨M, hoff⟩, hδ, fun a => ?_⟩
  exact (congrArg (fun f => (chartComplex (universalPoint S)).map f ≫ e.hom) (hδ' a)).trans (he a)

/-- **Orbit integrals are direct images from a proper scheme.**  At the points of loops the crystal
there is a multiple of the translated crystal. -/
theorem exists_orbitCrystal_of_hasDirectImage [ConnectedSpace (PrimeSpectrum H)]
    {ρ : MatrixRealisation k H} {N : ℕ} (hN : OneLabel.HasLevel ρ N (D.orbitPoint b m ν k)) :
    ∃ (E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme S)) (ε : A →ₐ[k] End E)
      (V : SchemeCrystals (testScheme S)) (δ : A →ₐ[k] End V)
      (η : E ⟶ (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme S))).obj V)
      (e : (chartComplex (universalPoint S)).obj V ≅
        W.obj ((chartComplex (translatedOrbit D b m ν φ u)).obj G)),
      (schemeInverse (snd (ρ.latticeAmbient N k) (testScheme S))).IsUniversalArrowTo η ∧
      (∀ a, ε a ≫ η = η ≫ (schemeInverse (snd _ _)).map (δ a)) ∧
      (∀ a, (chartComplex (universalPoint S)).map (δ a) ≫ e.hom =
        e.hom ≫ W.map ((chartComplex (translatedOrbit D b m ν φ u)).map (γ a))) ∧
      vanishesOff _ ((fst (ρ.latticeAmbient N k) (testScheme S)).left ⁻¹' latticeLocus ρ N N) E ∧
      ∀ (B C : CommAlgCat.{u} k) (g : LoopGroup k H B) (hg : OneLabel.HasLevel ρ N g) (r : B ⟶ C)
        (s : S ⟶ C),
        IsMultipleBy (colourPullback ((Prestack.schemeDeRham k).map (testHom r)))
          (fun a => (toSheafColours _).map
            ((schemeInverse (lift (testHom r ≫ loopPointOver hg) (testHom s))).map (ε a)))
          (fun a => (toSheafColours _).map ((chartRestriction (framedLoop (φ ≫ s)
            (pointsMap k H (mapCoeffAlgHom s.hom) u *
              pointsMap k H (mapCoeffAlgHom r.hom) g))).map (γ a))) := by
  have h := exists_orbitArrow hH F hroot hev htor hlpos hm φ u γ hJ i
  obtain ⟨K, M, α, V, δ, η, e, hM, hoff, hη, hδ, he⟩ := h
  have hl : zeroColours (avoiding (framedLoops H S) {P | levelOver (testScheme S) ρ N P})
      ((colours _).obj M) :=
    zeroColours.mono (S := {Q : (framedLoops H S).obj | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶
      Q.fst)}) (fun Q ⟨z, ⟨f⟩⟩ => lineLevel_of_hom f (lineLevel_orbitPoint hN z)) hoff
  have : Smooth (testScheme S).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k S›)
  have : QuasiCompact (testScheme S).hom :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k S))))
  have : IsSeparated (testScheme S).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k S))))
  have h := exists_universal_latticeOver hH P α ((zeroColours_iff (Iso.refl _)).1 hl) δ hη hδ
  obtain ⟨E, ε, θ, j, hE, hθ, hθ', hj⟩ := h
  exact ⟨E, ε, V, δ, θ, e, hθ, hθ', he, hE, fun B C g hg r s =>
    isMultipleBy_latticeOver hM j hj hg r s⟩

end SatakeTheory.MainEquivalence

end
