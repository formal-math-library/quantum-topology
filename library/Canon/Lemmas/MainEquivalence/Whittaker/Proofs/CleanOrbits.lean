import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BundleCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SmoothFamilies
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.VersalModifications
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Whittaker crystals that are clean stay clean on deep families of bundles

Let the exponential of the character on a Whittaker orbit map universally to the restriction of the
Whittaker crystal.  This stays true after multiplication with the crystal of the values of a
half-twisted crystal at the bundles that loops make of a deep family of bundles.  So the
coefficients of half-twisted crystals on the orbit, at deep families, are direct images with compact
support.

## Main results

* `SatakeTheory.MainEquivalence.hasCleanProduct_of_isLoopValue`: products with crystals of values.
* `SatakeTheory.MainEquivalence.exists_hasCompactImage_orbitRoot`: coefficients with compact support.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.OneLabel
open SatakeTheory.PointFibre (ratPoint)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {W : sheafColours (framedChains k H 1).deRham}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

section Level

variable {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
  {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)}
  {Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy (isStableCategory_qcoh
    ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}
  {ι : Type u} {Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {m : ι → ℤ} {ν : Y} {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Clean crystals stay clean** on the bundles that loops make of a deep family of bundles. -/
theorem hasCleanProduct_of_isLoopValue (hΘ : IsLoopValue hH 𝒜 F hG ht c₀.discSection hL Θ)
    (hN : OneLabel.HasLevel ρ N (D.orbitPoint b m ν k)) (hE : IsDeep L ht (2 * N) E)
    (hW : zeroColours (avoiding _ {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)}) W)
    (hη : ∃ η : (colourPullback (deRhamMap (functionMap (D.orbitCharacter b m ν k)))).obj
        ((toSheafColours _).obj (hoObj e)) ⟶
          (colourPullback (deRhamMap (orbitPoint D b m ν))).obj W,
      (colourPullback (deRhamMap (orbitPoint D b m ν))).IsUniversalArrowTo η)
    (T : StableHomotopy (isStableCategory_halfTwisted L)) :
    HasCleanProduct D b m ν e W (Θ.obj T) := by
  have h : {P | ofLevel (framedToLoops k H 1) ρ N 0 1 P} = {P | lineLevel ρ N P} :=
    Set.ext fun _ => lineLevel_iff.symm
  have hc := lineLevel_orbitPoint hN
  have hW' : zeroColours (avoiding (framedChains k H 1) {P | lineLevel ρ N P}) W :=
    zeroColours.mono (S := {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q)})
      (fun Q ⟨z, ⟨f⟩⟩ => lineLevel_of_hom f (hc z)) hW
  obtain ⟨i⟩ := hΘ
  let i' := (toSheafColoursIso (deRhamMap (timesMap (canonicalLoops hH 𝒜 F ht)
    (sliceBase c₀.point)))).symm.app (Θ.obj T) ≪≫ (toSheafColours _).mapIso (i.app T) ≪≫
      (toSheafColoursIso (deRhamMap (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1)))
        c₀.discSection hL))).app ((ofHalfTwisted L).obj T)
  obtain ⟨η, hη⟩ := hη
  obtain ⟨j⟩ := nonempty_colourPullback_comp_iso
    (prodFst (orbitSpace D b m ν) (sliceBase c₀.point))
    (functionMap (D.orbitCharacter b m ν k))
  exact Functor.IsUniversalArrowTo.exists_of_iso_of_iso (whiskerRightIso (j.symm.app _) _)
    (Iso.refl _) (exists_isUniversalArrowTo_tensor_of_reached (K := canonicalLoops hH 𝒜 F ht)
      (fun z z' _ _ => bijective_canonicalLoops_map hH 𝒜 F ht z z')
      (exists_canonicalLoops_hom hH 𝒜 F ht) lineLevel_of_hom (h ▸ cutOut_ofLevel _ ρ N 0 1) hc _
      (hasSmoothFibres_modifiedRoot hH 𝒜 F hG hL c₀ hE lineLevel_of_hom
        fun l hl => keepsArcs_of_hasLevel hl) hW' hη i')

end Level

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (he : IsExponentialCrystal e) {ν : Λ →+ ℤ}

include hroot hev htor hlpos he in
/-- **Coefficients on an orbit are direct images with compact support** at deep families of bundles,
if the Whittaker crystal of the orbit is clean. -/
theorem exists_hasCompactImage_orbitRoot
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) ν W)
    (hη : ∃ η : (colourPullback (deRhamMap (functionMap (D.orbitCharacter b b.height ν k)))).obj
        ((toSheafColours _).obj (hoObj e)) ⟶
          (colourPullback (deRhamMap (orbitPoint D b b.height ν))).obj W,
      (colourPullback (deRhamMap (orbitPoint D b b.height ν))).IsUniversalArrowTo η) :
    ∃ m : ℕ, ∀ (E : OffPoint (hopfGroup k H) (pointCover ht)) [Algebra.Smooth k E.algebra],
      IsDeep L ht m E → ∀ {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)} {Θ},
        IsLoopValue hH 𝒜 F hG ht c₀.discSection hL Θ → ∀ {c : OrbitRoot L ht D b E ν}
          [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)],
          c₀.HasValues Θ (ofHalfTwisted L) c → ∀ T,
            HasCompactImage (toOrbit D b b.height ν E.algebra ≫ c.hom.map).hom
              ((exponentialTwist (k := k) (c.hom.map.hom
                (D.orbitCharacter b b.height ν E.algebra))).obj
                  ((chartComplex c.point).obj ((ofHalfTwisted L).obj T)))
              (2 * Nat.card (D.OrbitIndex b b.height ν)) := by
  refine (exists_isSelfDual (k := k) (H := H)).elim fun ρ _ =>
    (OneLabel.exists_hasLevel ρ (D.orbitPoint b b.height ν k)).elim fun N hN =>
      ⟨2 * N, fun E _ hE c₀ Θ hΘ c _ hc T => ?_⟩
  have h := hasCleanProduct_of_isLoopValue hH 𝒜 F hG hL hΘ (hN N le_rfl) hE hW.zeroColours hη T
  exact h.hasCompactImage_orbitRoot hH R hroot hev htor hlpos he hW hc

end SatakeTheory.MainEquivalence

end
