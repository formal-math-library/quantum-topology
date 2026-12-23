import Canon.Lemmas.MainEquivalence.Families.Proofs.AloneReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.AutomorphicRead
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Half-twisted crystals, read on bundles without points

A half-twisted crystal on bundles is an object of the automorphic family over the module without
labels.  Its reading on bundles with the empty tuple of points is its inverse image.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.indexFunctor_obj_fromBunSheaves`: it lies over this module.
* `SatakeTheory.MainEquivalence.exists_read_iso_crystal`: its reading.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat InfinityCat.Operators
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
open LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- Half-twisted crystals lie over the module without labels. -/
theorem indexFunctor_obj_fromBunSheaves (T : StableHomotopy (isStableCategory_halfTwisted L)) :
    (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj
      ((mapHo (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)).obj T) =
        moduleObject.{u + 1} 0 :=
  nerveEquiv.symm.injective ((vertex_mem_fibre_iff _ _ _).1
    ((globalAutomorphicFamily.fromBunSheaves χ hχ).app _ T.as.as).2)

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hH hG in
/-- **A half-twisted crystal is read as its inverse image** on the bundles with the empty tuple. -/
theorem exists_read_iso_crystal (T : StableHomotopy (isStableCategory_halfTwisted L))
    (hT : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj
      ((mapHo (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)).obj T) =
        moduleObject.{u + 1} 0) :
    ∃ i : (sheafValues _).obj ((colourPullback
        (bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj
          ((toSheafColours _).obj ((ofHalfTwisted L).obj T))) ≅
      (ModuleSlots.read 0 (j := (globalAutomorphicFamily χ hχ).ι) rfl hA).obj
        ⟨⟨moduleObject.{u + 1} 0, Fin.elim0⟩, _, hT⟩,
      (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom := by
  have := quasicategory_dgAlgebra k
  let c := crystalsToFibre (χ := χ) (hχ := hχ) hG 0
  let T' := (hoHalfTwistedFst L (pointsStack X (ULift.{u} (Fin 0)))).obj T
  let e : (colourPullback (bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj
      ((toSheafColours _).obj ((ofHalfTwisted L).obj T)) ≅ (crystalsAtStart L 0).obj T' :=
    ((toSheafColoursIso (bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).app _).symm ≪≫
      (crystalsAtStartIso L 0).app T'
  have h₁ : ∀ x hx, ((crystalModules c).obj T').1 = x →
      (readBundles hH hA (F := (globalAutomorphicFamily χ hχ).ι) rfl 0).obj
        ⟨BaseSlots.moduleAlone 0, x, hx⟩ = (sheafValues _).obj ((crystalsAtStart L 0).obj T') := by
    rintro _ _ rfl
    exact Functor.congr_obj (crystalModules_read hH hA (F := (globalAutomorphicFamily χ hχ).ι) rfl
      hG (c := c) (isCoCartesianFamily_moduleFamilyProj k) rfl) T'
  have h₂ : ((crystalModules c).obj T').1 =
      (mapHo (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)).obj T := by
    rw [← halfTwistedFst_crystalsToFibre hG]
    rfl
  have h₃ := Functor.congr_obj (NamedModule.toBase_readBundles 0 (m := 0) hH hA
    (F := (globalAutomorphicFamily χ hχ).ι) rfl) ⟨ULift.up id, _, hT⟩
  have h₄ : ∀ z, z = (sheafValues _).obj ((crystalsAtStart L 0).obj T') →
      ∃ i : (sheafValues _).obj ((colourPullback
        (bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj
          ((toSheafColours _).obj ((ofHalfTwisted L).obj T))) ≅ z,
        (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) i.hom := by
    rintro _ rfl
    exact ⟨(sheafValues _).mapIso e, ((valueColours _).map e.hom).2⟩
  rw [show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => i.elim0]
  exact h₄ _ (h₃.symm.trans (h₁ _ hT h₂))

end SatakeTheory.MainEquivalence

end
