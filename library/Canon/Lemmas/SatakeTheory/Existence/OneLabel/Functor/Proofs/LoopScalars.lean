import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CrystalScalars
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# Half-twisted sheaves of multiples of crystals on loops

The half-twisted sheaf over one label of a crystal on pairs of loops takes multiplication by a
scalar to multiplication by this scalar.

## Main results

* `SatakeTheory.rootedCrystals_map_sectionScalar`: half-twisted crystals.
* `SatakeTheory.map_ofColourCrystal_sectionScalar`: sheaves of crystals over one colour.
* `SatakeTheory.loopSheaf_map_sectionScalar`: half-twisted sheaves of crystals on loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open SSet.Truncated (mapHomotopyCategory)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre colourIdentity localMap fibreMap_algebra)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **Half-twisted crystals from loops keep multiplication by scalars.** -/
theorem rootedCrystals_map_sectionScalar {I : Type} [Nonempty I] (c : I → ChainNode ρ)
    (N : Crystals (loopPrestack k H I)) (r : k) :
    (rootedCrystals hH 𝒜 F hρ hL c).map (sectionScalar N r) = sectionScalar _ r := by
  have := isEquivalence_hoPullback_spinorRoots hH 𝒜 F hρ hL
  let M := ((rootedCrystals hH 𝒜 F hρ hL c).obj N)
  let M' : (negatedAtInputs hL ρ).FullSubcategory :=
    ⟨M, negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N⟩
  have h : (crystalPullback (spinorRoots hH 𝒜 F hρ hL)).map
      ((rootedCrystals hH 𝒜 F hρ hL c).map (sectionScalar N r)) =
        (crystalPullback (spinorRoots hH 𝒜 F hρ hL)).map (sectionScalar M r) :=
    (map_eq_app_of_iso (rootedCrystalsIso hH 𝒜 F hρ hL c) (z := crystalScalar _ r)
      (crystalPullback_map_crystalScalar _ r N)).trans
        (crystalPullback_map_crystalScalar _ r M).symm
  exact congrArg (fun f : M' ⟶ M' => f.hom)
    (((negatedAtInputs hL ρ).ι ⋙ hoPullback (spinorRoots hH 𝒜 F hρ hL)).map_injective
      (a₁ := (ObjectProperty.homMk _ : M' ⟶ M')) (a₂ := ObjectProperty.homMk _) h)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The sheaf of a crystal over one colour** is given by its sections. -/
theorem ofColourCrystal_eq {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (hY : ∀ s, s = r) : ofColourCrystal (k := k) (H := H) (X := X) hL hY =
      correspondenceFamily.sectionsToFibre hY _ _ (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
        (localMap hL (BasedFunctor.id _)) (fibreMap_algebra _ _ (BasedFunctor.id _)) := by
  obtain ⟨s, hs, -, hv⟩ := exists_ofColourCrystal_eq (k := k) (H := H) (X := X) hL hY
  have h {W : SSet.{u + 1}} (ω : W ⟶ nerve FactorisationOperation.{u + 1}) :
      Sections.toParts ω (ComposableArrows.mk₀ Y) r ≫ partPoints.toIdentity hY ω 0 = 𝟙 _ :=
    Limits.pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((Category.assoc _ _ _).trans ((congrArg (Sections.toParts _ _ _ ≫ ·)
        (Limits.pullback.lift_snd _ _ _)).trans ((Limits.pullback.lift_snd _ _ _).trans
          (Category.id_comp _).symm)))
  obtain ⟨R, hR, hR'⟩ := exists_vertexSections_of_one hY _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) (localMap hL (BasedFunctor.id _))
    (fibreMap_algebra _ _ (BasedFunctor.id _)) (fibreMap_algebra _ _ (BasedFunctor.id _))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ localMap hL (BasedFunctor.id _))
      (h _)).trans (Category.id_comp _)))
  rw [hs, ← hR]
  refine congrArg (· ≫ LanglandsSpectral.toFibre _ _ _ _) (vertexSections_hom_ext fun r' => ?_)
  obtain rfl := hY r'
  exact hv.trans hR'.symm

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The sheaves of crystals over one colour keep multiplication by scalars.** -/
theorem map_ofColourCrystal_sectionScalar {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (hY : ∀ s, s = r) (M : Crystals (localFibre hL (colourIdentity Y r))) (c : k)
    {g : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) ⟶
      sheafFamily (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)}
    (hg : ofColourCrystal hL hY ≫ (fibre _ _).ι = g) :
    (mapHomotopyCategory ((truncation 2).map g)).map (sectionScalar M c) =
      scalarMap _ fun _ => c := by
  subst hg
  rw [ofColourCrystal_eq]
  exact map_ofSections_sectionScalar hY _ _ _ (localMap hL (BasedFunctor.id _))
    (fibreMap_algebra _ _ (BasedFunctor.id _)) M c

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]

/-- **Half-twisted sheaves of crystals on loops keep multiplication by scalars.** -/
theorem loopSheaf_map_sectionScalar (N : Crystals (loopPrestack k H (Fin 2))) (c : k) :
    (SSet.hoFunctor.map (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)).ι).toFunctor.map
        ((loopSheaf hH 𝒜 F hL hY hr).map (sectionScalar N c)) = scalarMap _ fun _ => c := by
  refine (congrArg (SSet.hoFunctor.map (fibre _ _).ι).toFunctor.map (congrArg (SSet.hoFunctor.map
    (ofColourCrystal hL hY)).toFunctor.map (rootedCrystals_map_sectionScalar hH 𝒜 F
      (hasOneLabel_colourIdentity hr) hL (endNodes hr) N c))).trans ?_
  exact (eq_of_heq (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
    (ofColourCrystal hL hY) (fibre _ _).ι)) _)).symm.trans
      (map_ofColourCrystal_sectionScalar hL hY _ c rfl)

end SatakeTheory
