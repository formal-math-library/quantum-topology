import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals

/-!
# Half-twisted sheaves over one label from crystals on loops

A crystal on pairs of loops gives a half-twisted sheaf on the local Hecke space over one label: on
the chains with a chart with spinors it is the pullback of the crystal along the loops of the
bundles at the start and at the end.

## Main definitions and results

* `SatakeTheory.loopSheaf`: the functor.
* `SatakeTheory.nonempty_loopSheaf_colourSheaf_iso`,
  `SatakeTheory.nonempty_loopSheaf_colourCrystal_iso`: its sheaf and its crystal at the colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre colourIdentity colourCentre_mul_self)

namespace SatakeTheory

/-- The identity at a colour of Hecke kind with one label. -/
theorem hasOneLabel_colourIdentity {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (hr : (Y.colour r).isHecke = true) [h : Subsingleton (Y.colour r).Label] :
    HasOneLabel (colourIdentity Y r) where
  isHecke := hr
  subsingleton := h
  subsingleton_input a := by
    have e : a.1 = r := Option.some_injective _ a.2.2
    exact (congrArg (fun s => Subsingleton (Y.colour s).Label) e).mpr h

/-- The bundles at the start and at the end. -/
@[reducible] def endNodes {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true) :
    Fin 2 → ChainNode ρ :=
  ![ChainPoint.startNode h, ChainPoint.endNode h]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]

/-- **The half-twisted sheaf of a crystal on pairs of loops.** -/
def loopSheaf : Crystals (loopPrestack k H (Fin 2)) ⥤
    StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y) :=
  rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr) ⋙
    StableHomotopy.map (Prestack.isStableCategory_qcoh _) _ (ofColourCrystal hL hY)

attribute [local instance] preadditiveCrystals in
/-- **It is half-twisted.** -/
theorem isHalfTwisted_loopSheaf (N : Crystals (loopPrestack k H (Fin 2))) :
    IsHalfTwisted ((loopSheaf hH 𝒜 F hL hY hr).obj N).as.as.1 := by
  have := Prestack.quasicategory_qcoh (localFibre hL (colourIdentity Y r)).deRham
  exact (isHalfTwisted_ofColourCrystal_iff hL hY _).2 fun hr' =>
    (ClassicalPrestack.hoCentre_app_eq_neg_iff _ _ (colourCentre_mul_self hL hr') _).1
      (negatedAtInputs_rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr) N
        ⟨r, hr', rfl⟩)

/-- **Its sheaf at the colour** is the half-twisted crystal on the chains. -/
theorem nonempty_loopSheaf_colourSheaf_iso :
    Nonempty (loopSheaf hH 𝒜 F hL hY hr ⋙ colourSheafHo (leftFibrations_localPoints hL) Y r ≅
      rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr) ⋙
        Prestack.sheafPullback (localPointsMap hL (colourIdentity Y r))) :=
  (StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh _)
    (hD := Prestack.isStableCategory_qcoh _)
    (areNaturallyEquivalent_ofColourCrystal_colourSheaf hL hY)).map fun e =>
      Functor.isoWhiskerLeft (rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL
        (endNodes hr)) (eqToIso (StableHomotopy.map_comp (hD := isStableCategory_fibreQCat _ _ Y)
          (ofColourCrystal hL hY) (colourSheaf (leftFibrations_localPoints hL) Y r)).symm ≪≫ e)

/-- **Its crystal at the colour** is the half-twisted crystal on the chains. -/
theorem nonempty_loopSheaf_colourCrystal_iso :
    Nonempty (loopSheaf hH 𝒜 F hL hY hr ⋙
        StableHomotopy.map _ (Prestack.isStableCategory_qcoh _)
          (LocalHecke.colourCrystal hL hH Y r) ≅
      rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr)) :=
  (StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh _)
    (hD := Prestack.isStableCategory_qcoh _)
    (areNaturallyEquivalent_ofColourCrystal hH hL hY)).map fun e =>
      Functor.isoWhiskerLeft (rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL
        (endNodes hr)) (eqToIso (StableHomotopy.map_comp (hD := isStableCategory_fibreQCat _ _ Y)
          (ofColourCrystal hL hY) (LocalHecke.colourCrystal hL hH Y r)).symm ≪≫ e ≪≫
            eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))) ≪≫ Functor.rightUnitor _

end SatakeTheory

end
