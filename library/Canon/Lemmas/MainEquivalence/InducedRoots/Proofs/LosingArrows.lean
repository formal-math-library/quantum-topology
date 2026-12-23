import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveFields
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.RestrictedArrows

/-!
# Universal arrows on the chains that lose a given degree

The chains of the action of a colour whose first bundle has a degree that is larger by a given
number than that of the last one are open and closed.  So an arrow on the chains that is universal
to pullback from the last bundle restricts to a universal arrow on these chains, over an open part
of the bundles where its source vanishes off them.

## Main results

* `MainEquivalence.exists_descended_rootedCurve`: chains on the curve come from algebras of finite
  type.
* `MainEquivalence.exists_losingArrow`: the restricted universal arrow.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke ModuleOperation SatakeTheory
  SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (hH : IsReductive k H)

include hH

/-- **Chains on the curve with roots descend** to algebras of finite type, if at most one colour
acts. -/
theorem exists_descended_rootedCurve {ρ : ModuleOperation.{u + 1}}
    (hρ : (actingInputs ρ).Subsingleton) (b : (rootedCurveFibre L ρ).obj)
    (hb : IsReduced ((rootedCurveFibre L ρ).p.obj b)) :
    ∃ a : (rootedCurveFibre L ρ).obj, Nonempty (a ⟶ b) ∧
      Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj a) := by
  have hσ := isIdle_identityOperation ρ.tgt
  have := hσ.subsingleton_globalCut
  obtain ⟨d, ⟨m⟩, hd, hd'⟩ := exists_descended_rootedCurveFibre (GlobalCut.start (lastPart ρ))
    (exists_descended_curveFibre_of_no_acting hH hσ)
    ((rootedCurveTransport L (toLastPart ρ)).obj b)
    (((rootedCurveTransport L (toLastPart ρ)).w_obj b).symm ▸ hb)
  obtain ⟨w, ⟨n⟩, hw⟩ := exists_descended_curveSlice hH (isNodeExtension_toLastPart ρ hρ)
    (isLeastOverStart_reachedNode ρ) hd hd' ⟨b, m⟩ hb
  exact ⟨w.1, ⟨n.1⟩, hw⟩

/-- **Universal arrows of an action restrict to the chains that lose a given degree**, over an open
part of the bundles where their source vanishes off these chains. -/
theorem exists_losingArrow {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) (w : ℤ) {n s : ℕ}
    {e : Fin (n + 1) → Fin s}
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (labelsLast L e)))
    {T : ObjectProperty (bunStack X (hopfGroup k H)).obj}
    (hT : (bunStack X (hopfGroup k H)).IsOpenPart T) {U : ClassicalPrestack k}
    {t : U.toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory}
    (ht : ∀ u, T (t.obj u).fst.point) :
    ∃ ε : colourPullback (deRhamMap (labelsLast L e)) ⋙
          colourPullback (deRhamMap ((fiberProductFst ((losesDegreeι L e W w).comp
            (labelsLast L e)) t).comp (losesDegreeι L e W w))) ≅
        colourPullback (deRhamMap t) ⋙
          colourPullback (deRhamMap (fiberProductSnd ((losesDegreeι L e W w).comp
            (labelsLast L e)) t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap (labelsLast L e))).obj N),
        (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo u →
        (∀ b ∈ pointsOff (losesDegreeι L e W w), IsField ((labelsActionFibre L e).p.obj b) →
            T ((labelsLast L e).obj b).fst.point → VanishesAt (toSkeleton M) b) →
          (colourPullback (deRhamMap (fiberProductSnd ((losesDegreeι L e W w).comp
            (labelsLast L e)) t))).IsUniversalArrowTo ((colourPullback _).map u ≫ ε.hom.app N) :=
  exists_directPartArrow hb (isEmbeddedPart_of_cutOut (cutOut_losesDegree L e hW w))
    (exists_descended_rootedCurve hH fun a _ b _ => Subsingleton.elim (α := Fin 1) a b)
    (hT.inverseImage ((fiberProductFst _ _).comp (squareRootGerbeProj L))) ht

end MainEquivalence

end
