import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.RootSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialKernel
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues

/-!
# Maps out of kernels on the trivial modifications

Let the crystal of a colour on the chains of its action vanish off the trivial modifications. The
trivial modifications are a gerbe of square roots with a section, and the sign of the root negates
crystals of kernels. So the maps from this crystal to another one are those on the section.

## Main results

* `SatakeTheory.MainEquivalence.bijective_hoPullback_colouredSection`: maps out of kernels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry SatakeTheory.CoarseFunctor
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ) {s : ℕ}
  (e : Fin (n + 1) → Fin s)

/-- **Maps out of a kernel on the trivial modifications** are those of its restriction. -/
theorem bijective_hoPullback_colouredSection
    {M N : HoCrystals (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e)))}
    (h₀ : OneLabel.ZeroOver {c | (heckeInclusion χ hχ hG n e).obj c ∈
      Kashiwara.avoiding _ (trivialLocus χ hχ n hG)}
        (hoObj ((Prestack.underlyingPullback (deRhamMap
          (rootedCurveTransport L (toColourAction n e)))).app _ M.as.as)))
    (hM : negatedCrystals ((rootedCurveFibre L _).hoCentre (startCentre L _)) M)
    (hN : negatedCrystals ((rootedCurveFibre L _).hoCentre (startCentre L _)) N) :
    Function.Bijective ((hoPullback (colouredSection L n e)).map : (M ⟶ N) → _) := by
  have := Prestack.quasicategory_qcoh
    (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e))).deRham
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (actedModule.{u} n e)).deRham
  have := Prestack.quasicategory_qcoh (squareRootGerbe (pairLine L n e)).deRham
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let q := rootedCurveTransport L (toColourAction n e)
  let G := actedGerbe L n e
  let η : (pairRoots L n e).comp (squareRootGerbeProj (pairLine L n e)) ⟶ BasedFunctor.id _ :=
    eqToHom rfl
  have : (hoPullback q).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap q fun R _ =>
      (isPointEquivalence_toColourAction L n e).isEquivalence_fibre R)
  have hq {N : HoCrystals (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e)))} :=
    negatedCrystals_hoPullback (M := N) q (rootedCurveTransport_map_startCentre L
      (toColourAction n e) (lift_toColourAction n e))
  have hG' {N : HoCrystals (rootedCurveFibre L (actedModule.{u} n e))} :=
    negatedCrystals_hoPullback (M := N) G (actedGerbe_map_gerbeCentre L n e)
  have h₁ : Function.Bijective ((hoPullback G).map :
      ((hoPullback q).obj M ⟶ (hoPullback q).obj N) → _) :=
    (Kashiwara.CutOut.preimage (cutOut_trivialLocus χ hχ n hG)
      (heckeInclusion χ hχ hG n e)).bijective_map_sheafPullback G (actedGerbe_mem χ hχ hG n e)
        (fun _ _ _ => bijective_map_actedGerbe L n e)
        (fun b hb _ => exists_hom_actedGerbe L n e b (hb _ rfl))
        (OneLabel.mem_zeroCrystals_iff.2 h₀) _
  have h₂ := _root_.MainEquivalence.bijective_map_rootSection η (hG' (hq hM)) (hG' (hq hN))
  have hs : hoPullback (colouredSection L n e) =
      hoPullback q ⋙ hoPullback G ⋙ hoPullback (pairRoots L n e) := by
    rw [hoPullback_comp, hoPullback_comp]
  rw [hs]
  exact h₂.comp (h₁.comp ⟨(hoPullback q).map_injective, (hoPullback q).map_surjective⟩)

end SatakeTheory.MainEquivalence

end
