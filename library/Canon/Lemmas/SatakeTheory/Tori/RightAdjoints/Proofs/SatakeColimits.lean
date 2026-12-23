import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColouredPair
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.ColourValue
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.OutputPushes

/-!
# Acting with colours on one module preserves small colimits

A family of half-twisted sheaves over one Hecke colour that preserves small colimits acts on one
object of the automorphic family over a module with values that preserve small colimits.  So do the
sources of a Satake functor.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ModuleFibre.preservesSmallColimits_of_isColoured`: colours of the automorphic family.
* `SatakeTheory.ModuleFibre.preservesSmallColimits_of_sources`: the sources of a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke InfinityCat.MarkedPair
open LanglandsSpectral hiding localOperations localAlgebras
open SatakeTheory.LocalHecke (localAlgebras halfTwistedObjects colourValue)

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {P : FactorisationOperad.{u + 1}} {s t : ℕ} {K : SSet.{u + 1}} [Quasicategory K]

/-- The value at a colour beside the module preserves small colimits if its restriction to the local
points does. -/
theorem preservesSmallColimits_valueAt_colour {r : Fin P.index.card}
    {a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ (withModule P s))}
    (h : SSet.PreservesSmallColimits.{u} ((a ≫ colourRestriction χ hχ (withModule P s)) ≫
      valueAt _ _ _ (ComposableArrows.mk₀ P) r)) :
    SSet.PreservesSmallColimits.{u} (a ≫ valueAt _ _ _ _
      (keptPosition HeckeActionOperad.algebraEmbedding
        (ComposableArrows.mk₀ (withModule P s)) r)) := by
  have := quasicategory_moduleBase k
  have hp := innerFibration_moduleFamilyProj k
  have hi : IsIso (keptPositionPoints HeckeActionOperad.algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ (withModule P s)) r) :=
    isIso_keptPointsAt_keptColourDgPoints χ hχ _
  have e := keepSections_valueAt HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (ComposableArrows.mk₀ (withModule P s)) r
  have he := (descends_iff_isEquivalence (keptPositionPoints_base _ _ _ (pullback.lift_snd _ _ _) _
    _)).1 (descends_of_isIso hp (keptPositionPoints HeckeActionOperad.algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
        (ComposableArrows.mk₀ (withModule P s)) r))
  have := he.1
  have := he.2.1
  refine preservesSmallColimits_of_comp_isEquivalence he ?_
  exact (congrArg (SSet.PreservesSmallColimits.{u} ·) ((Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) e).trans (Category.assoc _ _ _).symm))).mp h

/-- **Acting with a family of colours on one module preserves small colimits** if the family of
colours does. -/
theorem preservesSmallColimits_of_isColoured
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {r : Fin P.index.card} (hP : ∀ r', r = r') (hr : (P.colour r).isHecke = true)
    {f : withModule P s ⟶ HeckeActionOperad.moduleObject t} (hf : (f.act r).isSome)
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation
          (ComposableArrows.mk₁ f)).map (pushHom (tuplePosition.{u} t))))))
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P) : SSet)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {x : (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}) _⦋0⦌}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) : SSet)}
    (hg : IsColoured χ hχ c (SSet.const x) g)
    {b : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm _) : SSet.{u + 1})}
    (hb : Carries (globalAutomorphicFamily.proj χ hχ) f g b) :
    SSet.PreservesSmallColimits.{u} b := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm P)
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (withModule P s))
  obtain ⟨C, hC, hCr⟩ := LocalHecke.exists_colourValue hL hP hr hc
  obtain ⟨-, -, G, -, hG'⟩ := isEquivalence_crystalsToFibre hG s
  obtain ⟨a, g', haC, haM, hg', h⟩ := exists_isColoured_crystals (s := s) hG hA hL C
    (SSet.const (G.app _ x))
  have hx : AreNaturallyEquivalent (SSet.const (G.app _ x) ≫ crystalsToFibre hG s)
      (SSet.const x : K ⟶ _) :=
    (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (const_comp _ _))) (Category.comp_id _)).mp (hG'.comp_left (SSet.const x))
  have hgg := hg.unique hG hL hA ⟨h.1.trans hC, h.2.of_target hx⟩
  refine preservesSmallColimits_of_carries_of_constant
    (leftFibrations_globalOperations χ hχ hG) hA
    (Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG)
    (isClosedUnderEquivalences_globalAutomorphic χ hχ) eq_tuplePosition
    (hasOutputPush_of_transport _ _ (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
      hU) (positionsMap_of_isSome f hf) hg' (preservesSmallColimits_valueAt_colour ?_)
    (fun i hi _ => ?_) (hb.of_source hgg.symm)
  · exact (congrArg (SSet.PreservesSmallColimits.{u} ·)
      (congrArg (· ≫ colourValue k H X r) haC)).mpr hCr
  · obtain rfl : i = ModuleOperation.modulePosition (withModule P s) := by
      by_contra h
      obtain ⟨r', rfl⟩ := exists_keptPosition_eq i h
      exact hi (congrArg _ (hP r').symm)
    have := quasicategory_moduleBase k
    have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
      (Sections.positionBase (globalOperations χ hχ) (globalAlgebras χ hχ)
        (ComposableArrows.mk₀ (withModule P s)) (ModuleOperation.modulePosition (withModule P s)))
    exact ⟨((halfTwistedProd L _).ι ≫ moduleSections hG (withModule P s)).app _ (G.app _ x),
      (congrArg (AreNaturallyEquivalent · _) (haM.trans (const_comp _ _))).mpr
        (areNaturallyEquivalent_refl _)⟩

/-- **Acting with the sources of a Satake functor on one module preserves small colimits.** -/
theorem preservesSmallColimits_of_sources {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {r : Fin P.index.card} (hP : ∀ r', r = r') (hr : (P.colour r).isHecke = true)
    {f : withModule P s ⟶ HeckeActionOperad.moduleObject t} (hf : (f.act r).isSome)
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation
          (ComposableArrows.mk₁ f)).map (pushHom (tuplePosition.{u} t))))))
    {σ : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (withModule P s))}
    (hσ : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (σ ≫ (fibre _ _).ι ≫ pullback.snd _ S) (fibre _ _).ι)
    {y : (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet.{u + 1}) _⦋0⦌}
    (hy : Carries (satakeFamily.proj hχ S) (forgetColours P s) σ (SSet.const y))
    {b : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject t))}
    (hb : Carries (satakeFamily.proj hχ S) f σ b) : SSet.PreservesSmallColimits.{u} b := by
  have hR := isCoCartesianFibration_representationFamily X BG
  have := hR.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := (isCoCartesianFibration_satakeFamily hχ hS hG hL hA).1
  have := quasicategory_fibre (representationFamily.proj X BG) (nerveEquiv.symm P)
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := HeckeActionOperad.moduleObject t) rfl
  have := quasicategory_fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject t))
  have he := isEquivalence_of_isIso (forgetSource hχ S (HeckeActionOperad.moduleObject t))
  have := he.2.1
  refine preservesSmallColimits_of_comp_isEquivalence he ?_
  have hc := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  refine preservesSmallColimits_of_isColoured hL hG hA hP hr hf hU
    (hS.choose_spec.2 (nerveEquiv.symm P)) (x := (forgetSource hχ S _).app _ y) ⟨?_, ?_⟩
    (hb.map rfl hc)
  · have e : ((σ ≫ forgetSource hχ S _) ≫ coloursAt
        (globalAutomorphicFamily.keepColours_proj χ hχ) (withModule P s)) ≫ (fibre _ _).ι =
          (σ ≫ (fibre _ _).ι ≫ pullback.snd _ S) ≫ S := by
      rw [Category.assoc, coloursAt_ι]
      simp only [Category.assoc]
      rw [← pullback.condition]
      exact congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans ((forgetSource_ι _ =≫ _).trans
        (Category.assoc _ _ _)))
    refine areNaturallyEquivalent_of_fibre ?_
    refine (congrArg₂ (AreNaturallyEquivalentOver _) e (Subcomplex.lift_ι _ _)).mpr
      (hσ.comp_of_comm S (𝟙 _) ?_)
    exact hS.choose.trans (Category.comp_id _).symm
  · exact (congrArg (Carries _ _ _ ·) (const_comp _ _)).mp (hy.map rfl hc)

end SatakeTheory.ModuleFibre

end
