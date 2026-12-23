import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DiscSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialKernel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialModifications
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionEdge
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Structure sheaves act trivially

The structure sheaf of the spread prestack with one label acts trivially, as a Hecke colour for a
Satake functor, on the modules over half-twisted crystals on bundles with points.  Its kernel
vanishes off the trivial modifications and is the structure sheaf there.

## Main results

* `SatakeTheory.CoarseFunctor.isAction_of_hasUnitValues`
* `SatakeTheory.CoarseFunctor.isAction_of_sheafClass_eq_one`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (valueTuple pullbackClass sheafClass underlyingPullback QCoh
  structureSheaf)

namespace SatakeTheory.CoarseFunctor

/-- Objects of a full subcategory are equivalent when they are isomorphic in the whole. -/
theorem areNaturallyEquivalent_const_of_iso {Z K : SSet.{u}} [Quasicategory Z] {S : Set (Z _⦋0⦌)}
    {a b : (InfinityCat.fullSubcomplex Z S : SSet.{u}) _⦋0⦌} (i : hoObj a.1 ≅ hoObj b.1) :
    AreNaturallyEquivalent (SSet.const a : K ⟶ _) (SSet.const b) := by
  obtain ⟨hF, hF'⟩ := OneLabel.full_faithful_fullSubcomplex_ι S
  obtain ⟨f, hf⟩ := InfinityCat.exists_isInvertibleEdge_of_iso
    ((hoFunctor.map (InfinityCat.fullSubcomplex Z S).ι).toFunctor.preimageIso
      (X := hoObj a) (Y := hoObj b) i)
  exact areNaturallyEquivalent_const_of_edge f hf

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H)

section Values

variable (hS : UnitAssociative.HasUnitValues P S)
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {s : ℕ}
  (e : Fin (0 + 1) → Fin s)
  (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
    SSet.{u + 1}))

include hH hS hG hL hA

/-- The structure sheaf with one label acts trivially. -/
theorem isAction_structureSheaf : IsAction χ hχ e (SSet.const
    (structureSheaf (spreadPrestack X BG (Labels.{u} 0))) ≫ fromSpreadSheaves X BG 0 ≫
      fibreMap S hS.1.choose _) N N := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple.{u} s) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (moduleObject.{u + 1} s)) : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨-, -, R, -, hR'⟩ := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  have key (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (moduleTuple.{u} s) : SSet.{u + 1})) : ∃ M, AreNaturallyEquivalent
        (SSet.const M ≫ crystalsToFibre hG s) N := by
    obtain ⟨M, hM⟩ := exists_eq_const (N ≫ R)
    exact ⟨M, (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ crystalsToFibre hG s) hM)) (Category.comp_id N)).mp (hR'.comp_left N)⟩
  obtain ⟨M, hM⟩ := key N
  let c₀ := (fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ (structureSheaf _))
  have hc : SSet.const (structureSheaf _) ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.1.choose _ =
    (SSet.const c₀ : Δ[0] ⟶ _) := SSet.const_comp _ _
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA e (SSet.const c₀ : Δ[0] ⟶ _)
    (SSet.const M ≫ crystalsToFibre hG s)
  obtain ⟨M', hM'⟩ := key a
  have ha' := ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) hM'.symm
  obtain ⟨v₀, hv₀, h₀⟩ := SatakeTheory.Tori.exists_colourSection c₀
  have h := hasProductArrow_of_isAction hG hv₀ hL hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) h₀ ha'
  have hclass : sheafClass (tupleCrystal (k := k) M) = sheafClass (tupleCrystal (k := k) M') := by
    have hD : pullbackClass (deRhamMap (rootedCurveTransport L (toColourAction 0 e)))
        (sheafClass (chainSheaf hG hv₀ (e := e))) =
          pullbackClass (deRhamMap ((heckeInclusion χ hχ hG 0 e).comp (heckeDisc hG hL)))
            (sheafClass (discSheaf hL hv₀)) := by
      rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL hG, ← Prestack.pullbackClass_sheafClass,
        ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp]
      exact pullbackClass_discs hG hL e _
    refine sheafClass_eq_of_hasProductArrow χ hχ hG 0 e hH ?_ ?_ h
    · rw [pullbackClass_deRhamMap_comp, hD, ← pullbackClass_deRhamMap_comp]
      refine (DFunLike.congr_fun (pullbackClass_eq_of_natTrans (BasedCategory.whiskerRight
        (actedSectionHecke L 0 e) ((actedInclusion χ hχ 0 hG).comp (heckeDisc hG hL)))) _).trans ?_
      refine (pullbackClass_deRhamMap_comp ((ClassicalPrestack.fiberProductFst _ _).comp
        (curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (projectionOperation.{u} 0)))
        ((trivialFibreMap χ hχ 0 hG).comp (heckeDisc hG hL)) _).trans ?_
      exact (congrArg _ (pullbackClass_discSheaf_trivial hG hL hH hS h₀)).trans (map_one _)
    · let D := (underlyingPullback (deRhamMap (heckeDisc hG hL))).app _ (discSheaf hL hv₀)
      let J := heckeInclusion χ hχ hG 0 e
      obtain ⟨i⟩ : Nonempty (hoObj ((underlyingPullback (deRhamMap J)).app _ D) ≅ hoObj
          ((underlyingPullback (deRhamMap (rootedCurveTransport L (toColourAction 0 e)))).app _
            (chainSheaf hG hv₀ (e := e)))) := by
        refine Prestack.sheafClass_eq_iff.1 ?_
        rw [← Prestack.pullbackClass_sheafClass, ← Prestack.pullbackClass_sheafClass,
          ← Prestack.pullbackClass_sheafClass, hD, pullbackClass_deRhamMap_comp]
      refine OneLabel.ZeroOver.of_iso (fun y hy n =>
        (OneLabel.homologyVanishes_crystalPullback_iff J (hoObj D) y n).2 fun a => ?_) i
      exact homologyVanishes_discSheaf hG hL hv₀ hH hS ((congrArg (fun z => (S.app _ z).1)
        fromSpreadSheaves_structureSheaf.symm).trans h₀) _ (by rwa [classicalPointAt_dgPointsMap])
          n a
  have := Prestack.quasicategory_qcoh (rootedTuples L s).deRham
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 hclass
  have hi : AreNaturallyEquivalent (SSet.const M' : Δ[0] ⟶ _) (SSet.const M) :=
    areNaturallyEquivalent_const_of_iso i.symm
  exact hc ▸ ha'.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _) hM
    ((hi.comp_right _).trans hM)

/-- **A sheaf with one label of the class one acts trivially**, as a Hecke colour, given the values
of a Satake functor at the trivial representations. -/
theorem isAction_of_hasUnitValues
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) :
    IsAction χ hχ e (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.1.choose _) N N := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := Prestack.quasicategory_qcoh (spreadPrestack X BG (Labels.{u} 0))
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1
    ((Prestack.sheafClass_structureSheaf _).trans hO.symm)
  obtain ⟨f, hf⟩ := InfinityCat.exists_isInvertibleEdge_of_iso i
  exact (isAction_structureSheaf hG hL hH hS hA e N).of_areNaturallyEquivalent hA hR.1
    ((areNaturallyEquivalent_const_of_edge f hf).comp_right _) (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _)

end Values

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {η : classifyingPoints k Hd ⟶ BG.obj}

include hG hL hH in
/-- **A sheaf with one label of the class one acts trivially**, as a Hecke colour. -/
theorem isAction_of_sheafClass_eq_one (hS : IsSatakeMap P Pd η S)
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {s : ℕ}
    (e : Fin (0 + 1) → Fin s) (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) :
    IsAction χ hχ e (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.1.choose _) N N :=
  isAction_of_hasUnitValues hG hL hH hS.hasSatakeValues.hasUnitValues hA e N hO

end SatakeTheory.CoarseFunctor

end
