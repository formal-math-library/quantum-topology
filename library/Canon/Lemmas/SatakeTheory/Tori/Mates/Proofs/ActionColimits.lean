import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.ModuleColimits

/-!
# The action of a Satake functor preserves small colimits in each variable

One colour from the source of a Satake functor acts on modules with labels.  The result preserves
small colimits in the sheaf on the spread prestack that gives the colour, and in the module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ModuleFibre.preservesColimitsInEachVariable_satakeFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.ModuleFibre

/-- **The colours of a Satake functor act on modules** with values that preserve small colimits in
the colour and in the module. -/
theorem preservesColimitsInEachVariable_satakeFamily {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {K : SSet.{u + 1}} [Quasicategory K]
    {D : K ⟶ fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s))}
    (hD : SSet.PreservesSmallColimits.{u} D)
    {g : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗ K ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (withModule (wholeObj n) s))}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj n) s)
      (fst _ _ ≫ fromSpreadSheaves X BG n) (snd _ _ ≫ D) g)
    {N : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗ K ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject s))}
    (hN : Carries (satakeFamily.proj hχ S) (colourAction n e) g N) :
    PreservesColimitsInEachVariable.{u} N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hU := isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG
    (ComposableArrows.mk₁ (colourAction n e)) (tuplePosition.{u} s)
  have := Prestack.quasicategory_qcoh (spreadPrestack X BG (Labels.{u} n))
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have hc := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
    have := (isCoCartesianFibration_satakeFamily hχ hS hG hL hA).1
    have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
      (Y := HeckeActionOperad.moduleObject s) rfl
    have := quasicategory_fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s))
    have he := isEquivalence_of_isIso (forgetSource hχ S (HeckeActionOperad.moduleObject s))
    have := he.2.1
    have hF := isEquivalence_fromSpreadSheaves X BG n
    have := hF.2.1
    have h₁ := (hg.1.comp_left (lift (𝟙 _) (SSet.const y))).comp_right (fibreMap S hS.choose _)
    have h₂ := hg.2.precomp (lift (𝟙 _) (SSet.const y))
    rw [← Category.assoc (lift _ _) (fst _ _), lift_fst, Category.id_comp, ← Category.assoc,
      Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc] at h₁
    rw [← Category.assoc, lift_snd, const_comp] at h₂
    refine preservesSmallColimits_of_comp_isEquivalence he ?_
    exact preservesSmallColimits_of_isColoured hL hG hA (r := (0 : Fin 1))
      (fun r => Subsingleton.elim (α := Fin 1) _ r) rfl rfl hU
      (PresentableObj.preservesSmallColimits_comp hF.preservesSmallColimits
        (hS.choose_spec.2 _)) ⟨h₁, (congrArg (Carries _ _ _ ·) (const_comp _ _)).mp
          (h₂.map rfl hc)⟩ ((hN.precomp _).map rfl hc)
  · have h₁ := hg.1.comp_left (lift (SSet.const x) (𝟙 K))
    have h₂ := hg.2.precomp (lift (SSet.const x) (𝟙 K))
    rw [← Category.assoc, ← Category.assoc, lift_fst, const_comp] at h₁
    rw [← Category.assoc, lift_snd, Category.id_comp] at h₂
    exact preservesSmallColimits_of_constantSource hS hL hG hA hU hD ⟨h₁, h₂⟩ (hN.precomp _)

end SatakeTheory.ModuleFibre
