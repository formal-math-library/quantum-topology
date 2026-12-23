import Canon.MainEquivalence.FramePoint

/-!
# Rational frames are rational points on two charts

A rational frame of a bundle on a curve is a point, over the field of rational functions, of its
restriction to the overlap of two charts.

## Main results

* `SatakeTheory.MainEquivalence.bijective_ofPoint`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open ClassicalLanglands HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

variable (X) in
omit [IsAlgClosed k] in
/-- The generic point is the spectrum of the rational functions. -/
theorem isIso_fst_genericToSpec :
    IsIso (fst (genericOver X) ((algSpec (.of k)).obj (op (.of k k))) ≫ genericToSpec X) := by
  have h : IsIso (genericToSpec X) :=
    have : IsIso ((Over.forget _).map (genericToSpec X)) := inferInstanceAs (IsIso (𝟙 _))
    isIso_of_reflects_iso _ (Over.forget _)
  have h' : IsIso (fst (genericOver X) ((algSpec (.of k)).obj (op (.of k k)))) := by
    refine ⟨lift (𝟙 _) (Over.homMk (genericOver X).hom ((congrArg ((genericOver X).hom ≫ ·)
      (Spec.map_id _)).trans (Category.comp_id _))), hom_ext_fst ?_, lift_fst _ _⟩
    simp
  infer_instance

/-- **Rational frames are rational points** of the restriction to two charts. -/
theorem bijective_ofPoint (B : Restriction C ⟨.of k k, T⟩) :
    Function.Bijective (RationalFrame.ofPoint B) := by
  have hq := (B.family.ι₀.isBaseChange.comp B.isRealisation.isBaseChange₀).isPullback
  have hi := isIso_fst_genericToSpec X
  let e := asIso (fst (genericOver X) ((algSpec (.of k)).obj (op (.of k k))) ≫ genericToSpec X)
  have hp (s : B.family.RationalPoint (FunctionField.ofOverlap C)) :
      B.family.P.specPoint s.eval ≫ B.family.P.torsor.proj =
        algHomEquivSpec (FunctionField.ofOverlap C) :=
    (B.family.P.specPoint_proj s.eval).trans (congrArg _ (AlgHom.ext s.eval_algebraMap))
  refine ⟨fun ⟨s, hs⟩ ⟨s', hs'⟩ h ↦ ?_, fun f ↦ ?_⟩
  · have h' : B.family.P.specPoint s ≫ B.family.ι₀.specMap ≫ B.map₀ =
        B.family.P.specPoint s' ≫ B.family.ι₀.specMap ≫ B.map₀ := by
      rw [← cancel_epi e.hom]
      exact (Category.assoc _ _ _).trans ((congrArg RationalFrame.hom h).trans
        (Category.assoc _ _ _).symm)
    obtain rfl : s = s' := algHomEquivSpec.injective
      (hq.hom_ext h' ((hp ⟨s, hs⟩).trans (hp ⟨s', hs'⟩).symm))
    rfl
  · have hf : (e.inv ≫ f.hom) ≫ T.proj = algHomEquivSpec (FunctionField.ofOverlap C) ≫
        algHomEquivSpec ((C.toTwoChartCurve.res₀ k).restrictScalars k) ≫ C.chart₀ k := by
      refine hom_ext_fst ?_
      rw [← cancel_epi e.hom]
      refine Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) (genericToSpec_ofOverlap C).symm).trans ?_)
      · simp only [Category.assoc, e.hom_inv_id_assoc]
        rw [reassoc_of% f.hom_proj]
        exact whiskerRight_fst _ _
      · exact (congrArg (fst _ _ ≫ genericToSpec X ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm).trans (Category.assoc _ _ _).symm
    let z := hq.lift (e.inv ≫ f.hom) (algHomEquivSpec (FunctionField.ofOverlap C)) hf
    have hz : B.family.P.specPoint (algHomEquivSpec.symm z) = z :=
      algHomEquivSpec.apply_symm_apply z
    have he (a) : algHomEquivSpec.symm z (algebraMap _ B.family.P a) =
        FunctionField.ofOverlap C a := by
      refine DFunLike.congr_fun (algHomEquivSpec.injective (a₁ := (algHomEquivSpec.symm z).comp
        (IsScalarTower.toAlgHom k _ B.family.P)) ?_) a
      rw [← AffineTorsor.specPoint_proj, hz]
      exact hq.lift_snd _ _ _
    have hf' : (RationalFrame.ofPoint B ⟨algHomEquivSpec.symm z, he⟩).hom = f.hom := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun w ↦ e.hom ≫ w ≫ B.family.ι₀.specMap ≫ B.map₀) hz).trans ?_
      exact (congrArg (e.hom ≫ ·) (hq.lift_fst _ _ _)).trans (e.hom_inv_id_assoc f.hom)
    obtain ⟨f, hf₀⟩ := f
    exact ⟨⟨_, he⟩, (RationalFrame.mk.injEq ..).mpr hf'⟩

end SatakeTheory.MainEquivalence
