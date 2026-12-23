import Canon.Lemmas.MainEquivalence.Isogeny.AloneLabels
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.TensorColours
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Restriction of representations has a right adjoint

Restriction of representations along a map of classifying stacks keeps values and colimits, and the
representations at a set of labels form a presentable ∞-category.  So restriction has a right
adjoint over the sets of labels.

## Main result

* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_representationRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory MainEquivalence

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd Hd' : Type u} [CommRing Hd] [HopfAlgebra k Hd] [CommRing Hd'] [HopfAlgebra k Hd']
  {W W' : Prestack k} {η : classifyingPoints k Hd ⟶ W.obj} {η' : classifyingPoints k Hd' ⟶ W'.obj}
  (r : W ⟶ W')

/-- The colours over a set of new labels are presentable. -/
theorem isPresentable_fibre_aloneColours (hHd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (s : (nerve AloneLabels.{u + 1}) _⦋0⦌) :
    ∃ _ : Quasicategory (fibre (pullback.snd (representationFamily.proj X W) (nerveMap
        (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.colours))) s :
          SSet.{u + 1}),
      InfinityCat.IsPresentable.{u} (fibre (pullback.snd (representationFamily.proj X W) (nerveMap
        (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.colours))) s :
          SSet.{u + 1}) := by
  obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨E, hE, -⟩ := exists_coloursOver_of_spreadSheaves X W
    (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.colours)
    (d := J) (LabelledOperator.colours_moduleObject J.label)
  let I : SurjectionIndex.{u} := ULift.up ⟨RanTuples.Labels J.card⟩
  have := hE.1
  have := hE.2.1
  have : Quasicategory ((spreadSheaves X W).obj I) := hE.1
  exact ⟨hE.2.1, hE.isPresentable_iff.1 (isPresentable_spreadSheaves X hη hHd I)⟩

variable (X) in
/-- **Restriction of representations has a right adjoint** over the sets of new labels. -/
theorem exists_rightAdjoint_representationRestriction (hHd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hHd' : HopfAlgebra.IsReductive k Hd')
    (hη' : IsClassifyingStack k Hd' η') :
    ∃ (h' : Quasicategory (aloneColours (representationFamily.proj X W')))
      (h : Quasicategory (aloneColours (representationFamily.proj X W)))
      (P : (⟨_, h⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h'⟩) (adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (pulledMap _ (representationRestriction_proj X r) _)) P),
      adj.IsOver (pullback.snd _ _) (pullback.snd _ _) := by
  let g := nerveMap (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙
    LabelledOperator.colours)
  let R := representationRestriction X r
  have hR := preservesValuesAndColimits_representationRestriction X r
  have hp := isCoCartesianFibration_representationFamily X W'
  have hq := isCoCartesianFibration_representationFamily X W
  have sp := IsPullback.of_hasPullback (representationFamily.proj X W') g
  have sq := IsPullback.of_hasPullback (representationFamily.proj X W) g
  have hp' := hp.of_isPullback sp
  have hq' := hq.of_isPullback sq
  have := hp'.1
  have := hq'.1
  have h₁ := quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X W') g)
  have h₂ := quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X W) g)
  let F := pulledMap _ (representationRestriction_proj X r) g
  have hF : F ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hF' : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R := pullback.lift_fst _ _ _
  have hFe (e) (he : IsCoCartesianEdge (pullback.snd (representationFamily.proj X W') g) e) :
      IsCoCartesianEdge (pullback.snd (representationFamily.proj X W) g) (F.app _ e) := by
    have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sp e).2 he
    rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp] at h
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
    rw [isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF' _) e).symm ▸ hR.2.1 _ h
  have hfib (s) : ∃ (h₁ : Quasicategory (fibre (pullback.snd (representationFamily.proj X W') g) s :
        SSet.{u + 1}))
      (h₂ : Quasicategory (fibre (pullback.snd (representationFamily.proj X W) g) s : SSet.{u + 1}))
      (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (InfinityCat.fibreMap F hF s)) G) := by
    obtain ⟨_, hC⟩ := isPresentable_fibre_aloneColours (X := X) hHd' hη' s
    obtain ⟨_, hD⟩ := isPresentable_fibre_aloneColours (X := X) hHd hη s
    obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sp (s := s) rfl
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := s) rfl
    have hc : InfinityCat.fibreMap F hF s =
        e'.hom ≫ InfinityCat.fibreMap R hR.1 _ ≫ e.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre _ _).ι, Category.assoc, he,
        Straightening.fibreMap_ι_assoc, hF', Category.assoc, Straightening.fibreMap_ι,
        reassoc_of% he']
    have := hp.1
    have := hq.1
    have := quasicategory_fibre (representationFamily.proj X W') (g.app _ s)
    have := quasicategory_fibre (representationFamily.proj X W) (g.app _ s)
    obtain ⟨G, hG⟩ := exists_rightAdjoint_of_preservesSmallColimits hC
      (hasSmallFillers_of_locallySmall hD.2.1) (isEquivalence_of_isIso (𝟙 _))
      (hc ▸ PresentableObj.preservesSmallColimits_comp
        (isEquivalence_of_isIso e'.hom).preservesSmallColimits
        (PresentableObj.preservesSmallColimits_comp (hR.2.2 _)
          (isEquivalence_of_isIso e.inv).preservesSmallColimits))
    exact ⟨_, _, G, hG⟩
  obtain ⟨P, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (M := ⟨_, h₁⟩) (N := ⟨_, h₂⟩)
    (r := pullback.snd _ _) (ρ := 𝟙 _) (ObjectProperty.homMk F) (Category.comp_id _) hF
    (hF ▸ isIsofibration_of_isCoCartesianFibration hp') hp' hq' hFe fun s => by
      obtain ⟨h₁, h₂, G, ⟨a⟩⟩ := hfib s
      refine ⟨h₁, h₂, G, a, fun y => isInvertibleEdge_of_edge_eq (f := Edge.id _)
        (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) _)
          _).symm) (isInvertibleEdge_id s)⟩
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve AloneLabels.{u + 1}).map θ.op s)
        (Subsingleton.elim _ _)
  exact ⟨h₁, h₂, P, adj, hF ▸ hadj⟩

end SatakeTheory.CoarseFunctor

end
