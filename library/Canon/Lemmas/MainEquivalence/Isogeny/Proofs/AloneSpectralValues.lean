import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneColourValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneSheafImages
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SpectralAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Sections of colours of sheaves on local systems, for restricted representations

For a map of prestacks `W ⟶ W'`, sheaves on local systems for `W` have direct images for `W'`, and
colours for `W'` restrict to colours for `W`.  With new labels alone, the universal colours at the
direct image of a sheaf are the right adjoint of restriction at those of the sheaf.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_toAloneColours_spectralFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori MainEquivalence Opposite

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W W' : Prestack k} (r : W ⟶ W')

/-- **The universal colours at direct images of sheaves on local systems** are the right adjoint of
restriction at those of the sheaves. -/
theorem equivalent_toAloneColours_spectralFamily (hW : IsPerfectArtinStack (localSystems X W))
    (hW' : IsPerfectArtinStack (localSystems X W'))
    {hQ' : Quasicategory (QCoh (localSystems X W') : SSet.{u + 1})}
    {hQ : Quasicategory (QCoh (localSystems X W) : SSet.{u + 1})}
    {q : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ'⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (localSystemsMap X r))) q)
    {j' : (QCoh (localSystems X W') : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W'))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj' : j' ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X W' ≫ (fibre _ _).ι)
    {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W ≫ (fibre _ _).ι)
    {O : (QCoh (localSystems X W') : SSet.{u + 1}) _⦋0⦌}
    (Y' : OrbitEmbedding (plainProj (spectralFamily.proj X W')) (representationFamily.proj X W')
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W') (j'.app _ O))
    (Y : OrbitEmbedding (plainProj (spectralFamily.proj X W)) (representationFamily.proj X W)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W)
      (j.app _ ((underlyingPullback (localSystemsMap X r)).app _ O)))
    {h' : Quasicategory (aloneColours (representationFamily.proj X W'))}
    {h : Quasicategory (aloneColours (representationFamily.proj X W))}
    {P : (⟨_, h⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h'⟩} {adjP : InfinityCat.Adjunction
      (ObjectProperty.homMk (pulledMap _ (representationRestriction_proj X r) _)) P}
    (hP : adjP.IsOver (pullback.snd _ _) (pullback.snd _ _)) :
    AreNaturallyEquivalentOver (pullback.snd _ _)
      (_ ◁ (q.hom ≫ j' ≫ fibreMap Y'.map Y'.map_proj _) ≫ toAloneColours _)
      (_ ◁ (j ≫ fibreMap Y.map Y.map_proj _) ≫ toAloneColours _ ≫ P.hom) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hR' := isCoCartesianFibration_representationFamily X W'
  have hS := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hS' := SpectralFibration.isCoCartesianFibration_spectralFamily X W'
  have hq : IsCoCartesianFibration (plainProj (spectralFamily.proj X W)) :=
    .of_isPullback (.of_hasPullback _ _) hS
  have hq' : IsCoCartesianFibration (plainProj (spectralFamily.proj X W')) :=
    .of_isPullback (.of_hasPullback _ _) hS'
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X W)
  let g := plainRestriction X r
  have hg : g ≫ plainProj _ = plainProj _ := pullback.lift_snd _ _ _
  have hg₁ : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ spectralRestriction X r :=
    pullback.lift_fst _ _ _
  have hgc (e) (he : IsCoCartesianEdge (plainProj (spectralFamily.proj X W')) e) :
      IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) (g.app _ e) :=
    isCoCartesianEdge_pulledMap hS' _ (fun _ => isCoCartesianEdge_spectralRestriction X r) he
  obtain ⟨hE', hE, G, adjG, hG⟩ := exists_rightAdjoint_plainRestriction X r hW hW'
  refine equivalent_toAloneColours (i₁ := q.hom ≫ j') (i₂ := j)
    (ρ₁ := (_ ◁ q.hom) ≫ aloneSheaves X W') (ρ₂ := aloneSheaves X W) Y' Y hq' hR' hq hR hcol
    (isCoCartesianEdge_plainPart_colours hS (isCoCartesianEdge_spectralFamily_keepColours X W))
    (fun P => exists_value_spectralFamily X W (PlainOperator.forgetColours.app P)
      (fun _ => rfl) Function.bijective_id hcol) hg hgc (representationRestriction_proj X r) ?_ ?_
    hP hG ?_ (isRestrictedTo_aloneSheaves hj) ?_
  · have := hR.1
    rw [reassoc_of% hg₁, spectralRestriction_keepColours, ← Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · have hy : j' ≫ (fibre _ _).ι ≫ g =
        underlyingPullback (localSystemsMap X r) ≫ j ≫ (fibre _ _).ι := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hg₁, reassoc_of% hj', fromSheaves_spectralRestriction,
          Category.assoc, Category.assoc, hj]
      · rw [Category.assoc, Category.assoc, hg]
        exact ((congrArg (j' ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
            ((congrArg (j ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))).trans
              (comp_const _ _))).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hy (op ⦋0⦌)) O
  · have h := isRestrictedTo_aloneSheaves hj'
    refine ⟨by rw [Category.assoc, aloneSheaves_snd, whiskerLeft_fst], ?_⟩
    refine (h.2.comp_left (_ ◁ q.hom)).of_eq ?_ ?_ ?_
    · exact whiskerLeft_fst _ _
    · exact (whiskerLeft_snd_assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).symm
  · exact equivalent_aloneSheaves_rightAdjoint r adj hG

end SatakeTheory.CoarseFunctor

end
