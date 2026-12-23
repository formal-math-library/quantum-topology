import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SingleLabel
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects
import Canon.Lemmas.SatakeTheory.TupleFibre.PulledSections
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.MarkedValue

/-!
# Representations over one label come from the value at the label

A map to a stack `W` from the formal neighbourhood of one point of the curve is given by its value
at the point.  So every representation over the colour with one label is pulled back from a sheaf on
the pairs of a point of the curve and a point of `W`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valuedColourPoints X W`: the pairs.
* `SatakeTheory.MainEquivalence.evaluateColour X W`: the value at the point.
* `SatakeTheory.MainEquivalence.exists_pullFromValues_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsTheory DerivedGeometry.Prestack
open LanglandsTheory.RanTuples (wholeObj wholeOperation Labels atWholeChains isPullback_powerSection
  spreadRestriction)
open LanglandsTheory.SpectralFibre (isIso_toIdentity_zero)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The tuples of one point of the curve with a point of `W`, with their dg algebras. -/
abbrev valuedColourPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (wholeOperation 0)) :
      Δ[0] ⟶ nerve FactorisationOperation.{u + 1})
    (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫ valuedTuples.toOperation X W)

/-- The value at the label of a map to `W` from the neighbourhood of one point. -/
def evaluateColour : colourPoints X W 0 ⟶ valuedColourPoints X W :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫
    dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W)) (by
      rw [Category.assoc, dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc,
        evaluateLabels_toOperation]
      exact pullback.condition)

/-- **The pairs as points of the product**: maps from a neighbourhood go to their values. -/
theorem exists_toDgPoints : ∃ j : valuedColourPoints X W ⟶
      (dgPoints (prod W (tuplesDeRham X (Labels.{u} 0))) : SSet.{u + 1}),
    j ≫ dgPoints.algebra _ = pullback.snd _ _ ≫ pullback.snd _ _ ∧
      evaluateColour X W ≫ j = colourPoints.toDgPoints X W 0 ≫
        dgPointsMap (prod.lift (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0))
          (spreadProj X W (Labels 0))) := by
  let ω := pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫
    valuedTuples.toOperation X W
  let T : partPoints ω (wholeVertex 0) ⟶ valuedColourPoints X W :=
    partPoints.toIdentity (π := FactorisationOperad.toFinPtd) (X := wholeObj.{u} 0)
      (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) ω 0
  have : IsIso T := isIso_toIdentity_zero _ ω
  have hT : T ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let p : valuedColourPoints X W ⟶ (valuedTuples X W).left := pullback.snd _ _ ≫ pullback.fst _ _
  let a : valuedColourPoints X W ⟶ DGAlgebra k := pullback.snd _ _ ≫ pullback.snd _ _
  have hp : p ≫ valuedTuples.toAlgebras X W = a ≫ toAnimated k := by
    simp only [p, a, Category.assoc, pullback.condition]
  let v : valuedColourPoints X W ⟶ W.points :=
    inv T ≫ partPoints.toPart (wholeVertex_mem X W) ≫ Subcomplex.fromPreimage _ _ ≫ onlyValue X W
  have hv : v ≫ W.proj = a ≫ toAnimated k := by
    rw [← hp, Category.assoc, IsIso.inv_comp_eq, Category.assoc, Category.assoc, onlyValue_proj]
    simp only [p, ← Category.assoc]
    refine congrArg (· ≫ valuedTuples.toAlgebras X W) ?_
    rw [hT]
    exact congrArg (· ≫ pullback.fst _ _) (partPoints.toPart_ι (wholeVertex_mem X W))
  have ht : (p ≫ (valuedTuples X W).hom) ≫ (operationTuples X).hom =
      (a ≫ toAnimated k) ≫ atWholeChains 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h := pullback.condition (f := (SSet.const (nerveEquiv.symm (wholeOperation 0)) :
        Δ[0] ⟶ nerve FactorisationOperation.{u + 1})) (g := ω)
      simp only [Category.assoc, atWholeChains, lift_fst] at h ⊢
      exact h.symm
    · simp only [Category.assoc, atWholeChains, lift_snd, Category.comp_id]
      exact hp
  let t := (isPullback_powerSection X 0).lift (p ≫ (valuedTuples X W).hom) (a ≫ toAnimated k) ht
  have ht' : t ≫ (tuplesDeRham X (Labels.{u} 0)).proj = a ≫ toAnimated k :=
    (isPullback_powerSection X 0).lift_snd _ _ _
  let y : valuedColourPoints X W ⟶ (prod W (tuplesDeRham X (Labels.{u} 0))).points :=
    pullback.lift v t (hv.trans ht'.symm)
  have hy : y ≫ (prod W (tuplesDeRham X (Labels.{u} 0))).proj = a ≫ toAnimated k :=
    (pullback.lift_snd_assoc _ _ _ _).trans ht'
  have hq : evaluateColour X W ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W) :=
    pullback.lift_snd _ _ _
  have ha : evaluateColour X W ≫ a = colourPoints.toDGAlgebra X W 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hq).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_snd _ _ _))))
  have hp' : evaluateColour X W ≫ p = colourPoints.toPoints X W 0 ≫ (evaluateLabels X W).left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) hq).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
        (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm)))
  let L := Prestack.prod.lift (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0))
    (spreadProj X W (Labels 0))
  refine ⟨dgPointFamily y a hy, dgPointFamily_algebra _ _ _, dgPoints_hom_ext ?_ ?_⟩
  · have e : dgPointsMap L ≫ (dgPoints _).ι ≫ fst _ _ =
        ((dgPoints _).ι ≫ fst _ _) ≫ Hom.points L := by
      rw [dgPointsMap, SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
        Category.assoc]
    refine Eq.trans (b := evaluateColour X W ≫ y) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (dgPointFamily_points _ _ _)))
        (Eq.trans (b := colourPoints.toSpread X W 0 ≫ Hom.points L) ?_ ?_)
    · refine pullback.hom_ext ?_ ?_
      · let I := wholeIdentity X W 0
        have : IsIso I := isIso_toIdentity_zero _ _
        have h₁ : I ≫ evaluateColour X W = wholeValues X W ≫ T := by
          refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
          rw [Category.assoc, hq, Category.assoc, hT]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointsOverMap _ _)
            (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _).symm)
        have h₂ : evaluateColour X W ≫ v = colourPoints.toSpread X W 0 ≫
            Hom.points (Tori.entryValue X W ⟨0⟩) := by
          refine (cancel_epi I).1 (Eq.trans ?_ ((markedValue_eq_onlyValue X W).symm.trans
            (markedValue_eq_entryValue 0)))
          rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc]
          simp only [Category.assoc]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (h₂.trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm))
      · have h₃ : colourPoints.toSpread X W 0 ≫ Hom.points (spreadProj X W (Labels 0)) =
            colourPoints.toTuples X W 0 :=
          (Category.assoc _ _ _).trans ((congrArg (colourPoints.toPower X W 0 ≫ ·)
            (Over.w (spreadRestriction X W 0))).trans (pullback.lift_snd _ _ _))
        have h₄ : evaluateColour X W ≫ t = colourPoints.toTuples X W 0 := by
          refine (isPullback_powerSection X 0).hom_ext ?_ ?_
          · rw [Category.assoc, IsPullback.lift_fst, colourPoints.toTuples_powerSection,
              ← Category.assoc, hp', Category.assoc]
            exact congrArg (_ ≫ ·) (Over.w (evaluateLabels X W))
          · rw [Category.assoc, IsPullback.lift_snd, colourPoints.toTuples_proj, ← Category.assoc,
              ha]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((h₄.trans h₃.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm))
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ Hom.points _) (colourPoints.toDgPoints_point X W 0))))).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointFamily_algebra _ _ _)).trans
      (ha.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointsMap_algebra _)).trans
        (colourPoints.toDgPoints_algebra X W 0))).symm))

variable [CharZero k]

/-- **Sheaves on the product** as sheaves on the tuples with a point of `W` at each label. -/
theorem exists_valuedSheaves :
    ∃ S : (QCoh (prod W (tuplesDeRham X (Labels.{u} 0))) : SSet.{u + 1}) ⟶
        fibre (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))
          (nerveEquiv.symm (wholeObj.{u} 0)),
      underlyingPullback (Prestack.prod.lift (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0))
          (spreadProj X W (Labels 0))) ≫ fromSpreadSheaves X W 0 ≫ (fibre _ _).ι =
        S ≫ (fibre _ _).ι ≫ pullFromValues X W := by
  obtain ⟨j, hj, hq⟩ := exists_toDgPoints X W
  let L := Prestack.prod.lift (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0))
    (spreadProj X W (Labels 0))
  let S := correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := wholeObj.{u} 0) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫ valuedTuples.toOperation X W)
    (pullback.snd _ _) (moduleFamilyProj k) (dgPoints.algebra _) j hj
  refine ⟨S, ?_⟩
  have hj' : (colourPoints.toDgPoints X W 0 ≫ dgPointsMap L) ≫ dgPoints.algebra _ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointsMap_algebra L)).trans
      (colourPoints.toDgPoints_algebra X W 0))
  have hE : fromSpreadSheaves X W 0 ≫ (fibre _ _).ι =
      correspondenceFamily.ofSections (π := FactorisationOperad.toFinPtd) (X := wholeObj.{u} 0)
        (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
          representationPoints.toOperation X W) (pullback.snd _ _) (moduleFamilyProj k)
        (dgPoints.algebra _) (colourPoints.toDgPoints X W 0)
        (colourPoints.toDgPoints_algebra X W 0) :=
    Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)
  have hS : S ≫ (fibre _ _).ι =
      correspondenceFamily.ofSections (π := FactorisationOperad.toFinPtd) (X := wholeObj.{u} 0)
        (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (pullback.fst (valuedTuples.toAlgebras X W) (toAnimated k) ≫
          valuedTuples.toOperation X W) (pullback.snd _ _) (moduleFamilyProj k)
        (dgPoints.algebra _) j hj :=
    Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)
  refine (congrArg (underlyingPullback L ≫ ·) hE).trans
    ((underlyingPullback_ofSections _ L _ _ hj').trans (Eq.trans ?_
      ((congrArg (· ≫ pullFromValues X W) hS).symm.trans (Category.assoc _ _ _))))
  refine Eq.trans ?_ (ofSections_pullback _ _ _ _ _ j hj
    (dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W)) _
      (pullback.lift_snd _ _ _) (q := evaluateColour X W) (pullback.lift_snd _ _ _)).symm
  congr 1
  exact hq.symm

variable {W}

/-- **Representations over one label** come from the value at the label. -/
theorem exists_pullFromValues_iso [IsSeparated X.hom] (hW : IsDerivedStack W.obj)
    (A : (indexFunctor (representationFamily.proj X W)).Fiber (wholeObj.{u} 0)) :
    ∃ (a : (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W)
        (valuedTuples.toAlgebras X W))).Fiber (wholeObj.{u} 0))
      (i : (mapHo (pullFromValues X W)).obj a.1 ≅ A.1),
      (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (wholeObj.{u} 0)) i.hom := by
  obtain ⟨S, hS⟩ := exists_valuedSheaves X W
  let L := Prestack.prod.lift (Tori.entryValue X W (⟨0⟩ : Labels.{u} 0))
    (spreadProj X W (Labels 0))
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  let : Unique (Labels.{u} 0) :=
    ⟨⟨⟨0⟩⟩, fun _ => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)⟩
  have hL := LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence
    (CoarseFunctor.isPointwiseEquivalence_entryValue X hW (κ := Labels.{u} 0))
  have h₁ : (mapHo (underlyingPullback L)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_of_isEquivalence L hL)
  have h₂ : (mapHo (fromSpreadSheaves X W 0)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_fromSpreadSheaves X W 0)
  have hR := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  have h₃ := isEquivalence_fibreToFiber (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} 0))
  let G := mapHo (underlyingPullback L) ⋙ mapHo (fromSpreadSheaves X W 0) ⋙
    fibreToFiber (representationFamily.proj X W) (nerveEquiv.symm (wholeObj.{u} 0))
  have : G.IsEquivalence := inferInstance
  let F := G.objPreimage A
  let e : G.obj F ≅ A := G.objObjPreimageIso A
  let a := (fibreToFiber (sheafFamily.proj (valuedTuples.toOperation X W)
    (valuedTuples.toAlgebras X W)) (nerveEquiv.symm (wholeObj.{u} 0))).obj ((mapHo S).obj F)
  have ha : (mapHo (pullFromValues X W)).obj a.1 = (G.obj F).1 := by
    have h := congrArg (fun f => (mapHo f).obj F) hS
    simp only [mapHo_comp] at h
    exact h.symm
  exact ⟨a, eqToIso ha ≪≫ Functor.Fiber.fiberInclusion.mapIso e,
    (IsHomLift.comp_eqToHom_lift_iff _ _ _ ha).2 e.hom.2⟩

end SatakeTheory.MainEquivalence
