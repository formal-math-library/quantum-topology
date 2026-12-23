import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ColourObjects
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.OneLabelMiddle
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.Values
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.WholeClasses

/-!
# The sheaf of an object over one label

An object of the family of sheaves on the spectral spaces over the tuple with one label is a sheaf
on the points of the spectral space over one label. Suppose that it is pulled back from a sheaf on
the target `W`. On the middle space over one label, the class of the sheaf is then the pullback of
the class on `W` along the value at the label (`sheafClass_fromSpace`).
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack
open LanglandsSpectral.LineBundleMaps (exists_sectionSheaf_eq
  sheafClass_sectionSheaf_eq pointOf dgPointsMap_pointOf)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} (H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (W : Prestack k)
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))

/-- The only position of the colour with one label. -/
abbrev oneLabelPosition : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card :=
  (0 : Fin 1)

theorem eq_oneLabelPosition (s : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) :
    s = oneLabelPosition.{u} :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The operation with one label. -/
abbrev oneLabelOperation : FactorisationOperation.{u + 1} :=
  Operation.identity (steps 1) oneLabelPosition.{u}

omit [CharZero k] in
/-- The algebra of a point of the middle space is that of its point of the space. -/
theorem toSpace_toAlgebras (V : Over (operationTuples X).left) :
    middleSpace.toSpace k H V ≫ V.hom ≫ operationTuples.toAlgebras X =
      middleSpace.toAlgebras k H V := by
  simpa only [Category.assoc] using middleSpace.toSpace_hom k H V =≫ snd _ _

omit [CharZero k] in
/-- The operation of a point of the middle space is that of its point of the space. -/
theorem toSpace_toOperation (V : Over (operationTuples X).left) :
    middleSpace.toSpace k H V ≫ V.hom ≫ operationTuples.toOperation X =
      middleSpace.toOperation k H V := by
  simpa only [Category.assoc] using middleSpace.toSpace_hom k H V =≫ fst _ _

/-- The points over the only position, with the point of `W`. -/
theorem toIdentity_oneLabelValue
    (h : dgPointsOverMap _ (toSpace_toAlgebras H (spectralSpace X W)) ≫
        pullback.fst _ (toAnimated k) ≫ spectralSpace.toOperation X W =
      pullback.fst _ _ ≫ middleSpace.toOperation k H (spectralSpace X W)) :
    partPoints.toIdentity eq_oneLabelPosition (pullback.fst _ (toAnimated k) ≫
          middleSpace.toOperation k H (spectralSpace X W)) 0 ≫
        (operationDGPointsIso hM oneLabelOperation).inv ≫ dgPointsMap (oneLabelValue H W rfl hM) =
      partPoints.map _ h (wholeVertex 0) ≫ onePart ≫ dgValue _ (oneClassValue_proj X W) := by
  let v := pullback.fst (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k) ≫
    middleSpace.toOperation k H (spectralSpace X W)
  let T := partPoints.toIdentity eq_oneLabelPosition v 0
  have hT : T ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let F := operationDGPointsForget (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W)) oneLabelOperation
  let J := (operationDGPointsIso hM oneLabelOperation).inv
  have hF : J ≫ (dgPoints _).ι ≫ fst _ _ = F := (Iso.inv_comp_eq _).2
    (operationDGPointsIso_hom_forget hM oneLabelOperation).symm
  let pt : partPoints v (wholeVertex 0) ⟶ middleSpace k H (spectralSpace X W) :=
    pullback.snd _ _ ≫ pullback.fst _ _
  have hTF : (T ≫ F) ≫ pullback.snd _ _ = pt :=
    (Category.assoc _ _ _).trans ((congrArg (T ≫ ·) (operationDGPointsForget_snd _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hT)))
  have l₁ : ((T ≫ F) ≫ oneClassPoint H X W rfl) ≫ (oneClassPoints X W).ι =
      pt ≫ middleSpace.toSpace k H (spectralSpace X W) :=
    (Category.assoc _ _ _).trans ((congrArg ((T ≫ F) ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ middleSpace.toSpace k H _) hTF)))
  have l₂ : ((partPoints.map _ h (wholeVertex 0) ≫ onePart) ≫ Subcomplex.fromPreimage _ _) ≫
      (oneClassPoints X W).ι = pt ≫ middleSpace.toSpace k H (spectralSpace X W) :=
    (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (partPoints.map _ h _ ≫ ·)
      (onePart_ι X W)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))))))
  have h₁ := (cancel_mono (oneClassPoints X W).ι).1 (l₁.trans l₂.symm)
  have d₁ : dgPointsMap (oneLabelValue (ρ := oneLabelOperation) H W rfl hM) ≫ pointOf W =
      pointOf _ ≫ oneClassPoint (ρ := oneLabelOperation) H X W rfl ≫ oneClassValue X W :=
    dgPointsMap_pointOf _
  have d₂ : dgValue _ (oneClassValue_proj X W) ≫ pointOf W =
      Subcomplex.fromPreimage _ _ ≫ oneClassValue X W :=
    (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)
  have key : ∀ {A B C D E G I : SSet.{u + 1}} {t : A ⟶ B} {j : B ⟶ C} {m : C ⟶ D} {q : D ⟶ E}
      {r : C ⟶ G} {s : G ⟶ I} {v : I ⟶ E}, m ≫ q = r ≫ s ≫ v →
        (t ≫ j ≫ m) ≫ q = ((t ≫ j ≫ r) ≫ s) ≫ v := fun h => by
    simp only [Category.assoc, h]
  refine (isPullback_dgPoints W).hom_ext ?_ ?_
  · refine (key d₁).trans ((congrArg (fun f => ((T ≫ f) ≫ _) ≫ _) hF).trans
      ((congrArg (· ≫ oneClassValue X W) h₁).trans ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) d₂.symm).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  · have a₁ : J ≫ dgPointsMap (oneLabelValue H W rfl hM) ≫ dgPoints.algebra W =
        pullback.snd _ _ ≫ pullback.snd _ _ :=
      (congrArg (J ≫ ·) (dgPointsMap_algebra _)).trans ((Iso.inv_comp_eq _).2
        (operationDGPointsIso_hom_base hM oneLabelOperation).symm)
    have a₂ : onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ dgPoints.algebra W =
        pullback.snd _ _ ≫ pullback.snd _ _ :=
      (congrArg (onePart ≫ ·) (dgValue_algebra _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pullback.snd _ _) (partPoints.toPart_ι _)))
    have l : ∀ {A B C D E : SSet.{u + 1}} {t : A ⟶ B} {j : B ⟶ C} {m : C ⟶ D} {q : D ⟶ E}
        {r : B ⟶ E}, j ≫ m ≫ q = r → (t ≫ j ≫ m) ≫ q = t ≫ r := fun h => by
      rw [Category.assoc, Category.assoc, h]
    refine (l a₁).trans (Eq.trans ?_ (l a₂).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hT).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _))))).symm

/-- **The sheaf over one label of a sheaf on `W`**, pulled back to the middle space. -/
theorem sheafClass_fromSpace
    {O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
    (h : O.1 = wholeVertex 0) {E : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (e : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
      (onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W E)) {m}
    (hm : ((colourObjects hM eq_oneLabelPosition).app _ m).1 =
      (middleSheaves.fromSpace k H (spectralSpace X W)).app _ O) :
    sheafClass m = pullbackClass (oneLabelValue H W rfl hM) (sheafClass E) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨σ, s, hs⟩ := O
  obtain rfl : σ = wholeVertex 0 := h
  rw [pullbackClass_sheafClass]
  refine sheafClass_eq_of_sectionMap ?_
  rw [sectionMap_pullback]
  let v := pullback.fst (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k) ≫
    middleSpace.toOperation k H (spectralSpace X W)
  have := SpectralFibre.isIso_toIdentity_zero eq_oneLabelPosition v
  let T := partPoints.toIdentity eq_oneLabelPosition v 0
  let I := operationDGPointsIso hM oneLabelOperation
  let r := partPoints.map _ (dgPointsOverMap_operation (toSpace_toOperation H (spectralSpace X W))
    (toSpace_toAlgebras H (spectralSpace X W))) (wholeVertex 0)
  have h₁ : T ≫ I.inv ≫ sectionMap _ m = r ≫ s :=
    (colourObjects_value hM eq_oneLabelPosition m).symm.trans
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hm).2))
  have h₂ : T ≫ I.inv ≫ dgPointsMap (oneLabelValue H W rfl hM) = r ≫ onePart ≫ dgValue _ _ :=
    toIdentity_oneLabelValue H W hM _
  have key : ∀ {Z : SSet.{u + 1}} {f : (dgPoints _ : SSet.{u + 1}) ⟶ Z} {g},
      T ≫ I.inv ≫ f = g → f = (I.hom ≫ inv T) ≫ g := fun h => by
    rw [← h, Category.assoc, IsIso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have e' : AreNaturallyEquivalentOver (moduleFamilyProj k) s
      (onePart ≫ dgValue _ (oneClassValue_proj X W) ≫ sectionMap W E) :=
    (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) (Category.id_comp s)).mp e
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left ((I.hom ≫ inv T) ≫ r) e'
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mpr h₃
  · exact (key h₁).trans (Category.assoc _ _ _).symm
  · have l : ∀ {A B C D G I : SSet.{u + 1}} {j : A ⟶ B} {r : B ⟶ C} {o : C ⟶ D} {d : D ⟶ G}
        {q : G ⟶ I}, (j ≫ r ≫ o ≫ d) ≫ q = (j ≫ r) ≫ o ≫ d ≫ q := by
      simp only [Category.assoc, implies_true]
    exact (congrArg (· ≫ sectionMap W E) (key h₂)).trans l

end SatakeTheory
