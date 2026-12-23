import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductWeights
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardSwap
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Weights of the multiplicative group

Let `Z` be a classifying stack of the multiplicative group.  Over any prestack `D` sheaves on
`Z × D` split into weights along the projection to `D`, by the powers of a generating line bundle
on `Z`.  Pushforward to `D` satisfies the projection formula and base change from the point, so it
sends the unit to the unit and kills the non-trivial powers; tensor products of sheaves on `D`, of
dualisable sheaves on the point and of the powers detect.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.exists_dualisable_powers`: detection on `Z`.
* `SatakeTheory.Tori.hasWeights_zpow`: the weights of the multiplicative group.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (IsZero HasZeroObject)

noncomputable section

namespace SatakeTheory.Tori

/-- Where the exchange maps of a square of adjunctions are invertible, the unit of the second is
invertible at the images of the objects where the unit of the first is. -/
theorem isIso_unit_app_of_exchange {A B A' B' : Type*} [Category* A] [Category* B] [Category* A']
    [Category* B'] {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} {R : B ⥤ A}
    {R' : B' ⥤ A'} (adj : P ⊣ R) (adj' : P' ⊣ R') (α : Q ⋙ P' ≅ P ⋙ Q') (e : Q' ⋙ R' ≅ R ⋙ Q)
    (he : ∀ N, P'.map (e.inv.app N) ≫ adj'.counit.app _ =
      α.hom.app (R.obj N) ≫ Q'.map (adj.counit.app N)) (M : A) [IsIso (adj.unit.app M)] :
    IsIso (adj'.unit.app (Q.obj M)) := by
  have h : adj'.unit.app (Q.obj M) ≫ R'.map (α.hom.app M) =
      Q.map (adj.unit.app M) ≫ e.inv.app (P.obj M) := by
    refine (adj'.homEquiv _ _).symm.injective ?_
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm]
    have h₁ : (adj'.homEquiv _ _).symm (adj'.unit.app (Q.obj M)) = 𝟙 _ :=
      (adj'.homEquiv_counit _ _ _).trans (adj'.left_triangle_components _)
    have h₂ : (adj'.homEquiv _ _).symm (e.inv.app (P.obj M)) =
        α.hom.app _ ≫ Q'.map (adj.counit.app (P.obj M)) :=
      (adj'.homEquiv_counit _ _ _).trans (he _)
    have h₃ := α.hom.naturality_assoc (adj.unit.app M) (Q'.map (adj.counit.app (P.obj M)))
    rw [h₁, Category.id_comp]
    refine Eq.trans ?_ ((congrArg (P'.map (Q.map (adj.unit.app M)) ≫ ·) h₂).trans h₃).symm
    refine (Category.comp_id _).symm.trans (congrArg (α.hom.app M ≫ ·) ?_)
    exact (Q'.map_id _).symm.trans ((congrArg Q'.map (adj.left_triangle_components M)).symm.trans
      (Q'.map_comp _ _))
  have : IsIso (adj'.unit.app (Q.obj M) ≫ R'.map (α.hom.app M)) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (R'.map (α.hom.app M))

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback preserves zero objects. -/
theorem isZero_colourPullback {X Y : Prestack k} (φ : X ⟶ Y) {A : sheafColours Y} (hA : IsZero A) :
    IsZero ((colourPullback φ).obj A) := by
  have := quasicategory_dgAlgebra k
  have := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  have : ∀ V : Prestack k, Quasicategory (underlyingSSet (sheafTensor V)) := this
  obtain ⟨s, hs⟩ := exists_fibreObj_eq (sheafTensor Y) A.1 A.2
  obtain rfl : A = objColour s := Subtype.ext hs.symm
  have h₀ := fun V : Prestack k => (isStableCategory_qcoh V).exists_zero
  have h := isZeroVertex_app_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field φ) (h₀ _)
    (isZeroVertex_of_isZero_objColour (C := sheafTensor Y) (h₀ Y) hA)
  exact isZero_objColour (C := sheafTensor X) h

variable {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {g : (SheafClasses Z)ˣ}

/-- There are no maps from sheaves on the point to the non-trivial powers of a generating line
bundle. -/
theorem subsingleton_hom_zpow (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁) {d : ℤ} (hd : d ≠ 0)
    {x : sheafColours Z} (hx : toSkeleton x = Units.val (g ^ d)) (s : sheafColours (point k)) :
    Subsingleton ((colourPullback (toPoint Z)).obj s ⟶ x) := by
  have := quasicategory_dgAlgebra k
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  obtain ⟨g', hg', hpow⟩ := hL.1.exists_sheafClass_zpow
  obtain rfl : g' = g := Units.ext (hg'.trans hg.symm)
  obtain ⟨N, hN, hNd⟩ := hpow d
  obtain ⟨t, ⟨i⟩⟩ := exists_iso_colourAt (C := sheafTensor (point k)) s
  obtain ⟨j⟩ : Nonempty (x ≅ (toSheafColours Z).obj (hoObj N)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hx.trans hNd.symm)
  have h := subsingleton_hom_pullback_toPoint_of_isLineBundle hη hN (fun he => hd
    (LanglandsStatement.eq_zero_of_toSkeleton_zpow_eq_one hη (isSymmetricMonoidal_qcoh Z) hL hg
      (hNd.symm.trans ((sheafClass_eq_iff.2 he).trans (sheafClass_structureSheaf Z))))) t
  refine (((colourPullback (toPoint Z)).mapIso i.symm ≪≫
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (toPoint Z))).app
      (hoObj t)).homCongr j).subsingleton_congr.2 ?_
  exact (Functor.FullyFaithful.ofFullyFaithful (toSheafColours Z)).homEquiv.subsingleton_congr.1 h

/-- Dualisable sheaves on the point, tensored with the powers of a generating line bundle, are
dualisable sheaves that detect. -/
theorem exists_dualisable_powers (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁)
    {x : ℤ → sheafColours Z} (hx : ∀ d, toSkeleton (x d) = Units.val (g ^ d)) :
    ∃ (κ : Type u) (n : κ → sheafColours (point k)),
      (∀ i : κ × ℤ, ∃ A, Nonempty (ExactPairing
        ((colourPullback (toPoint Z)).obj (n i.1) ⊗ x i.2) A)) ∧
      ∀ V, (∀ i : κ × ℤ,
        Subsingleton ((colourPullback (toPoint Z)).obj (n i.1) ⊗ x i.2 ⟶ V)) → IsZero V := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hZ := isPerfectArtinStack_of_isClassifyingStack hη
  have hP := isPerfectArtinStack_pointPrestack k
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (isStableCategory_qcoh Y).quasicategory
  have hmul : ∀ d, Nonempty (x d ⊗ x (-d) ≅ 𝟙_ _) := fun d =>
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, hx, hx, ← Units.val_mul, zpow_neg, mul_inv_cancel]
      rfl)
  have hpair : ∀ d, Nonempty (ExactPairing (x d) (x (-d))) := fun d => by
    have h := hmul (-d)
    rw [neg_neg] at h
    exact ⟨(ExactPairing.exists_of_tensorIso (hmul d).some.symm h.some).choose⟩
  obtain ⟨κ, n, hn, hdet⟩ := hP.exists_dualisable_detecting hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange (toPoint Z) (hQ _)
    (hQ _) hZ hP
  obtain ⟨R, ⟨adjR⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hq (point k))
    (D := qcohMonoidal hq Z) (isSymMonFunctor_pullback hq (toPoint Z)) adj
  let adjF : colourPullback (toPoint Z) ⊣ R := adjR
  refine ⟨κ, n, fun i => ?_, fun V hV => ?_⟩
  · obtain ⟨A, ⟨p⟩⟩ := hn i.1
    obtain ⟨p'⟩ := hpair i.2
    let _ := Functor.Monoidal.mapExactPairing (colourPullback (toPoint Z)) (n i.1) A
    exact ⟨x (-i.2) ⊗ (colourPullback (toPoint Z)).obj A, ⟨ExactPairing.tensor⟩⟩
  · have key : ∀ d s, Subsingleton ((colourPullback (toPoint Z)).obj s ⊗ x d ⟶ V) := fun d s => by
      obtain ⟨p⟩ := hpair d
      have hz : IsZero (R.obj (V ⊗ x (-d))) := hdet _ fun a =>
        (adjF.homEquiv _ _).subsingleton_congr.1
          ((tensorRightHomEquiv _ (x d) (x (-d)) V).subsingleton_congr.1 (hV (a, d)))
      exact (tensorRightHomEquiv _ (x d) (x (-d)) V).subsingleton_congr.2
        ((adjF.homEquiv s _).subsingleton_congr.2 ⟨fun a b => hz.eq_of_tgt a b⟩)
    have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
    obtain ⟨v, ⟨e⟩⟩ := exists_iso_colourAt (C := sheafTensor Z) V
    refine (IsZero.of_full_of_faithful_of_isZero (toSheafColours Z).inv _ ?_).of_iso e.symm
    refine (RK1.isZero_of_forall_pullback_mul_zpow hη hL hg v fun d s c hc => ?_).of_iso
      ((toSheafColours Z).asEquivalence.unitIso.app (hoObj v)).symm
    refine (Functor.FullyFaithful.ofFullyFaithful
      (toSheafColours Z)).homEquiv.subsingleton_congr.2 ?_
    obtain ⟨i⟩ : Nonempty ((toSheafColours Z).obj (hoObj c) ≅
        (colourPullback (toPoint Z)).obj ((toSheafColours (point k)).obj (hoObj s)) ⊗ x d) :=
      CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
        rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, hx]
        exact hc)
    exact (i.homCongr e).subsingleton_congr.2 (key d _)

/-- Along the projection from the fibre product over the point sheaves split into weights. -/
theorem hasWeightsAlong_fst (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁) (D : Prestack k) :
    HasWeightsAlong (fibreProduct.fst (toPoint D) (toPoint Z)) fun d : ℤ =>
      pullbackClass (fibreProduct.snd (toPoint D) (toPoint Z)) (Units.val (g ^ d)) := by
  intro o ho
  replace ho : ∀ d, toSkeleton (o d) =
    pullbackClass (fibreProduct.snd (toPoint D) (toPoint Z)) (Units.val (g ^ d)) := ho
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hZ := isPerfectArtinStack_of_isClassifyingStack hη
  have hP := isPerfectArtinStack_pointPrestack k
  let f := toPoint Z
  let π := toPoint D
  have hπl : leftFibrations (dgPointsMap π) := leftFibrations_dgPointsMap _ D.property
  -- pushforward, and base change to the point
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_fst hq f hZ hP π hπl
  obtain ⟨R', ⟨adj'⟩, -⟩ := exists_adjunction_homotopyColours
    (isSymMonFunctor_pullback hq (fibreProduct.fst π f)) adj
  obtain ⟨⟨G₀, ⟨adj₀⟩⟩, -⟩ := pathReplacement.exists_pushforward_proj hq
    (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
    f hZ hP
  obtain ⟨R, ⟨adjR⟩, -⟩ := exists_adjunction_homotopyColours
    (isSymMonFunctor_pullback hq (pathReplacement.proj f)) adj₀
  obtain ⟨e, he⟩ := exists_exchangeIso hq f hZ hP π hπl adjR adj'
  let F := colourPullback (fibreProduct.fst π f)
  let adjF : F ⊣ R' := adj'
  let adjP : colourPullback (pathReplacement.proj f) ⊣ R := adjR
  -- the path replacement has the sheaves of the classifying stack
  let S := colourPullback (fibreProduct.snd (𝟙 (point k)) f)
  have : S.IsEquivalence := isEquivalence_colourMap _
    (pathReplacement.isEquivalence_underlyingPullback_snd f)
  let j : colourPullback f ⋙ S ≅ colourPullback (pathReplacement.proj f) :=
    colourMapComp _ _ _ ((pullback_comp _ _).symm.trans
      (congrArg Prestack.pullback (toPoint_ext _ _)))
  -- the unit is invertible at the unit sheaf
  have hunit : IsIso (adjF.unit.app (𝟙_ _)) := by
    have : SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k ℤ)) :=
      Comod.splitMonoCategory_monoidAlgebra k ℤ
    have : (sheafPullback f).Full := (fullyFaithful_pullback_toPoint hη).1
    have : (sheafPullback f).Faithful := (fullyFaithful_pullback_toPoint hη).2
    have := full_colourPullback f
    have := faithful_colourPullback f
    have : (colourPullback (pathReplacement.proj f)).Full := Functor.Full.of_iso j
    have : (colourPullback (pathReplacement.proj f)).Faithful := Functor.Faithful.of_iso j
    have : IsIso (adjR.unit.app (𝟙_ (sheafColours (point k)))) :=
      inferInstanceAs (IsIso (adjP.unit.app _))
    have h := isIso_unit_app_of_exchange adjR adj' (colourSquare hq π f) e he
      (𝟙_ (sheafColours (point k)))
    exact (NatTrans.isIso_app_iff_of_iso adjF.unit
      (Functor.Monoidal.εIso (colourPullback π))).2 h
  -- pushforward kills the non-trivial powers
  obtain ⟨x, hx⟩ := exists_toSkeleton_eq fun d : ℤ => Units.val (g ^ d)
  have horth : ∀ d, d ≠ 0 → IsZero (R'.obj (o d)) := fun d hd => by
    have h₀ : IsZero (R.obj (S.obj (x d))) := by
      have := hasZeroObject_sheafColours (point k)
      refine RK1.isZero_of_forall_subsingleton fun s => ?_
      refine (adjP.homEquiv s _).subsingleton_congr.1 ?_
      refine ((j.app s).homCongr (Iso.refl _)).subsingleton_congr.1 ?_
      exact (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.subsingleton_congr.1
        (subsingleton_hom_zpow hη hL hg hd (hx d) s)
    obtain ⟨i⟩ : Nonempty (o d ≅
        (colourPullback (fibreProduct.toPathReplacement π f)).obj (S.obj (x d))) := by
      refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
      rw [ho, toSkeleton_colourPullback, toSkeleton_colourPullback, hx,
        pullbackClass_pullbackClass, fibreProduct.toPathReplacement_snd]
    exact (isZero_colourPullback π h₀).of_iso (R'.mapIso i ≪≫ e.app (S.obj (x d)))
  -- twists of the adjunction
  have hmul : ∀ i j, toSkeleton (o i ⊗ o j) = toSkeleton (o (i + j)) := fun i j => by
    rw [Skeleton.toSkeleton_tensorObj, ho, ho, ho, ← map_mul, ← Units.val_mul, zpow_add]
  obtain ⟨t, ht, ht'⟩ := CategoryTheory.Adjunction.exists_twisted adjF o
    (fun i j => CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (hmul i j))
    (CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((ho 0).trans
      (by rw [zpow_zero, Units.val_one, map_one]; rfl)))
    (fun A B => isIso_projectionMap_fst_of_leftFibration hq f hZ hP π hπl adjF A B)
    (fun A _ hz => RK1.isZero_tensor_qcoh hq A hz) horth
  exact
    { isLeftAdjoint := fun d => (t d).isLeftAdjoint
      full := fun d =>
        have := ht d
        (t d).fullyFaithfulLOfIsIsoUnit.full
      faithful := fun d =>
        have := ht d
        (t d).fullyFaithfulLOfIsIsoUnit.faithful
      subsingleton_hom := fun {i j} hij A B => ((t i).homEquiv _ _).subsingleton_congr.2
        ⟨fun a b => (ht' j i hij.symm B).eq_of_tgt a b⟩
      isZero := fun W hW => by
        obtain ⟨κ, n, hn, hdet⟩ := exists_dualisable_powers hη hL hg hx
        have := hasZeroObject_sheafColours D
        refine fibreProduct.isZero_of_exterior_products_leftFibration hq f hZ hP π hπl
          (fun M : sheafColours D => M) _ hn (fun V hV => RK1.isZero_of_forall_subsingleton hV)
          hdet W fun M i => ?_
        obtain ⟨j⟩ : Nonempty (F.obj M ⊗ (colourPullback (fibreProduct.snd π f)).obj
            ((colourPullback f).obj (n i.1) ⊗ x i.2) ≅
            F.obj (M ⊗ (colourPullback π).obj (n i.1)) ⊗ o i.2) :=
          CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
            have hF := toSkeleton_colourPullback (fibreProduct.fst π f)
            rw [Skeleton.toSkeleton_tensorObj, Skeleton.toSkeleton_tensorObj, hF, hF,
              toSkeleton_colourPullback, Skeleton.toSkeleton_tensorObj,
              Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback,
              hx, ho, map_mul, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
              mul_assoc, toPoint_ext (fibreProduct.snd π f ≫ f) (fibreProduct.fst π f ≫ π)])
        exact (j.homCongr (Iso.refl W)).subsingleton_congr.2 (hW i.2 _) }

/-- **The weights of the multiplicative group**: on its classifying stack they are the powers of a
generating line bundle. -/
theorem hasWeights_zpow (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁) :
    HasWeights Z fun d : ℤ => Units.val (g ^ d) := fun Y D q p h => by
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := Z) (toPoint D)
  have hp : (prod.lift q p ≫ c.inv) ≫ fibreProduct.fst (toPoint D) (toPoint Z) = p := by
    rw [← hc₂, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_snd]
  have hq : (prod.lift q p ≫ c.inv) ≫ fibreProduct.snd (toPoint D) (toPoint Z) = q := by
    rw [← hc₁, Category.assoc, Iso.inv_hom_id_assoc, prod.lift_fst]
  have key := (hasWeightsAlong_of_isPointwiseEquivalence (L := Unit)
    (h.comp (isPointwiseEquivalence_of_isIso c.inv))).comp (hasWeightsAlong_fst hη hL hg D)
  rw [hp] at key
  refine key.reindex (Equiv.prodPUnit ℤ).symm fun d => ?_
  rw [mul_one, pullbackClass_pullbackClass, hq]
  rfl

end SatakeTheory.Tori

end
