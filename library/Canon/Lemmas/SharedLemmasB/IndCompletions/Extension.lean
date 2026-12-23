/-
Right exact functors on a category and cocontinuous functors on its ind-completion.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Basic
import Canon.Lemmas.FurtherTheory.AlgTwoRex
import Canon.Lemmas.PrTensor.Tensor
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The universal property of an ind-completion

Let `I : M₀ ⥤ M` exhibit `M` as the ind-completion of `M₀`.

* `exists_iso_of_isFinitelyPresentable`: when idempotents split in `M₀`, the compact objects of `M`
  are the completed ones.
* `preservesFiniteColimits_of_isIndCompletion`: then `I` is right exact.
* `whiskerLeft_bijective`: transformations out of a cocontinuous functor on `M` are the
  transformations of the restrictions to `M₀`.
* `exists_extension`: a right exact functor on `M₀` with a cocomplete target is the restriction of a
  cocontinuous functor on `M`, even of a left adjoint.
* `isCocontDense_of_isIndCompletion`: `I` is dense for cocontinuous linear functors.
* `restrictCocontinuous`, `isEquivalence_restrictCocontinuous`: restriction is an equivalence from
  the cocontinuous linear functors on `M` to the right exact linear functors on `M₀`, for every
  cocomplete linear target.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Presheaf PrTensor TensorCat
open BraidedDualizability.TensDual HigherFusion.IsInvertibleBraidedCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace SharedLemmasB.IndCompletions

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M] {I : M₀ ⥤ M}

section Compact

/-- Every compact object of the ind-completion of a category in which idempotents split is
isomorphic to a completed object. -/
theorem exists_iso_of_isFinitelyPresentable [IsIdempotentComplete M₀] (hI : IsIndCompletion I)
    (x : M) [IsFinitelyPresentable.{u} x] : ∃ b, Nonempty (I.obj b ≅ x) := by
  have := hI.full
  have := hI.faithful
  obtain ⟨b, ⟨r⟩⟩ := exists_retract hI x
  let p : b ⟶ b := I.preimage (r.r ≫ r.i)
  have hp : p ≫ p = p := I.map_injective (by simp [p])
  obtain ⟨c, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split b p hp
  refine ⟨c, ⟨⟨I.map i ≫ r.r, r.i ≫ I.map e, ?_, ?_⟩⟩⟩
  · have h : I.map i ≫ (r.r ≫ r.i) ≫ I.map e = 𝟙 _ := by
      rw [← I.map_preimage (r.r ≫ r.i), ← I.map_comp, ← I.map_comp, ← I.map_id]
      congr 1
      change i ≫ p ≫ e = 𝟙 c
      rw [← h₂, Category.assoc, h₁, Category.comp_id, h₁]
    simpa using h
  · have h : I.map e ≫ I.map i = r.r ≫ r.i := by rw [← I.map_comp, h₂, I.map_preimage]
    simp [reassoc_of% h]

/-- The functor to the ind-completion of a category in which idempotents split preserves finite
colimits. -/
theorem preservesFiniteColimits_of_isIndCompletion [IsIdempotentComplete M₀] [HasFiniteColimits M]
    (hI : IsIndCompletion I) : PreservesFiniteColimits I := by
  have := hI.full
  have := hI.faithful
  let P : ObjectProperty M := ObjectProperty.isFinitelyPresentable.{u} M
  let L : M₀ ⥤ P.FullSubcategory := P.lift I hI.isFinitelyPresentable_obj
  have : L.Full := Functor.Full.of_comp_faithful_iso
    (P.liftCompιIso I hI.isFinitelyPresentable_obj)
  have : L.Faithful := Functor.Faithful.of_comp_iso
    (P.liftCompιIso I hI.isFinitelyPresentable_obj)
  have : L.EssSurj := ⟨fun x => by
    have : IsFinitelyPresentable.{u} x.obj := x.property
    obtain ⟨b, ⟨e⟩⟩ := exists_iso_of_isFinitelyPresentable hI x.obj
    exact ⟨b, ⟨P.isoMk e⟩⟩⟩
  have : L.IsEquivalence := {}
  refine ⟨fun K _ _ => ?_⟩
  have : P.IsClosedUnderColimitsOfShape K :=
    isClosedUnderColimitsOfShape_isCardinalPresentable.{u} M (κ := Cardinal.aleph0.{u})
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact preservesColimitsOfShape_of_natIso (P.liftCompιIso I hI.isFinitelyPresentable_obj)

end Compact

section Dense

/-- An ind-completion is a dense functor. -/
theorem isDense_of_isIndCompletion (hI : IsIndCompletion I) : I.IsDense where
  isDenseAt Y := by
    have := hI.full
    have := hI.faithful
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
    let G : J ⥤ CostructuredArrow I c.pt :=
      F.toCostructuredArrow I c.pt c.ι.app fun f => c.w f
    have hG : G.Final := by
      rw [Functor.final_iff_of_isFiltered]
      refine ⟨fun f => ?_, fun {f j} g₁ g₂ => ?_⟩
      · have := hI.isFinitelyPresentable_obj f.left
        obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc f.hom
        exact ⟨j, ⟨CostructuredArrow.homMk (I.preimage p)
          ((congrArg (· ≫ _) (I.map_preimage p)).trans hp)⟩⟩
      · have : IsCardinalPresentable (I.obj f.left) Cardinal.aleph0.{u} :=
          hI.isFinitelyPresentable_obj f.left
        have : IsCardinalFiltered J Cardinal.aleph0.{u} :=
          (isCardinalFiltered_aleph0_iff J).2 inferInstance
        obtain ⟨i, a, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc
          (I.map g₁.left) (I.map g₂.left)
          ((CostructuredArrow.w g₁).trans (CostructuredArrow.w g₂).symm)
        refine ⟨i, a, CostructuredArrow.hom_ext _ _ (I.map_injective ?_)⟩
        exact (I.map_comp _ _).trans (h.trans (I.map_comp _ _).symm)
    exact ⟨Functor.DenseAt.ofIso ((Functor.Final.isColimitWhiskerEquiv G _).1
      (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun j =>
        (Category.comp_id _).trans (Category.id_comp _).symm))) e⟩

variable {L : Type (u + 1)} [Category.{u} L]

/-- Transformations out of a cocontinuous functor on the ind-completion of an essentially small
category are the same as transformations of the restrictions. -/
theorem whiskerLeft_bijective (hI : IsIndCompletion I) [EssentiallySmall.{u} M₀] (G G' : M ⥤ L)
    [PreservesColimitsOfSize.{u, u} G] :
    Function.Bijective (fun γ : G ⟶ G' => Functor.whiskerLeft I γ) := by
  have := isDense_of_isIndCompletion hI
  have h : G.IsLeftKanExtension (𝟙 (I ⋙ G)) := by
    refine (show (Functor.LeftExtension.mk G (𝟙 (I ⋙ G))).IsPointwiseLeftKanExtension from
      fun Y => ?_).isLeftKanExtension
    have := preservesColimitsOfShape_of_equiv
      (equivSmallModel.{u} (CostructuredArrow I Y)).symm G
    exact IsColimit.ofIsoColimit (isColimitOfPreserves G (I.denseAt Y))
      (Cocone.ext (Iso.refl _) fun j => by
        change G.map (𝟙 _ ≫ j.hom) ≫ 𝟙 _ = 𝟙 _ ≫ G.map j.hom
        rw [Category.id_comp, Category.comp_id, Category.id_comp])
  have e := (G.homEquivOfIsLeftKanExtension (𝟙 (I ⋙ G)) G').bijective
  convert e using 1
  ext γ
  simp

end Dense

section Extension

variable {L : Type (u + 1)} [Category.{u} L] {S : Type u} [SmallCategory S]

/-- The presheaf of morphisms from the values of a right exact functor to an object preserves
finite limits. -/
theorem preservesFiniteLimits_restrictedULiftYoneda (A : S ⥤ L) [PreservesFiniteColimits A]
    (x : L) : PreservesFiniteLimits ((restrictedULiftYoneda.{u} A).obj x) := by
  have := preservesFiniteLimits_op A
  have := comp_preservesFiniteLimits (yoneda.obj x) uliftFunctor.{u, u}
  exact comp_preservesFiniteLimits A.op (yoneda.obj x ⋙ uliftFunctor.{u, u})

/-- A fully faithful functor turns the Yoneda embedding of its source into the presheaves of
morphisms from its values. -/
noncomputable def yonedaIsoRestrictedULiftYoneda (A : S ⥤ M) [A.Full] [A.Faithful] :
    yoneda ≅ A ⋙ restrictedULiftYoneda.{u} A :=
  NatIso.ofComponents (fun s => NatIso.ofComponents
    (fun t => ((Functor.FullyFaithful.ofFullyFaithful A).homEquiv.trans Equiv.ulift.symm).toIso)
    (fun f => by
      ext x
      exact ULift.ext _ _ (A.map_comp _ _))) fun f => by
      ext t x
      exact ULift.ext _ _ (A.map_comp _ _)

/-- Every ind-object is the presheaf of morphisms to some object from the values of a fully
faithful functor with compact values. -/
theorem essImage_restrictedULiftYoneda (A : S ⥤ M) [A.Full] [A.Faithful]
    (hA : ∀ s, IsFinitelyPresentable.{u} (A.obj s)) [HasFilteredColimitsOfSize.{u, u} M]
    {P : Sᵒᵖ ⥤ Type u} (hP : IsIndObject P) : (restrictedULiftYoneda.{u} A).essImage P := by
  obtain ⟨⟨p⟩⟩ := hP
  have : HasColimitsOfShape p.I M := HasFilteredColimitsOfSize.HasColimitsOfShape p.I
  have : PreservesColimitsOfShape p.I (restrictedULiftYoneda.{u} A) := by
    refine preservesColimitsOfShape_of_evaluation _ _ fun s => ?_
    have := hA s.unop
    change PreservesColimitsOfShape p.I (coyoneda.obj (op (A.obj s.unop)) ⋙ uliftFunctor.{u})
    infer_instance
  exact ⟨colimit (p.F ⋙ A), ⟨preservesColimitIso (restrictedULiftYoneda.{u} A) (p.F ⋙ A) ≪≫
    HasColimit.isoOfNatIso
      (Functor.isoWhiskerLeft p.F (yonedaIsoRestrictedULiftYoneda A).symm) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso p.coconeIsColimit⟩⟩

/-- A right exact functor on a category with a small model extends to a left adjoint on the
ind-completion. -/
theorem exists_extension_of_isEquivalence (hI : IsIndCompletion I) [HasColimitsOfSize.{u, u} L]
    [HasFiniteColimits S] (U : S ⥤ M₀) [U.IsEquivalence] (F : M₀ ⥤ L)
    [PreservesFiniteColimits F] : ∃ G : M ⥤ L, G.IsLeftAdjoint ∧ Nonempty (I ⋙ G ≅ F) := by
  have := hI.full
  have := hI.faithful
  have := hI.hasFilteredColimits
  have := isDense_of_isIndCompletion hI
  let J : M ⥤ Sᵒᵖ ⥤ Type u := restrictedULiftYoneda.{u} (U ⋙ I)
  let R : L ⥤ Sᵒᵖ ⥤ Type u := restrictedULiftYoneda.{u} (U ⋙ F)
  let K : (Sᵒᵖ ⥤ Type u) ⥤ L := uliftYoneda.{u}.leftKanExtension (U ⋙ F)
  let adj : K ⊣ R := uliftYonedaAdjunction K (uliftYoneda.leftKanExtensionUnit (U ⋙ F))
  have hR : ∀ x : L, J.essImage (R.obj x) := fun x =>
    have := comp_preservesFiniteColimits U F
    essImage_restrictedULiftYoneda (U ⋙ I) (fun s => hI.isFinitelyPresentable_obj _)
      ((isIndObject_iff_preservesFiniteLimits _).2
        (preservesFiniteLimits_restrictedULiftYoneda (U ⋙ F) x))
  let G : L ⥤ M := Functor.essImage.liftFunctor R J hR
  have a : J ⋙ K ⊣ G := adj.restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful J)
    (Functor.FullyFaithful.id L) (Functor.rightUnitor _).symm
    (Functor.leftUnitor _ ≪≫ (Functor.essImage.liftFunctorCompIso R J hR).symm)
  refine ⟨J ⋙ K, ⟨G, ⟨a⟩⟩, ⟨((Functor.whiskeringLeft S M₀ L).obj U).preimageIso ?_⟩⟩
  exact Functor.isoWhiskerRight
      ((yonedaIsoRestrictedULiftYoneda (U ⋙ I)).symm ≪≫ uliftYonedaIsoYoneda.symm) K ≪≫
    isExtensionAlongULiftYoneda (U ⋙ F)

/-- A right exact functor on an essentially small category, with cocomplete target, extends to a
left adjoint on the ind-completion. -/
theorem exists_extension (hI : IsIndCompletion I) [HasColimitsOfSize.{u, u} L]
    [EssentiallySmall.{u} M₀] [HasFiniteColimits M₀] (F : M₀ ⥤ L) [PreservesFiniteColimits F] :
    ∃ G : M ⥤ L, G.IsLeftAdjoint ∧ Nonempty (I ⋙ G ≅ F) :=
  have : HasFiniteColimits (SmallModel.{u} M₀) := ⟨fun _ _ _ =>
    Adjunction.hasColimitsOfShape_of_equivalence (equivSmallModel.{u} M₀).inverse⟩
  exists_extension_of_isEquivalence hI (equivSmallModel.{u} M₀).inverse F

end Extension

section Linear

/-- A locally presentable category is cocomplete. -/
instance (priority := low) hasColimitsOfSize_of_isLocallyPresentable (L : Type (u + 1))
    [Category.{u} L] [IsLocallyPresentable.{u} L] : HasColimitsOfSize.{u, u} L := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} L
  exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ

variable {k : Type u} [Field k] [Preadditive M₀] [Linear k M₀] [Preadditive M] [Linear k M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

variable (L) in
/-- Restriction of cocontinuous linear functors along a right exact linear functor. -/
def restrictCocontinuous (hI : IsRightExactLinear k I) :
    (cocontinuousLinear k M L).FullSubcategory ⥤ (rightExactLinear k M₀ L).FullSubcategory :=
  (rightExactLinear k M₀ L).lift
    ((cocontinuousLinear k M L).ι ⋙ (Functor.whiskeringLeft M₀ M L).obj I)
    fun G => hI.comp G.property.isRightExactLinear

variable [IsLocallyPresentable.{u} M]

omit [Preadditive M₀] [Linear k M₀] in
/-- An ind-completion is dense for cocontinuous linear functors. -/
theorem isCocontDense_of_isIndCompletion (hI : IsIndCompletion I) : IsCocontDense k I :=
  fun _ _ _ _ _ F G hF _ =>
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
    have := hF.2.2
    whiskerLeft_bijective hI F G

variable [HasColimitsOfSize.{u, u} L]

/-- A right exact linear functor extends to a cocontinuous linear functor on the
ind-completion. -/
theorem exists_isCocontinuousLinear [HasFiniteColimits M₀] (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) {F : M₀ ⥤ L} (hF : IsRightExactLinear k F) :
    ∃ G : M ⥤ L, IsCocontinuousLinear k G ∧ Nonempty (I ⋙ G ≅ F) := by
  obtain ⟨_, _, _⟩ := hI'
  obtain ⟨_, _, _⟩ := hF
  have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_extension hI F
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := M)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts G
  refine ⟨G, ⟨inferInstance, ⟨fun {X Y} f c => ?_⟩, inferInstance⟩, ⟨e⟩⟩
  let θ : G ⟶ G :=
    { app := fun Y => G.map (c • 𝟙 Y)
      naturality := fun X Y f => by
        rw [← G.map_comp, ← G.map_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
          Category.id_comp] }
  have h : θ = c • 𝟙 G := (whiskerLeft_bijective hI G G).1 (by
    ext x
    change G.map (c • 𝟙 (I.obj x)) = c • 𝟙 (G.obj (I.obj x))
    have n : G.map (c • 𝟙 (I.obj x)) ≫ e.hom.app x = e.hom.app x ≫ (c • 𝟙 (F.obj x)) := by
      simpa using e.hom.naturality (c • 𝟙 x)
    rw [← cancel_mono (e.hom.app x), n, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp])
  simpa [θ, ← G.map_comp] using congrArg (fun t => t.app X ≫ G.map f) h

/-- Restriction to a category with finite colimits is an equivalence from the cocontinuous linear
functors on its ind-completion to its right exact linear functors. -/
theorem isEquivalence_restrictCocontinuous [HasFiniteColimits M₀] (hI : IsIndCompletion I)
    (hI' : IsRightExactLinear k I) : (restrictCocontinuous L hI').IsEquivalence where
  faithful := ⟨fun {F G} _ _ h =>
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
    have := F.property.2.2
    ObjectProperty.hom_ext _ ((whiskerLeft_bijective hI F.obj G.obj).1
      (congrArg (fun t => t.hom) h))⟩
  full := ⟨fun {F G} γ => by
    have := (isLocallyFinitelyPresentable_of_isIndCompletion hI).1
    have := F.property.2.2
    obtain ⟨δ, hδ⟩ := (whiskerLeft_bijective hI F.obj G.obj).2 γ.hom
    exact ⟨ObjectProperty.homMk δ, ObjectProperty.hom_ext _ hδ⟩⟩
  essSurj := ⟨fun F => by
    obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCocontinuousLinear hI hI' F.property
    exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Linear

end SharedLemmasB.IndCompletions
