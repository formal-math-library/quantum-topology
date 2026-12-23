import Canon.Lemmas.ModularExtension.ChargedTruncation.CentreTruncation
import Canon.Lemmas.ModularExtension.ChargedTruncation.Coherence
import Canon.Lemmas.ModularExtension.ChargedTruncation.Extension
import Canon.Lemmas.ModularExtension.ChargedTruncation.Nonvanishing
import Canon.Lemmas.ModularExtension.ChargedTruncation.SelfDual
import Canon.Lemmas.RefinedNotions.WittSpectrum.Superization
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Components
import Canon.Lemmas.TensorCat.WittGroup.FermionCentralizerClass
import Canon.ModularExtension.MinimalClasses
import Canon.TensorCat.SlightlyDegenerate

/-!
# Every class in the super Witt group has a representative with a parity

A braided fusion category `D` with Müger centre `sVec` has a minimal non-degenerate extension `M`.
In the super Witt group it has the same class as `M ⊠ sVec`, and the parity of `sVec` extends to a
monoidal involution of that category.

## Main results

* `RefinedNotions.nonempty_minimalExtension`: the minimal non-degenerate extension.
* `RefinedNotions.exists_parity_superClass_eq`: every class has a representative with a parity.
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion Functor

universe v v₁ v₂ u u₁ u₂

namespace RefinedNotions

/-- A monoidal involution is carried along a monoidal equivalence. -/
theorem exists_involution_of_isEquivalence {Q : Type u₁} [Category.{v₁} Q] [MonoidalCategory Q]
    {L : Type u₂} [Category.{v₂} L] [MonoidalCategory L] (θ : MonoidalInvolution Q) (G : Q ⥤ L)
    [G.Monoidal] [G.IsEquivalence] :
    ∃ η : MonoidalInvolution L, ∀ X, η.toIdInvolution.app (G.obj X) =
      G.map (θ.toIdInvolution.app X) := by
  let i (Y : L) : G.obj (G.objPreimage Y) ≅ Y := G.objObjPreimageIso Y
  let η (Y : L) : Y ⟶ Y := (i Y).inv ≫ G.map (θ.toIdInvolution.app _) ≫ (i Y).hom
  have key {X : Q} {Y : L} (f : G.obj X ⟶ Y) :
      f ≫ η Y = G.map (θ.toIdInvolution.app X) ≫ f := by
    obtain ⟨g, hg⟩ := G.map_surjective (f ≫ (i Y).inv)
    have h : G.map g ≫ G.map (θ.toIdInvolution.app _) =
        G.map (θ.toIdInvolution.app X) ≫ G.map g := by
      rw [← G.map_comp, ← G.map_comp, θ.toIdInvolution.naturality]
    rw [hg] at h
    change f ≫ (i Y).inv ≫ G.map _ ≫ (i Y).hom = _
    rw [← Category.assoc, ← Category.assoc, h]
    simp
  refine ⟨⟨⟨η, fun {Y Y'} f => ?_, fun Y => ?_⟩, fun Y Y' => ?_, ?_⟩, fun X => ?_⟩
  · rw [← cancel_epi (i Y).hom, ← Category.assoc, key, ← Category.assoc (i Y).hom, key,
      Category.assoc]
  · have h : (i Y).hom ≫ η Y ≫ η Y = G.map (θ.toIdInvolution.app _ ≫ θ.toIdInvolution.app _) ≫
        (i Y).hom := by
      rw [← Category.assoc, key, key, G.map_comp, Category.assoc]
    rw [θ.toIdInvolution.square, G.map_id, Category.id_comp] at h
    exact (cancel_epi (i Y).hom).1 (h.trans (Category.comp_id _).symm)
  · change η (Y ⊗ Y') = (η Y ⊗ₘ η Y')
    rw [← cancel_epi (OplaxMonoidal.δ G _ _ ≫ ((i Y).hom ⊗ₘ (i Y').hom)), key, θ.tensor,
      Category.assoc, tensorHom_comp_tensorHom, key, key, ← tensorHom_comp_tensorHom,
      OplaxMonoidal.δ_natural_assoc]
  · change η (𝟙_ L) = 𝟙 _
    rw [← cancel_epi (OplaxMonoidal.η G), key, θ.unit]
    simp
  · exact (Category.id_comp _).symm.trans ((key (𝟙 _)).trans (Category.comp_id _))

/-- A braided fusion category with `sVec` as Müger centre is slightly degenerate. -/
theorem isSlightlyDegenerate_of_essImage_eq {k : Type v} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] (e : (SuperVec k).1 ⥤ C) [e.Braided] [e.Additive] [e.Linear k] [e.Full]
    [e.Faithful] (h : e.essImage = mugerCenter C) : IsSlightlyDegenerate k C := by
  have key (P : ObjectProperty C) [P.IsMonoidal] (h : e.essImage = P) :
      IsBraidedEquivalent k P.FullSubcategory (SuperVec k).1 := by
    subst h
    have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
    obtain ⟨hK, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage k e
    exact IsBraidedEquivalent.symm
      ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  exact key _ h

/-- A slightly degenerate braided fusion category over `ℂ` has a minimal non-degenerate extension
(Johnson-Freyd and Reutter). -/
theorem nonempty_minimalExtension {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] (hC : IsSlightlyDegenerate ℂ C) :
    Nonempty (MinimalExtension C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := DrinfeldCenter C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DrinfeldCenter C)
  let F := DrinfeldCenter.ofBraided C
  have : F.Full := DrinfeldCenter.full_ofBraided
  have : F.Faithful := DrinfeldCenter.faithful_ofBraided
  have : F.Additive := DrinfeldCenter.additive_ofBraided
  have : F.Linear ℂ := DrinfeldCenter.linear_ofBraided ℂ
  obtain ⟨f, w, hf, hfs, hβ, hff, hcl, hws, hm, hd⟩ := HigherFusion.exists_selfDual_charged hC
  obtain ⟨T, hT, hD⟩ := HigherFusion.exists_isCharged_drinfeldCenter hf hβ hff hcl hm hd
  obtain ⟨τ, c, hτ, hc, hcoh⟩ := hT.exists_isCoherent hT.exists_p₁₂_p₂₃_p₁₂_ne_zero
  obtain ⟨M, _, _, _, _, _, _, _, ι, _, -, -, -, h, -⟩ :=
    HigherFusion.exists_extension_of_isCharged F hC hff hcl hT hD hcoh hτ hc
  exact ⟨⟨M, ι, h⟩⟩

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

/-- A minimal non-degenerate extension of a category over `sVec` has twice its dimension. -/
theorem FPdimCat_minimalExtension (D : SuperBraidedFusionCat.{0, 0} ℂ)
    (M : MinimalExtension D.Obj) : FPdimCat ℂ M.carrier = 2 * FPdimCat ℂ D.Obj := by
  have hM := M.isMinimalExtension
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M.carrier)
  let s : (SuperVec ℂ).1 ⥤ M.carrier := D.emb ⋙ M.ι
  have hs : s.essImage = (mugerCenter D.Obj).map M.ι := by
    rw [← SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D]
    ext Y
    constructor
    · rintro ⟨V, ⟨e⟩⟩
      exact ⟨_, D.emb.obj_mem_essImage V, ⟨e⟩⟩
    · rintro ⟨_, ⟨V, ⟨i⟩⟩, ⟨e⟩⟩
      exact ⟨V, ⟨M.ι.mapIso i ≪≫ e⟩⟩
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit ℂ s
  have h1 : Simple (𝟙_ M.carrier) := IsFusion.simple_unit ℂ M.carrier
  have hψ : IsEmpty (s.obj (SuperVec.fermionLine ℂ) ≅ 𝟙_ M.carrier) := ⟨fun e => id_nonzero
    (𝟙_ M.carrier) (by
      rw [← e.inv_hom_id, SuperVec.hom_unit_map_fermionLine_eq_zero ℂ s e.inv,
        Limits.zero_comp])⟩
  obtain ⟨hK, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage ℂ M.ι
  have hF : IsFusion ℂ M.ι.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory ℂ _
  have h2 : IsTensorEquivalent ℂ D.Obj M.ι.essImage.FullSubcategory :=
    ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  rw [FPdimCat_eq_of_isTensorEquivalent ℂ h2]
  refine FPdimCat_eq_two_mul_of_centralizes ℂ hM.hasTrivialMugerCenter t hψ M.ι.essImage
    fun X _ => ?_
  rw [← hM.centralizer_map_mugerCenter, ← hs, centralizer_essImage_iff_centralize_fermionLine]

/-- A category over `sVec` with a minimal non-degenerate extension `M` has the super Witt class of
`M ⊠ sVec`, on which a parity acts. -/
theorem exists_parity_of_minimalExtension (D : SuperBraidedFusionCat.{0, 0} ℂ)
    (M : MinimalExtension D.Obj) :
    ∃ (P : SVectNondegenerate ℂ) (θ : MonoidalInvolution P.carrier),
      (∀ e, θ.toIdInvolution.app (P.embedding.obj e) =
        P.embedding.map ((parity ℂ).toIdInvolution.app e)) ∧
      P.superClass = SuperBraidedFusionCat.superClass D := by
  have hM := M.isMinimalExtension
  let C : NondegenerateBraidedFusionCat.{0, 0} ℂ := ⟨M.carrier, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hM.isFusion, hM.hasTrivialMugerCenter⟩
  obtain ⟨Q, hQ⟩ := exists_superBraidedFusionCat_isSuperization C
  obtain ⟨θ, hθ⟩ := exists_parity_of_isSuperization ℂ C.Obj hQ
  have h := SuperBraidedFusionCat.superClass_eq_iff.2 (SuperBraidedFusionCat.of_eq_of_iff.1
    (of_superization_eq_of_fermion_centralizer C Q D hQ M.ι (FPdimCat_minimalExtension D M)))
  obtain ⟨P, _, _, _, _, _, hP, e₀, _, _, h₀, hPQ⟩ :=
    exists_isBraidedEquivalent_of_essImage_eq.{0, 1, 0}
      (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter Q)
  obtain ⟨K, _, ⟨_, _, _, _⟩, _⟩ := hPQ.symm
  obtain ⟨η, hη⟩ := exists_involution_of_isEquivalence θ K
  have hK : (Q.emb ⋙ K).essImage = mugerCenter P := by
    ext X
    constructor
    · rintro ⟨V, ⟨i⟩⟩
      exact (mugerCenter P).prop_of_iso i (mugerCenter_map_of_essSurj K
        (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter Q ▸ Q.emb.obj_mem_essImage V))
    · intro hX
      obtain ⟨V, ⟨i⟩⟩ : Q.emb.essImage (K.objPreimage X) := by
        rw [SuperBraidedFusionCat.essImage_emb_eq_mugerCenter Q, mugerCenter_iff]
        exact fun W => Centralize.of_map K ((mugerCenter_iff P).1
          ((mugerCenter P).prop_of_iso (K.objObjPreimageIso X).symm hX) _)
      exact ⟨V, ⟨K.mapIso i ≪≫ K.objObjPreimageIso X⟩⟩
  let A : SVectNondegenerate ℂ := ⟨P, Q.emb ⋙ K, ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, hK⟩
  refine ⟨A, η, fun e => (hη _).trans (congrArg K.map (hθ e)), Eq.trans ?_ h⟩
  exact SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent
    ((exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec.trans hPQ)

/-- **Every class in the super Witt group has a representative with a parity.** -/
theorem exists_parity_superClass_eq (x : SuperBraidedFusionCat.SuperClass ℂ) :
    ∃ (P : SVectNondegenerate ℂ) (θ : MonoidalInvolution P.carrier),
      (∀ e, θ.toIdInvolution.app (P.embedding.obj e) =
        P.embedding.map ((parity ℂ).toIdInvolution.app e)) ∧ P.superClass = x := by
  obtain ⟨D, rfl⟩ := SuperBraidedFusionCat.superClass_surjective x
  obtain ⟨M⟩ := nonempty_minimalExtension (isSlightlyDegenerate_of_essImage_eq D.emb
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D))
  exact exists_parity_of_minimalExtension D M

end RefinedNotions
