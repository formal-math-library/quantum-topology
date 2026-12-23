import Canon.Lemmas.ModularExtension.Minimal.SlightlyDegenerateDimension
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Recognition of minimal non-degenerate extensions of slightly degenerate categories

Let `ι : C ⥤ M` be a linear braided full embedding of a slightly degenerate category with
fermion `f`, such that every simple object of `M` outside the image has double braiding `-1`
with `ι f` and there is such an object.

* `HigherFusion.hasTrivialMugerCenter_and_centralizer_eq_of_forall_charged`: then `M` has trivial
  Müger centre and the centralizer of the image is the image of the Müger centre of `C`.
* `HigherFusion.exists_extension_of_forall_charged`: a category with objects in the universe of
  `C` then is a minimal non-degenerate extension of `C`.
-/

universe v u u₂

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {f : C}
  (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
  (hf' : ∀ c : C, mugerCenter C c → Simple c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ f))
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] (ι : C ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  [ι.Full] [ι.Faithful]

omit [Preadditive C] [Linear ℂ C] [RightRigidCategory C] [IsFusion ℂ C] [ι.Additive] [ι.Linear ℂ]
  [ι.Full] [ι.Faithful] in
include hff in
/-- An object with double braiding `-1` with the image of the fermion is not centralized by this
image unless it is zero. -/
theorem not_centralize_of_charged {s : M} (hs : 𝟙 s ≠ 0)
    (h : (β_ (ι.obj f) s).hom ≫ (β_ s (ι.obj f)).hom = -𝟙 (ι.obj f ⊗ s)) :
    ¬ Centralize (ι.obj f) s := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  intro h'
  rw [Centralize, h, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h'
  have h0 : 𝟙 (ι.obj f ⊗ s) = 0 := h'.resolve_left two_ne_zero
  obtain ⟨t⟩ := hff
  let e : ι.obj f ⊗ ι.obj f ⊗ s ≅ s := (α_ _ _ _).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso ι f f ≪≫ ι.mapIso t ≪≫
      (Functor.Monoidal.εIso ι).symm) s ≪≫ λ_ s
  apply hs
  rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← whiskerLeft_id, h0,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

variable (hcase : ∀ s : M, Simple s → ι.essImage s ∨
    (β_ (ι.obj f) s).hom ≫ (β_ s (ι.obj f)).hom = -𝟙 (ι.obj f ⊗ s))
  (hex : ∃ s : M, Simple s ∧ ¬ ι.essImage s)

omit [RightRigidCategory C] in
include hff hf' hcase hex in
/-- If every simple object outside the image has double braiding `-1` with the image of the
fermion, and there is one, then `M` has trivial Müger centre and the centralizer of the image
is the image of the Müger centre. -/
theorem hasTrivialMugerCenter_and_centralizer_eq_of_forall_charged :
    HasTrivialMugerCenter M ∧ centralizer ι.essImage = (mugerCenter C).map ι := by
  have := IsFusion.simple_unit ℂ M
  have hne : ∀ s : M, Simple s → 𝟙 s ≠ 0 := fun s _ => id_nonzero s
  -- a simple object centralizing the image is `ι` of a transparent object
  have key : ∀ s : M, Simple s → centralizer ι.essImage s → (mugerCenter C).map ι s := by
    intro s hs hc
    rcases hcase s hs with ⟨V, ⟨e⟩⟩ | h
    · exact ⟨V, (mugerCenter_iff C).2 fun W => Centralize.of_map ι
        ((hc _ (ι.obj_mem_essImage W)).of_iso_left e.symm), ⟨e⟩⟩
    · exact absurd (hc _ (ι.obj_mem_essImage f)).symm
        (not_centralize_of_charged hff ι (hne s hs) h)
  constructor
  · rw [hasTrivialMugerCenter_iff_forall_simple ℂ]
    intro s hs hm
    obtain ⟨V, hV, ⟨e⟩⟩ := key s hs (mugerCenter_le_centralizer M _ s hm)
    have hVs : Simple V := by
      have hιV : Simple (ι.obj V) := Simple.of_iso e
      let _ := IsLocallyFinite.toAbelian ℂ M
      have := IsLocallyFinite.finite_hom (k := ℂ) (ι.obj V) (ι.obj V)
      refine simple_of_finrank_end_eq_one ℂ V ?_
      rw [(LinearEquiv.ofBijective (ι.mapLinearMap ℂ (X := V) (Y := V))
        ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq]
      exact finrank_endomorphism_simple_eq_one ℂ (ι.obj V)
    rcases hf' V hV hVs with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
    · exact ⟨e.symm ≪≫ ι.mapIso t ≪≫ (Functor.Monoidal.εIso ι).symm⟩
    · obtain ⟨s₀, hs₀, hn⟩ := hex
      refine absurd ?_ (not_centralize_of_charged hff ι (hne s₀ hs₀)
        ((hcase s₀ hs₀).resolve_left hn))
      exact ((mugerCenter_iff M).1 hm s₀).of_iso_left (e.symm ≪≫ ι.mapIso t)
  · have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := isFusion_mugerCenter ℂ (C := C)
    have : HasFiniteBiproducts (mugerCenter C).FullSubcategory :=
      IsLocallyFinite.hasFiniteBiproducts ℂ _
    let _ := IsLocallyFinite.toAbelian ℂ (mugerCenter C).FullSubcategory
    let _ := IsLocallyFinite.toAbelian ℂ M
    have hmap : (mugerCenter C).map ι = ((mugerCenter C).ι ⋙ ι).essImage := by
      ext Y
      exact ⟨fun ⟨X, hX, e⟩ => ⟨⟨X, hX⟩, e⟩, fun ⟨X, e⟩ => ⟨X.obj, X.property, e⟩⟩
    have hthick : IsThickMonoidal ((mugerCenter C).map ι) := by
      rw [hmap]
      exact isThickMonoidal_essImage _
    refine le_antisymm (fun X hX => ?_) ?_
    · obtain ⟨D⟩ := nonempty_decomposition_out ℂ X
      exact IsThickMonoidal.prop_of_decomposition _ D fun j =>
        key _ inferInstance (centralizer_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hX)
    · rintro _ ⟨Y, hY, ⟨y⟩⟩ _ ⟨X, ⟨x⟩⟩
      exact ((Centralize.map ι ((mugerCenter_iff C).1 hY X)).of_iso_left y).of_iso_right x

include hff hf' hcase hex in
/-- If every simple object of `M` outside the image has double braiding `-1` with the image of
the fermion, and there is one, then some category with objects in the universe of `C` is a
minimal non-degenerate extension of `C`. -/
theorem exists_extension_of_forall_charged (hC : IsSlightlyDegenerate ℂ C) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : RightRigidCategory M)
      (_ : IsFusion ℂ M) (ι : C ⥤ M) (_ : ι.Braided),
      HasTrivialMugerCenter M ∧ IsTensorFunctor ℂ ι ∧ ι.Full ∧
        IsMinimalExtension ι ∧ IsFusionSubcategory ℂ ι.essImage ∧
        centralizer ι.essImage = (mugerCenter C).map ι ∧
        IsBraidedEquivalent ℂ (centralizer ι.essImage).FullSubcategory (SuperVec ℂ).1 ∧
        globalDim ℂ M = 2 * globalDim ℂ C := by
  obtain ⟨M₀, iC, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, v, u} ℂ M
  let iB : BraidedCategory M₀ := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have hG : IsBraidedEquivalent ℂ M₀ M := ⟨G, inferInstance, hGt, hGe⟩
  obtain ⟨F, _, hFt, hFe⟩ := hG.symm
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := M₀)
  have := hFt.1
  have := hFt.2.1
  let ι' : C ⥤ M₀ := ι ⋙ F
  have hcase' : ∀ s : M₀, Simple s → ι'.essImage s ∨
      (β_ (ι'.obj f) s).hom ≫ (β_ s (ι'.obj f)).hom = -𝟙 (ι'.obj f ⊗ s) := by
    intro s hs
    let e := F.objObjPreimageIso s
    have hs' : Simple (F.objPreimage s) :=
      (simple_obj_iff F _).1 (Simple.of_iso e)
    rcases hcase _ hs' with ⟨V, ⟨t⟩⟩ | h
    · exact Or.inl ⟨V, ⟨F.mapIso t ≪≫ e⟩⟩
    · right
      rw [← neg_one_smul ℂ (𝟙 _)] at h ⊢
      exact doubleBraiding_eq_smul_of_iso (Iso.refl _) e (doubleBraiding_map_eq_smul F h)
  have hex' : ∃ s : M₀, Simple s ∧ ¬ ι'.essImage s := by
    obtain ⟨s, hs, hn⟩ := hex
    exact ⟨F.obj s, (simple_obj_iff F s).2 hs,
      fun ⟨V, ⟨t⟩⟩ => hn ⟨V, ⟨F.preimageIso t⟩⟩⟩
  obtain ⟨hM, hcent⟩ :=
    hasTrivialMugerCenter_and_centralizer_eq_of_forall_charged hff hf' ι' hcase' hex'
  obtain ⟨hmm, hiff⟩ := isMinimalExtension_iff_of_isSlightlyDegenerate hC ι' hM
  let _ := IsLocallyFinite.toAbelian ℂ C
  let _ := IsLocallyFinite.toAbelian ℂ M₀
  have := preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite ℂ ι'
  have := preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ ι'
  refine ⟨M₀, iC, iP, iL, iM, iB, inferInstance, hF, ι', inferInstance, hM,
    IsTensorFunctor.of_instances ι', inferInstance, hiff.2 hcent, ?_, hcent, ?_,
    (hmm.1 (hiff.2 hcent)).globalDim_eq⟩
  · have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsLocallyFinite.hasFiniteBiproducts ℂ C
    exact (isFusionSubcategory_iff_isThickMonoidal ℂ _).2 (isThickMonoidal_essImage ι')
  · refine (isBraidedEquivalent_fullSubcategory_of_essImage ℂ ((mugerCenter C).ι ⋙ ι')
      (centralizer ι'.essImage) ?_).symm.trans hC
    rw [hcent]
    ext Y
    exact ⟨fun ⟨X, e⟩ => ⟨X.obj, X.property, e⟩, fun ⟨X, hX, e⟩ => ⟨⟨X, hX⟩, e⟩⟩

end HigherFusion
