/-
A class of the kernel of the map to super Witt classes is that of a category of dimension four.
-/
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Condensable
import Canon.Lemmas.TensorCat.FreeMod.CentralRevCentralizer
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf

/-!
# Categories in the kernel of the map to super Witt classes

Let `C` be a non-degenerate braided fusion category and `Zᵢ` the centralizer of a fermion in
the Drinfeld centre of a fusion category `Aᵢ`, for `i = 1, 2`.  If `C` and `Z₁` map to `Z₂`
with centralizing images and multiplying dimensions, then `C` has the class modulo centres of
a category of dimension four with a fermion: in `W = Z(A₁)^rev ⊠ N`, for `N` the centralizer
of `C` in `Z(A₂)`, condense the canonical algebra of `Z₁`.

* `TensorCat.NondegenerateBraidedFusionCat.exists_fermion_isProduct_isCenter_of_isCondensable`:
  a fermion that centralizes a condensable algebra survives in the category that condensing
  the algebra gives.
* `TensorCat.NondegenerateBraidedFusionCat.exists_dim_four_fermion_wittClass_eq`: the reduction
  to dimension four (DNO, Proposition 5.14).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Condensing keeps a centralizing fermion.** If a braided functor from super vector spaces
to a non-degenerate `W` centralizes the condensable algebra `A`, then some non-degenerate `K`
of dimension `FPdim W / FPdim A ^ 2` with `W ⊠ K` a centre has a fermion. -/
theorem exists_fermion_isProduct_isCenter_of_isCondensable
    (W : NondegenerateBraidedFusionCat.{v, v} k) {A : W.Obj} [MonObj A]
    (hA : IsCondensable k A) (G : (SuperVec k).1 ⥤ W.Obj) [G.Braided] [G.Additive]
    (hG : ∀ V, Centralize (G.obj V) A) :
    ∃ K P : NondegenerateBraidedFusionCat.{v, v} k, IsProduct W K P ∧ IsCenter P ∧
      FPdimCat k K.Obj * FPdim A ^ 2 = FPdimCat k W.Obj ∧
      ∃ f : K.Obj, Nonempty (f ⊗ f ≅ 𝟙_ K.Obj) ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧
        IsEmpty (f ≅ 𝟙_ K.Obj) := by
  have : IsCommMonObj A := hA.1
  obtain ⟨K, P, hP, hZ, hKe, _, hd⟩ := exists_isProduct_isCenter_centralizer_central W hA
  refine ⟨K, P, hP, hZ, hd, ?_⟩
  obtain ⟨hK, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter (ProjMod A))
  let K' := (centralizer (ProjMod.central A).essImage).FullSubcategory
  let H : (SuperVec k).1 ⥤ RevBraided K' := ProjMod.centralRevCentralizer G hG
  let _ : H.Braided := ProjMod.centralRevCentralizerBraided G hG
  have : H.Additive :=
    SubcategoryLift.additive (centralizer (ProjMod.central A).essImage) (ProjMod.centralRev G hG) _
  obtain ⟨F, _, hF, _⟩ := hKe.symm
  have := hF.additive
  have hK1 : 𝟙 (𝟙_ K') ≠ 0 := fun h => by
    have := IsFusion.simple_unit k (DrinfeldCenter (ProjMod A))
    exact id_nonzero (𝟙_ (DrinfeldCenter (ProjMod A))) (congrArg (fun g => g.hom) h)
  obtain ⟨⟨e⟩, hneg, hne⟩ := exists_fermion_of_braided (k := k) H hK1
  let g : K' := H.obj (SuperVec.fermionLine k)
  have hg : (β_ g g).hom = -𝟙 (g ⊗ g) := by
    have h : (β_ g g).inv = -𝟙 (g ⊗ g) := hneg
    have h2 := (β_ g g).hom_inv_id
    rw [h, Preadditive.comp_neg, Category.comp_id] at h2
    exact neg_eq_iff_eq_neg.1 h2
  refine ⟨F.obj g, ⟨Functor.Monoidal.μIso F g g ≪≫ F.mapIso e ≪≫
    (Functor.Monoidal.εIso F).symm⟩, braiding_self_eq_neg_id_of_braided F g hg, ⟨fun i => ?_⟩⟩
  exact hne.false (F.preimageIso (i ≪≫ Functor.Monoidal.εIso F))

/-- **A class in the kernel is that of a category of dimension four with a fermion.** Let
`sᵢ : sVec ⥤ Z(Aᵢ)` be braided functors with centralizers `Zᵢ`, and `i : C ⥤ Z₂`, `j : Z₁ ⥤ Z₂`
braided functors, `j` fully faithful, with centralizing images and
`FPdim Z₂ = FPdim C * FPdim Z₁`. Then some `M` of dimension four with a fermion has the class
of `C` modulo centres. -/
theorem exists_dim_four_fermion_wittClass_eq (C : NondegenerateBraidedFusionCat.{v, v} k)
    {A₁ : Type (v + 1)} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
    [MonoidalPreadditive A₁] [MonoidalLinear k A₁] [IsFusion k A₁]
    {A₂ : Type (v + 1)} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
    [MonoidalPreadditive A₂] [MonoidalLinear k A₂] [IsFusion k A₂]
    (s₁ : (SuperVec k).1 ⥤ DrinfeldCenter A₁) [s₁.Braided] [s₁.Additive]
    (s₂ : (SuperVec k).1 ⥤ DrinfeldCenter A₂) [s₂.Braided] [s₂.Additive]
    (i : C.Obj ⥤ (centralizer s₂.essImage).FullSubcategory) [i.Braided] [i.Additive] [i.Linear k]
    (j : (centralizer s₁.essImage).FullSubcategory ⥤ (centralizer s₂.essImage).FullSubcategory)
    [j.Braided] [j.Additive] [j.Linear k] [j.Full] [j.Faithful]
    [IsFusion k (centralizer s₁.essImage).FullSubcategory]
    [IsFusion k (centralizer s₂.essImage).FullSubcategory]
    (hij : ∀ X Y, Centralize (i.obj X) (j.obj Y))
    (hd : FPdimCat k (centralizer s₂.essImage).FullSubcategory =
      FPdimCat k C.Obj * FPdimCat k (centralizer s₁.essImage).FullSubcategory) :
    ∃ M : NondegenerateBraidedFusionCat.{v, v} k, wittClass M = wittClass C ∧
      FPdimCat k M.Obj = 4 ∧
      ∃ f : M.Obj, Nonempty (f ⊗ f ≅ 𝟙_ M.Obj) ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧
        IsEmpty (f ≅ 𝟙_ M.Obj) := by
  let _ : RigidCategory A₁ := IsMultitensor.rigidCategory k A₁
  let _ : RigidCategory A₂ := IsMultitensor.rigidCategory k A₂
  have hF₁ : IsFusion k (DrinfeldCenter A₁) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hF₂ : IsFusion k (DrinfeldCenter A₂) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hM₁ := DrinfeldCenter.hasTrivialMugerCenter_of_isFusion (C := A₁) k inferInstance
  have hM₂ := DrinfeldCenter.hasTrivialMugerCenter_of_isFusion (C := A₂) k inferInstance
  let _ : RigidCategory (DrinfeldCenter A₁) := IsMultitensor.rigidCategory k (DrinfeldCenter A₁)
  let _ : RigidCategory (DrinfeldCenter A₂) := IsMultitensor.rigidCategory k (DrinfeldCenter A₂)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A₁)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A₂)
  let Z₁ := (centralizer s₁.essImage).FullSubcategory
  have h11 : 𝟙 (𝟙_ (DrinfeldCenter A₁)) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := DrinfeldCenter A₁)
    exact id_nonzero _
  have h21 : 𝟙 (𝟙_ (DrinfeldCenter A₂)) ≠ 0 := by
    have := simple_unit_of_isSemisimple k (C := DrinfeldCenter A₂)
    exact id_nonzero _
  -- the dimensions of the centralizers of the fermions
  obtain ⟨⟨e₁⟩, -, hn₁⟩ := exists_fermion_of_braided (k := k) s₁ h11
  obtain ⟨⟨e₂⟩, -, hn₂⟩ := exists_fermion_of_braided (k := k) s₂ h21
  have hd₁ := FPdimCat_eq_two_mul_of_centralizes k hM₁ e₁ hn₁ (centralizer s₁.essImage)
    fun X _ => centralizer_essImage_iff_centralize_fermionLine s₁ X
  have hd₂ := FPdimCat_eq_two_mul_of_centralizes k hM₂ e₂ hn₂ (centralizer s₂.essImage)
    fun X _ => centralizer_essImage_iff_centralize_fermionLine s₂ X
  -- the centralizer `N` of `C` in `Z(A₂)`
  let c : C.Obj ⥤ DrinfeldCenter A₂ := i ⋙ (centralizer s₂.essImage).ι
  have := faithful_of_monoidal k c h21
  have := full_of_hasTrivialMugerCenter k c (hasTrivialMugerCenter_obj C)
    (IsTensor.unit_end (k := k) (C := DrinfeldCenter A₂)).2
  obtain ⟨_, I, _, _, _, _, -⟩ := exists_isBraidedEquivalent_essImage k c
  have hI : IsFusion k c.essImage.FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k c.essImage
  have hCI : IsBraidedEquivalent k C.Obj c.essImage.FullSubcategory :=
    ⟨I, inferInstance, IsTensorFunctor.of_isEquivalence I, inferInstance⟩
  obtain ⟨hT, hiff⟩ := isDeligneProduct_tensor_centralizer_of_isNondegenerate_fullSubcategory
    c.essImage ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr
      (hCI.hasTrivialMugerCenter_iff.mp (hasTrivialMugerCenter_obj C)))
  let N := centralizer c.essImage
  have hNF : IsFusion k N.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k N
  have hNM : HasTrivialMugerCenter N.FullSubcategory :=
    (isNondegenerate_iff_hasTrivialMugerCenter k).mp
      (hiff.mp ((isNondegenerate_iff_hasTrivialMugerCenter k).mpr hM₂))
  let N₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨N.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hNF, hNM⟩
  let P₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨DrinfeldCenter A₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hF₂, hM₂⟩
  let Q₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨DrinfeldCenter A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hF₁, hM₁⟩
  have hdN : FPdimCat k (DrinfeldCenter A₂) = FPdimCat k C.Obj * FPdimCat k N.FullSubcategory := by
    rw [FPdimCat_eq_of_isTensorEquivalent k hCI.isTensorEquivalent]
    exact hT.FPdimCat_eq_mul
  have hCN : wittClass C * wittClass N₀ = 1 := by
    have hP : IsProduct C N₀ P₀ := isProduct_of_braided_pair (C := C) (D := N₀) (P := P₀) c N.ι
      (fun X Y => (Y.property _ (c.obj_mem_essImage X)).symm) hdN
    rw [← wittClass_eq_mul hP, wittClass_eq_one_iff, isCenter_iff_isFusionCenter]
    exact ⟨A₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, IsBraidedEquivalent.refl k _⟩
  have hR : wittClass Q₀.reverse = 1 := by
    rw [wittClass_reverse, inv_eq_one, wittClass_eq_one_iff, isCenter_iff_isFusionCenter]
    exact ⟨A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, IsBraidedEquivalent.refl k _⟩
  -- the two copies of `Z₁`
  let ι₁ : Z₁ ⥤ DrinfeldCenter A₁ := (centralizer s₁.essImage).ι
  let j' : Z₁ ⥤ DrinfeldCenter A₂ := j ⋙ (centralizer s₂.essImage).ι
  have hjN : ∀ Y, N (j'.obj Y) := fun Y W ⟨X, ⟨e⟩⟩ =>
    Centralize.of_iso_right e ((hij X Y).map (centralizer s₂.essImage).ι).symm
  let jN : Z₁ ⥤ N.FullSubcategory := N.lift j' hjN
  let hjm : jN.Monoidal := SubcategoryLift.monoidal _ _ hjN
  let hjb : jN.Braided :=
    { hjm with
      braided := fun X Y => by
        ext
        exact Functor.Braided.braided (F := j') X Y }
  have : jN.Additive := SubcategoryLift.additive _ j' _
  have : jN.Linear k := SubcategoryLift.linear _ j' _
  -- the product `W` of `Z(A₁)^rev` and `N`
  obtain ⟨W, hW⟩ := exists_isProduct Q₀.reverse N₀
  have hwW := wittClass_eq_mul hW
  obtain ⟨a, _, _, _, b, _, _, _, hab, hdW⟩ := hW.exists_braided_pair
  obtain ⟨hTW, hbW, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k a b
    (hasTrivialMugerCenter_obj Q₀.reverse) hNM hab hdW
  let T : RevBraided (DrinfeldCenter A₁) × N.FullSubcategory ⥤ W.Obj :=
    a.prod b ⋙ tensor W.Obj
  let _ : T.Monoidal := (inferInstance : (a.prod b ⋙ tensor W.Obj).Monoidal)
  obtain ⟨A, _, hA, hAd, hAc⟩ :=
    CanonicalAlgebra.exists_isCondensable_FPdim_eq k ι₁ jN T hTW hbW
  -- the fermion of `Z₁`
  let r : (SuperVec k).1 ⥤ RevBraided (DrinfeldCenter A₁) := RevBraided.toRev s₁
  let hrm : r.Monoidal := (inferInstance : (RevBraided.toRev s₁).Monoidal)
  let hrb : r.Braided :=
    { hrm with
      braided := fun X Y => by
        have h := RevBraided.μ_toRev_comp_map_braiding_inv s₁ X Y
        rwa [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h }
  let a' : RevBraided (DrinfeldCenter A₁) ⥤ W.Obj := a
  let _ : a'.Braided := (inferInstance : a.Braided)
  have : a'.Additive := (inferInstance : a.Additive)
  have hG : ∀ V, Centralize ((r ⋙ a').obj V) A := fun V => by
    refine hAc _ fun x y => Centralize.tensor_right ?_ (hab _ _)
    refine Centralize.map a' ((RevBraided.centralize_iff _ _).2 ?_)
    exact (x.property _ (s₁.obj_mem_essImage V)).symm
  obtain ⟨K, P, hP, hZ, hK, f, hf⟩ :=
    exists_fermion_isProduct_isCenter_of_isCondensable W hA (r ⋙ a') hG
  have hWK : wittClass W * wittClass K = 1 := by
    rw [← wittClass_eq_mul hP, wittClass_eq_one_iff]
    exact hZ
  rw [hwW, hR, one_mul] at hWK
  refine ⟨K, ?_, ?_, f, hf⟩
  · rw [eq_inv_of_mul_eq_one_right hWK, eq_inv_of_mul_eq_one_left hCN]
  · rw [hAd, hdW,
      show FPdimCat k Q₀.reverse.Obj = FPdimCat k (DrinfeldCenter A₁) from rfl, hd₁] at hK
    have hN2 : FPdimCat k N₀.Obj = 2 * FPdimCat k Z₁ :=
      mul_left_cancel₀ (FPdimCat_pos k C.Obj).ne' (by rw [← hdN, hd₂, hd]; ring)
    rw [hN2] at hK
    exact mul_right_cancel₀ (pow_ne_zero 2 (FPdimCat_pos k Z₁).ne') (hK.trans (by ring))

end NondegenerateBraidedFusionCat

end TensorCat
