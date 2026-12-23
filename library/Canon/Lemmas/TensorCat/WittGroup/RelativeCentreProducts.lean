/-
Products of relative centres over super vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.LocalModule.FreeFullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.Lemmas.TensorCat.WittGroup.FermionCondensation
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreRecognition
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs
import Canon.Lemmas.TensorCat.WittGroup.SuperReverse

/-!
# Products of relative centres over super vector spaces

* `TensorCat.LocalMod.isFusionCenter_of_isFusionCenter`: the local modules over a condensable
  algebra of a Drinfeld centre form a Drinfeld centre.
* `TensorCat.exists_center_of_two_fermion_embeddings`: two categories, each embedded in a
  Drinfeld centre in the centralizer of a fermion, embed with centralizing images in the centre
  obtained by condensing the pair of fermions, and the fermions become isomorphic.
* `TensorCat.isRelativeCenter_of_isSuperTensorProduct`: the tensor product over super vector
  spaces of two relative centres is a relative centre.
* `TensorCat.isRelativeCenter_of_isSuperTensorProduct_reverse`: so is the tensor product of a
  category over super vector spaces and its reverse; bundled versions are in the namespace
  `TensorCat.SuperBraidedFusionCat`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe v u u' u₁ u₂ u₃

noncomputable section

namespace TensorCat

section Condense

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- The local modules over a condensable algebra in a Drinfeld centre form a Drinfeld centre. -/
theorem LocalMod.isFusionCenter_of_isFusionCenter {M : Type (v + 1)} [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [BraidedCategory M] [MonoidalPreadditive M]
    [MonoidalLinear k M] [IsFusion k M] [HasCoequalizers M]
    [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (hM : IsFusionCenter k M) (hMM : HasTrivialMugerCenter M) {Al : M} [MonObj Al]
    [IsCommMonObj Al] (hAl : IsCondensable k Al) : IsFusionCenter k (LocalMod Al) := by
  let M₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hMM⟩
  let L₀ : NondegenerateBraidedFusionCat.{v, v} k :=
    ⟨LocalMod Al, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      LocalMod.isFusion_of_isNondegenerate k hMM hAl, LocalMod.hasTrivialMugerCenter k hMM hAl⟩
  have hw : NondegenerateBraidedFusionCat.wittClass L₀ = 1 :=
    ((NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated (C := M₀) (D := L₀)).2
      (isWittRelated_localMod k hMM hAl)).symm.trans
      (NondegenerateBraidedFusionCat.wittClass_eq_one_iff.2
        (NondegenerateBraidedFusionCat.isCenter_iff_isFusionCenter.2 hM))
  exact NondegenerateBraidedFusionCat.isCenter_iff_isFusionCenter.1
    (NondegenerateBraidedFusionCat.wittClass_eq_one_iff.1 hw)

section Pair

variable {Y₁ : Type u₁} [Category.{v} Y₁] [Preadditive Y₁] [Linear k Y₁] [MonoidalCategory Y₁]
  [BraidedCategory Y₁] [IsFusion k Y₁]
  {Y₂ : Type u₂} [Category.{v} Y₂] [Preadditive Y₂] [Linear k Y₂] [MonoidalCategory Y₂]
  [BraidedCategory Y₂] [IsFusion k Y₂]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [IsFusion k M]
  [HasCoequalizers M] [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {T : Y₁ × Y₂ ⥤ M} [T.Monoidal] {f : Y₁} {f' : Y₂}

/-- A fermion receives no non-zero morphism from the unit object. -/
private theorem hom_unit_fermion_eq_zero (hf : IsInvertible f)
    (hff : (β_ f f).hom = (-1 : k) • 𝟙 _) (g : 𝟙_ Y₁ ⟶ f) : g = 0 := by
  have := IsLocallyFinite.hasKernels k Y₁
  have : Simple (𝟙_ Y₁) := IsFusion.simple_unit k Y₁
  by_contra hg
  have := hf.simple k
  have := isIso_of_hom_simple hg
  exact (isEmpty_fermion_iso_unit k hf hff two_ne_zero).false (asIso g).symm

omit [IsFusion k Y₂] [HasCoequalizers M] [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The algebra of the product of two fermions. -/
theorem exists_isCondensable_prod_fermion (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hf : IsInvertible f) (hff : (β_ f f).hom = (-1 : k) • 𝟙 _) (e : f ⊗ f ≅ 𝟙_ Y₁)
    (hff' : (β_ f' f').hom = (-1 : k) • 𝟙 _) (e' : f' ⊗ f' ≅ 𝟙_ Y₂) :
    ∃ (Al : M) (_ : MonObj Al) (_ : IsCommMonObj Al), IsCondensable k Al ∧ FPdim Al = 2 ∧
      (∀ V : M, Centralize V (T.obj (f, f')) → Centralize V Al) ∧
      ∃ (b : BinaryBicone (𝟙_ M) (T.obj (f, f'))) (i : Al ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[Al] ≫ i.hom = b.inl := by
  have hβ : (β_ (T.obj (f, f')) (T.obj (f, f'))).hom = 𝟙 _ := by
    rw [hb.braiding_self_obj_eq_smul hT hff hff', neg_mul_neg, _root_.one_mul, one_smul]
  let ε : T.obj (f, f') ⊗ T.obj (f, f') ≅ 𝟙_ M :=
    Functor.Monoidal.μIso T (f, f') (f, f') ≪≫ T.mapIso (Iso.prod e e') ≪≫
      (Functor.Monoidal.εIso T).symm
  have hX : ∀ g : 𝟙_ M ⟶ T.obj (f, f'), g = 0 := fun g => by
    have h0 : Functor.OplaxMonoidal.η T ≫ g = 0 :=
      hT.eq_zero_of_forall_left_eq_zero (Y := 𝟙_ Y₂) (Y' := f')
        (hom_unit_fermion_eq_zero k hf hff) _
    rw [← Category.id_comp g, ← Functor.Monoidal.ε_η T, Category.assoc, h0, comp_zero]
  have : Simple (𝟙_ M) := IsFusion.simple_unit k M
  have := IsLocallyFinite.hasFiniteBiproducts k M
  obtain ⟨Al, hMon, hComm, hAl, b, i, ⟨hbil⟩, hη, -⟩ := exists_isCondensable_of_boson k
    two_ne_zero _ ε hβ (IsLocallyFinite.exists_eq_smul_id_of_simple k _ inferInstance)
    (id_nonzero _) hX
  refine ⟨Al, hMon, hComm, hAl, ?_, fun V hV => ?_, b, i, ⟨hbil⟩, hη⟩
  · rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit k b hbil,
      FrobeniusPerron.FPdim_unit k, show FPdim (T.obj (f, f')) = 1 from
        GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k ε]
    norm_num
  · have hpt : Centralize b.pt V :=
      Centralize.of_isBilimit (b := b.toBicone) (b.toBiconeIsBilimit.symm hbil) fun j => by
        rcases j with _ | _
        · exact centralize_unit_left V
        · exact hV.symm
    exact (hpt.of_iso_left i.symm).symm

end Pair

/-- **Condensing the product of two fermions.**  Categories `Z₁`, `Z₂` embedded in braided
fusion categories `Y₁`, `Y₂` in the centralizers of fermions embed, with centralizing images in
which the two fermions are isomorphic, in the local modules over the algebra of the product of
the fermions. -/
theorem exists_embeddings_localMod_of_fermions
    {Y₁ : Type u₁} [Category.{v} Y₁] [Preadditive Y₁] [Linear k Y₁] [MonoidalCategory Y₁]
    [BraidedCategory Y₁] [IsFusion k Y₁]
    {Y₂ : Type u₂} [Category.{v} Y₂] [Preadditive Y₂] [Linear k Y₂] [MonoidalCategory Y₂]
    [BraidedCategory Y₂] [IsFusion k Y₂]
    {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [IsFusion k M]
    [HasCoequalizers M] [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {T : Y₁ × Y₂ ⥤ M} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    {Z₁ : Type u} [Category.{v} Z₁] [Preadditive Z₁] [Linear k Z₁] [MonoidalCategory Z₁]
    [BraidedCategory Z₁]
    {Z₂ : Type u'} [Category.{v} Z₂] [Preadditive Z₂] [Linear k Z₂] [MonoidalCategory Z₂]
    [BraidedCategory Z₂]
    (ι₁ : Z₁ ⥤ Y₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear k] [ι₁.Full] [ι₁.Faithful]
    (ι₂ : Z₂ ⥤ Y₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear k] [ι₂.Full] [ι₂.Faithful]
    {z₁ : Z₁} {z₂ : Z₂}
    (h₁ : ∀ X, Centralize (ι₁.obj X) (ι₁.obj z₁)) (hi₁ : IsInvertible (ι₁.obj z₁))
    (hb₁ : (β_ (ι₁.obj z₁) (ι₁.obj z₁)).hom = (-1 : k) • 𝟙 _)
    (h₂ : ∀ X, Centralize (ι₂.obj X) (ι₂.obj z₂)) (hi₂ : IsInvertible (ι₂.obj z₂))
    (hb₂ : (β_ (ι₂.obj z₂) (ι₂.obj z₂)).hom = (-1 : k) • 𝟙 _)
    (e₂ : ι₂.obj z₂ ⊗ ι₂.obj z₂ ≅ 𝟙_ Y₂)
    {Al : M} [MonObj Al] [IsCommMonObj Al] [IsFusion k (LocalMod Al)]
    (hcen : ∀ V : M, Centralize V (T.obj (ι₁.obj z₁, ι₂.obj z₂)) → Centralize V Al)
    (b : BinaryBicone (𝟙_ M) (T.obj (ι₁.obj z₁, ι₂.obj z₂))) (hbil : b.IsBilimit)
    (i : Al ≅ b.pt) (hη : η[Al] ≫ i.hom = b.inl) :
    ∃ (G₁ : Z₁ ⥤ LocalMod Al) (_ : G₁.Braided) (G₂ : Z₂ ⥤ LocalMod Al) (_ : G₂.Braided),
      G₁.Additive ∧ G₁.Linear k ∧ G₁.Full ∧ G₁.Faithful ∧
      G₂.Additive ∧ G₂.Linear k ∧ G₂.Full ∧ G₂.Faithful ∧
      (∀ X Y, Centralize (G₁.obj X) (G₂.obj Y)) ∧ Nonempty (G₁.obj z₁ ≅ G₂.obj z₂) := by
  have : Simple (𝟙_ Y₁) := IsFusion.simple_unit k Y₁
  have : Simple (𝟙_ Y₂) := IsFusion.simple_unit k Y₂
  let f := ι₁.obj z₁
  let f' := ι₂.obj z₂
  have hf0 : ∀ g : 𝟙_ Y₁ ⟶ f, g = 0 := hom_unit_fermion_eq_zero k hi₁ hb₁
  have hf0' : ∀ g : 𝟙_ Y₂ ⟶ f', g = 0 := hom_unit_fermion_eq_zero k hi₂ hb₂
  -- the two functors
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  have : (fstFunctor T).Full :=
    hT.full_prod'_const_comp (𝟭 _) (𝟙_ Y₂)
      (IsLocallyFinite.exists_eq_smul_id_of_simple k _ inferInstance)
  have : (fstFunctor T).Faithful :=
    hT.faithful_prod'_const_comp (𝟭 _) (𝟙_ Y₂) (id_nonzero _)
  have := hT.full_sndFunctor
  have := hT.faithful_sndFunctor
  have hc₁ : ∀ W : Z₁, Centralize ((ι₁ ⋙ fstFunctor T).obj W) Al := fun W =>
    hcen _ (IsProdBraided.centralize_map_prod hb (h₁ W) (centralize_unit_left f'))
  have hc₂ : ∀ W : Z₂, Centralize ((ι₂ ⋙ sndFunctor T).obj W) Al := fun W =>
    hcen _ (IsProdBraided.centralize_map_prod hb (centralize_unit_left f) (h₂ W))
  obtain ⟨hG₁f, hG₁i⟩ := LocalMod.freeFunctor_full_and_faithful_of_binaryBicone
    (ι₁ ⋙ fstFunctor T) hc₁ b hbil i hη fun d d' q =>
      (cancel_mono (Functor.LaxMonoidal.μ T (ι₁.obj d', 𝟙_ Y₂) (f, f'))).1
        ((hT.eq_zero_of_forall_right_eq_zero (fun g => by
          rw [← cancel_mono (λ_ f').hom, zero_comp, hf0' (g ≫ (λ_ f').hom)]) _).trans
          zero_comp.symm)
  obtain ⟨hG₂f, hG₂i⟩ := LocalMod.freeFunctor_full_and_faithful_of_binaryBicone
    (ι₂ ⋙ sndFunctor T) hc₂ b hbil i hη fun d d' q =>
      (cancel_mono (Functor.LaxMonoidal.μ T (𝟙_ Y₁, ι₂.obj d') (f, f'))).1
        ((hT.eq_zero_of_forall_left_eq_zero (fun g => by
          rw [← cancel_mono (λ_ f).hom, zero_comp, hf0 (g ≫ (λ_ f).hom)]) _).trans
          zero_comp.symm)
  refine ⟨LocalMod.freeFunctor (ι₁ ⋙ fstFunctor T) hc₁, inferInstance,
    LocalMod.freeFunctor (ι₂ ⋙ sndFunctor T) hc₂, inferInstance, inferInstance, inferInstance,
    hG₁f, hG₁i, inferInstance, inferInstance, hG₂f, hG₂i, fun X₁ Y₂' => ?_, ?_⟩
  · let D := centralizer fun Y : M => Y = Al
    let F : D.FullSubcategory ⥤ LocalMod Al :=
      LocalMod.freeFunctor D.ι fun d => d.property Al rfl
    let d₁ : D.FullSubcategory :=
      ⟨(fstFunctor T).obj (ι₁.obj X₁), fun Y hY => (show Y = Al from hY).symm ▸ hc₁ X₁⟩
    let d₂ : D.FullSubcategory :=
      ⟨(sndFunctor T).obj (ι₂.obj Y₂'), fun Y hY => (show Y = Al from hY).symm ▸ hc₂ Y₂'⟩
    exact Centralize.map F (Centralize.of_map D.ι (X := d₁) (Y := d₂)
      (IsProdBraided.centralize_map_prod hb (centralize_unit_right _) (centralize_unit_left _)))
  -- the two fermions become isomorphic
  · let V : M := (fstFunctor T).obj f
    let W : M := (sndFunctor T).obj f'
    have hVi : IsInvertible V := hi₁.map (fstFunctor T)
    have hWi : IsInvertible W := hi₂.map (sndFunctor T)
    let j : V ≅ W ⊗ T.obj (f, f') := T.mapIso (Iso.prod (λ_ f).symm e₂.symm) ≪≫
      (Functor.Monoidal.μIso T (𝟙_ Y₁, f') (f, f')).symm
    let g : V ⟶ W ⊗ Al := j.hom ≫ W ◁ (b.inr ≫ i.inv)
    have hg : g ≠ 0 := fun h0 => by
      have hW : W ◁ (b.inr ≫ i.inv) ≫ W ◁ (i.hom ≫ b.snd) = 𝟙 (W ⊗ T.obj (f, f')) := by
        rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, i.inv_hom_id_assoc, b.inr_snd,
          MonoidalCategory.whiskerLeft_id]
      have h1 : j.hom = 0 := by
        rw [← Category.comp_id j.hom, ← hW, ← Category.assoc]
        exact (congrArg (· ≫ W ◁ (i.hom ≫ b.snd)) h0).trans zero_comp
      have := hVi.simple k
      exact id_nonzero V (by rw [← j.hom_inv_id, h1, zero_comp])
    let d : LocalMod.free Al V (hc₁ z₁) ⟶ LocalMod.free Al W (hc₂ z₂) :=
      LocalMod.freeDesc (hc₁ z₁) _ g
    have hd : d ≠ 0 := fun h0 => hg (by
      rw [← LocalMod.freeGen_freeDesc (hc₁ z₁) (LocalMod.free Al W (hc₂ z₂)) g]
      change _ ≫ d.1 = 0
      rw [h0]
      exact comp_zero)
    have : Simple (LocalMod.free Al V (hc₁ z₁)) :=
      (LocalMod.isInvertible_free_of_centralize k (hc₁ z₁) hVi).simple k
    have : Simple (LocalMod.free Al W (hc₂ z₂)) :=
      (LocalMod.isInvertible_free_of_centralize k (hc₂ z₂) hWi).simple k
    have := IsLocallyFinite.hasKernels k (LocalMod Al)
    have : IsIso d := isIso_of_hom_simple hd
    exact ⟨@asIso _ _ _ _ d this⟩

/-- **A centre for two fermions.**  Categories embedded in the Drinfeld centres of `A` and `B` in
the centralizers of fermions embed, with centralizing images in which the fermions are
isomorphic, in the centre of a fusion category `C` with
`4 * (FPdim C) ^ 2 = (FPdim A) ^ 2 * (FPdim B) ^ 2`. -/
theorem exists_center_of_two_fermion_embeddings
    {A : Type (v + 1)} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    {B : Type (v + 1)} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [MonoidalPreadditive B] [MonoidalLinear k B] [IsFusion k B]
    {Z₁ : Type u} [Category.{v} Z₁] [Preadditive Z₁] [Linear k Z₁] [MonoidalCategory Z₁]
    [BraidedCategory Z₁]
    {Z₂ : Type u'} [Category.{v} Z₂] [Preadditive Z₂] [Linear k Z₂] [MonoidalCategory Z₂]
    [BraidedCategory Z₂]
    (ι₁ : Z₁ ⥤ DrinfeldCenter A) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear k] [ι₁.Full] [ι₁.Faithful]
    (ι₂ : Z₂ ⥤ DrinfeldCenter B) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear k] [ι₂.Full] [ι₂.Faithful]
    {z₁ : Z₁} {z₂ : Z₂}
    (h₁ : ∀ X, Centralize (ι₁.obj X) (ι₁.obj z₁)) (hi₁ : IsInvertible (ι₁.obj z₁))
    (hb₁ : (β_ (ι₁.obj z₁) (ι₁.obj z₁)).hom = (-1 : k) • 𝟙 _)
    (e₁ : ι₁.obj z₁ ⊗ ι₁.obj z₁ ≅ 𝟙_ (DrinfeldCenter A))
    (h₂ : ∀ X, Centralize (ι₂.obj X) (ι₂.obj z₂)) (hi₂ : IsInvertible (ι₂.obj z₂))
    (hb₂ : (β_ (ι₂.obj z₂) (ι₂.obj z₂)).hom = (-1 : k) • 𝟙 _)
    (e₂ : ι₂.obj z₂ ⊗ ι₂.obj z₂ ≅ 𝟙_ (DrinfeldCenter B)) :
    ∃ (C : Type (v + 1)) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear k C)
      (_ : IsFusion k C)
      (F₁ : Z₁ ⥤ DrinfeldCenter C) (_ : F₁.Braided) (F₂ : Z₂ ⥤ DrinfeldCenter C) (_ : F₂.Braided),
      F₁.Additive ∧ F₁.Linear k ∧ F₁.Full ∧ F₁.Faithful ∧
      F₂.Additive ∧ F₂.Linear k ∧ F₂.Full ∧ F₂.Faithful ∧
      (∀ X Y, Centralize (F₁.obj X) (F₂.obj Y)) ∧
      Nonempty (F₁.obj z₁ ≅ F₂.obj z₂) ∧
      4 * FPdimCat k C ^ 2 = FPdimCat k A ^ 2 * FPdimCat k B ^ 2 := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory B := IsMultitensor.rigidCategory k B
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZB : IsFusion k (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨E, _, _, _, _, _, _, hE, T, _, hT, hb, hdE⟩ :=
    exists_fusion_center_isDeligneProduct k A B
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  have hM : IsFusion k (DrinfeldCenter E) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hMM : HasTrivialMugerCenter (DrinfeldCenter E) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hE
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter E)
  have := IsMultitensor.monoidalLinear (k := k) (C := DrinfeldCenter E)
  let _ := IsLocallyFinite.toAbelian k (DrinfeldCenter E)
  let _ : RigidCategory (DrinfeldCenter E) := IsMultitensor.rigidCategory k _
  have : ∀ X : DrinfeldCenter E, PreservesColimitsOfSize.{0, 0} (tensorLeft X) := fun X =>
    (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  have : ∀ X : DrinfeldCenter E, PreservesColimitsOfSize.{0, 0} (tensorRight X) := fun X =>
    (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  obtain ⟨Al, _, _, hAl, hdA, hcen, b, i, ⟨hbil⟩, hη⟩ :=
    exists_isCondensable_prod_fermion k hT hb hi₁ hb₁ e₁ hb₂ e₂
  have hL : IsFusion k (LocalMod Al) := LocalMod.isFusion_of_isNondegenerate k hMM hAl
  obtain ⟨G₁, _, G₂, _, _, _, _, _, _, _, _, _, hcent, ⟨e⟩⟩ :=
    exists_embeddings_localMod_of_fermions k hT hb ι₁ ι₂ h₁ hi₁ hb₁ h₂ hi₂ hb₂ e₂ hcen b hbil i hη
  obtain ⟨C, _, _, _, _, _, _, hC, H, hHb, hHt, hHe⟩ :=
    LocalMod.isFusionCenter_of_isFusionCenter k (M := DrinfeldCenter E)
      ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hE, IsBraidedEquivalent.refl k _⟩ hMM hAl
  have := hHt.additive
  have := hHt.linear
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hC, G₁ ⋙ H, inferInstance, G₂ ⋙ H, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun X₁ Y₂ => Centralize.map H (hcent X₁ Y₂), ⟨H.mapIso e⟩, ?_⟩
  have h1 : FPdimCat k (LocalMod Al) = FPdimCat k (DrinfeldCenter C) := by
    let _ : RigidCategory C := IsMultitensor.rigidCategory k C
    have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    exact FPdimCat_eq_of_isTensorEquivalent k
      (IsBraidedEquivalent.isTensorEquivalent ⟨H, hHb, hHt, hHe⟩)
  have h2 := LocalMod.FPdimCat_mul_FPdim_sq k hMM hAl
  rw [h1, hdA, DrinfeldCenter.FPdimCat_eq_sq, DrinfeldCenter.FPdimCat_eq_sq, hdE, mul_pow] at h2
  rw [← h2]
  ring

end Condense

section Products

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The tensor product over super vector spaces of two relative centres is a relative
centre**, by any central embedding of super vector spaces. -/
theorem isRelativeCenter_of_isSuperTensorProduct
    {Z₁ : Type u₁} [Category.{v} Z₁] [Preadditive Z₁] [Linear k Z₁] [MonoidalCategory Z₁]
    [BraidedCategory Z₁] [IsFusion k Z₁]
    {Z₂ : Type u₂} [Category.{v} Z₂] [Preadditive Z₂] [Linear k Z₂] [MonoidalCategory Z₂]
    [BraidedCategory Z₂] [IsFusion k Z₂]
    {f₁ : (SuperVec k).1 ⥤ Z₁} [f₁.Braided] [f₁.Additive] [f₁.Linear k] [f₁.Full] [f₁.Faithful]
    {f₂ : (SuperVec k).1 ⥤ Z₂} [f₂.Braided] [f₂.Additive] [f₂.Linear k] [f₂.Full] [f₂.Faithful]
    (h₁ : IsSuperWittEquivalent.IsRelativeCenter k f₁)
    (h₂ : IsSuperWittEquivalent.IsRelativeCenter k f₂)
    {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] (hQ : IsSuperTensorProduct k f₁ f₂ Q)
    (g : (SuperVec k).1 ⥤ Q) [g.Braided] [g.Additive] [g.Linear k]
    (hg : g.essImage ≤ mugerCenter Q) :
    IsSuperWittEquivalent.IsRelativeCenter k g := by
  have hm₁ := h₁.essImage_eq_mugerCenter
  obtain ⟨A, _, _, _, _, _, _, hA, ι₁, _, _, _, _, _, hc₁, hi₁, hb₁, ⟨e₁⟩, hd₁⟩ :=
    h₁.exists_centerEmbedding
  obtain ⟨B, _, _, _, _, _, _, hB, ι₂, _, _, _, _, _, hc₂, hi₂, hb₂, ⟨e₂⟩, hd₂⟩ :=
    h₂.exists_centerEmbedding
  obtain ⟨C, _, _, _, _, _, _, hC, F₁, _, F₂, _, _, _, _, _, _, _, _, _, hc, hψ, hd⟩ :=
    exists_center_of_two_fermion_embeddings k ι₁ ι₂ hc₁ hi₁ hb₁ e₁ hc₂ hi₂ hb₂ e₂
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k Q := hQ.isFusion k
  obtain ⟨Φ, _, _, _, _, _⟩ := hQ.exists_fullyFaithful_of_pair k F₁ F₂ hm₁ hc hψ.some
  have hdQ := hQ.two_mul_FPdimCat k
  refine isRelativeCenter_of_fullyFaithful k g hg Φ ?_
  nlinarith

/-- **A tensor product over super vector spaces of a category and its reverse is a relative
centre.** -/
theorem isRelativeCenter_of_isSuperTensorProduct_reverse
    {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFusion k D]
    {e : (SuperVec k).1 ⥤ D} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
    (he : e.essImage = mugerCenter D)
    [(RevBraided.superEmb e).Additive] [(RevBraided.superEmb e).Linear k]
    [(RevBraided.superEmb e).Full] [(RevBraided.superEmb e).Faithful]
    {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] (hQ : IsSuperTensorProduct k e (RevBraided.superEmb e) Q)
    (g : (SuperVec k).1 ⥤ Q) [g.Braided] [g.Additive] [g.Linear k]
    (hg : g.essImage ≤ mugerCenter Q) :
    IsSuperWittEquivalent.IsRelativeCenter k g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have : IsFusion k (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := DrinfeldCenter.full_ofBraided (C := D)
  have := DrinfeldCenter.faithful_ofBraided (C := D)
  have := DrinfeldCenter.additive_ofBraided (C := D)
  have := DrinfeldCenter.linear_ofBraided (C := D) k
  let R : RevBraided D ⥤ DrinfeldCenter D := DrinfeldCenter.ofReverseBraided D
  let hRm : R.Monoidal := DrinfeldCenter.ofReverseBraidedMonoidal D
  let hRb : R.Braided :=
    @Functor.Braided.mk D _ _ (reverseBraiding D) (DrinfeldCenter D) _ _ _
      (DrinfeldCenter.ofReverseBraided D) (DrinfeldCenter.ofReverseBraidedMonoidal D)
      (DrinfeldCenter.μ_comp_map_braiding_ofReverseBraided (C := D))
  have : R.Full := DrinfeldCenter.full_ofReverseBraided (C := D)
  have : R.Faithful := DrinfeldCenter.faithful_ofReverseBraided (C := D)
  have : R.Additive := DrinfeldCenter.additive_ofReverseBraided (C := D)
  have : R.Linear k := DrinfeldCenter.linear_ofReverseBraided (C := D) k
  have hψ : Nonempty ((DrinfeldCenter.ofBraided D).obj (e.obj (SuperVec.fermionLine k)) ≅
      R.obj ((RevBraided.superEmb e).obj (SuperVec.fermionLine k))) :=
    DrinfeldCenter.nonempty_iso_of_mugerCenter (he ▸ e.obj_mem_essImage _)
  have : IsFusion k Q := hQ.isFusion k
  obtain ⟨Φ, _, _, _, _, _⟩ := hQ.exists_fullyFaithful_of_pair k (DrinfeldCenter.ofBraided D) R
    he DrinfeldCenter.centralize_ofBraided_ofReverseBraided hψ.some
  have hdQ := hQ.two_mul_FPdimCat k
  refine isRelativeCenter_of_fullyFaithful k g hg Φ ?_
  rw [hdQ, sq]
  rfl

end Products

section Bundled

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {D D' Q : SuperBraidedFusionCat.{v, v} k}

/-- A tensor product over super vector spaces of two relative centres is a relative centre. -/
theorem SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct
    (h : IsSuperWittEquivalent.IsRelativeCenter k D.emb)
    (h' : IsSuperWittEquivalent.IsRelativeCenter k D'.emb)
    (hQ : IsSuperTensorProduct k D.emb D'.emb Q.Obj) :
    IsSuperWittEquivalent.IsRelativeCenter k Q.emb :=
  TensorCat.isRelativeCenter_of_isSuperTensorProduct k h h' hQ Q.emb
    Q.2.2.2.2.2.2.2.2.2.2.2.2.2.le

/-- A tensor product over super vector spaces of a category and its reverse is a relative
centre. -/
theorem SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse
    (hQ : IsSuperTensorProduct k D.emb D.reverse.emb Q.Obj) :
    IsSuperWittEquivalent.IsRelativeCenter k Q.emb :=
  haveI : (RevBraided.superEmb D.emb).Additive := inferInstanceAs D.emb.Additive
  haveI : (RevBraided.superEmb D.emb).Linear k := inferInstanceAs (D.emb.Linear k)
  haveI : (RevBraided.superEmb D.emb).Full := inferInstanceAs D.emb.Full
  haveI : (RevBraided.superEmb D.emb).Faithful := inferInstanceAs D.emb.Faithful
  TensorCat.isRelativeCenter_of_isSuperTensorProduct_reverse k
    D.2.2.2.2.2.2.2.2.2.2.2.2.2 hQ Q.emb Q.2.2.2.2.2.2.2.2.2.2.2.2.2.le

end Bundled

end TensorCat
