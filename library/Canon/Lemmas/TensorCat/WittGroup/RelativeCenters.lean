/-
Relative centres of fusion categories over super vector spaces.
-/
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.WittGroup.CentralizerProduct
import Canon.Lemmas.TensorCat.WittRelation.CenterEmbeddings
import Canon.TensorCat.BraidedEquivalence

/-!
# Relative centres over super vector spaces

Let `k` be an algebraically closed field of characteristic zero.

* `TensorCat.exists_relativeCenter_of_fusion`: for a fusion category `A` over super vector
  spaces by `s`, the centralizer of the image of `s` in `Z(A)` is a braided fusion category in
  which super vector spaces are embedded centrally.
* `TensorCat.exists_relativeCenter_superVec`: super vector spaces, embedded in themselves by
  the identity, are a relative centre.
* `TensorCat.exists_relativeCenter_drinfeldCenter`: for a fusion category `A`, some product of
  `Z(A)` and super vector spaces is a relative centre.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Lift

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  (s : (SuperVec k).1 ⥤ DrinfeldCenter A) [s.Braided]

/-- The image of a braided functor from super vector spaces centralizes itself. -/
theorem centralizer_essImage_obj (V : (SuperVec k).1) :
    centralizer s.essImage (s.obj V) :=
  essImage_le_centralizer_essImage s _ (s.obj_mem_essImage V)

/-- The lift of `s` to the centralizer of its image is braided. -/
@[instance_reducible]
def liftCentralizerBraided :
    ((centralizer s.essImage).lift s (centralizer_essImage_obj s)).Braided where
  toMonoidal := SubcategoryLift.monoidal _ s (centralizer_essImage_obj s)
  braided X Y := ObjectProperty.hom_ext _ (Functor.Braided.braided (F := s) X Y)

end Lift

section Relative

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The relative centre of a fusion category over super vector spaces.** -/
theorem exists_relativeCenter_of_fusion {A : Type (v + 1)} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] (s : (SuperVec k).1 ⥤ DrinfeldCenter A) [s.Braided] [s.Additive] [s.Linear k]
    [(s ⋙ DrinfeldCenter.forget A).Full] [(s ⋙ DrinfeldCenter.forget A).Faithful] :
    letI f := (centralizer s.essImage).lift s (centralizer_essImage_obj s)
    letI := liftCentralizerBraided s
    IsFusion k (centralizer s.essImage).FullSubcategory ∧
      f.Additive ∧ f.Linear k ∧ f.Full ∧ f.Faithful ∧
      f.essImage ≤ mugerCenter (centralizer s.essImage).FullSubcategory ∧
      ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
        (s' : (SuperVec k).1 ⥤ DrinfeldCenter A) (_ : s'.Braided)
        (F : (centralizer s.essImage).FullSubcategory ⥤
          (centralizer s'.essImage).FullSubcategory) (_ : F.Braided),
        IsFusion k A ∧ s'.Additive ∧ s'.Linear k ∧
          (s' ⋙ DrinfeldCenter.forget A).Full ∧ (s' ⋙ DrinfeldCenter.forget A).Faithful ∧
          IsBraidedEquivalence k F ∧
          ∃ α : f ⋙ F ⋙ (centralizer s'.essImage).ι ≅ s', NatTrans.IsMonoidal α.hom := by
  let K := centralizer s.essImage
  let f := K.lift s (centralizer_essImage_obj s)
  let hf := liftCentralizerBraided s
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A)
  have : s.Faithful := Functor.Faithful.of_comp s (DrinfeldCenter.forget A)
  have : s.Full := Functor.Full.of_comp_faithful s (DrinfeldCenter.forget A)
  refine ⟨IsThickMonoidal.isFusion_fullSubcategory k K, SubcategoryLift.additive _ s _,
    SubcategoryLift.linear _ s _, ⟨fun {X Y} q => ⟨s.preimage q.hom, by ext; simp⟩⟩,
    ⟨fun {X Y} g h hgh => s.map_injective (congrArg (fun m => m.hom) hgh)⟩, ?_,
    A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    s, inferInstance, 𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩,
    Iso.refl _, ?_⟩
  · rintro Z ⟨V, ⟨e⟩⟩
    refine centralizer_of_iso e ((mugerCenter_iff _).2 fun W => ?_)
    exact Centralize.of_map K.ι (W.property _ (s.obj_mem_essImage V)).symm
  · constructor
    · simp
      rfl
    · intro X Y
      simp
      rfl

omit [IsAlgClosed k] [CharZero k] in
/-- Super vector spaces have a model with objects one universe above the morphisms. -/
theorem exists_small_superVec :
    ∃ (S : Type (v + 1)) (_ : Category.{v} S) (_ : Preadditive S) (_ : Linear k S)
      (_ : MonoidalCategory S) (_ : SymmetricCategory S) (_ : IsFusion k S)
      (H : (SuperVec k).1 ⥤ S) (_ : H.Braided),
      H.Additive ∧ H.Linear k ∧ H.IsEquivalence := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  obtain ⟨S, iC, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{v, v, v + 1} k (SuperVec k).1
  let iB : BraidedCategory S := BraidedCategory.ofFullyFaithful G
  let hG : G.Braided := braidedOfFullyFaithful G
  let iS : SymmetricCategory S :=
    { toBraidedCategory := iB
      symmetry := fun X Y => Centralize.of_map G
        (SymmetricCategory.symmetry (G.obj X) (G.obj Y)) }
  obtain ⟨H, hH, hHt, hHe⟩ :=
    IsBraidedEquivalent.symm (k := k) (⟨G, hG, hGt, hGe⟩ : IsBraidedEquivalent k S (SuperVec k).1)
  exact ⟨S, iC, iP, iL, iM, iS, hF, H, hH, hHt.additive, hHt.linear, hHe⟩

omit [IsAlgClosed k] [CharZero k] in
/-- **Super vector spaces are a relative centre**, by the identity. -/
theorem exists_relativeCenter_superVec :
    ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (s : (SuperVec k).1 ⥤ DrinfeldCenter A) (_ : s.Braided)
      (F : (SuperVec k).1 ⥤ (centralizer s.essImage).FullSubcategory) (_ : F.Braided),
      IsFusion k A ∧ s.Additive ∧ s.Linear k ∧
        (s ⋙ DrinfeldCenter.forget A).Full ∧ (s ⋙ DrinfeldCenter.forget A).Faithful ∧
        IsBraidedEquivalence k F ∧
        ∃ α : 𝟭 (SuperVec k).1 ⋙ F ⋙ (centralizer s.essImage).ι ≅ s,
          NatTrans.IsMonoidal α.hom := by
  obtain ⟨S, _, _, _, _, _, hS, H, _, _, _, _⟩ := exists_small_superVec k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := DrinfeldCenter.full_ofBraided (C := S)
  have := DrinfeldCenter.faithful_ofBraided (C := S)
  have := DrinfeldCenter.additive_ofBraided (C := S)
  have := DrinfeldCenter.linear_ofBraided (C := S) k
  let s : (SuperVec k).1 ⥤ DrinfeldCenter S := H ⋙ DrinfeldCenter.ofBraided S
  have he : (H ⋙ DrinfeldCenter.ofBraided S ⋙ DrinfeldCenter.forget S).Full :=
    Functor.Full.of_iso (NatIso.ofComponents (fun V => Iso.refl (H.obj V))
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      H ≅ H ⋙ DrinfeldCenter.ofBraided S ⋙ DrinfeldCenter.forget S)
  have hf : (H ⋙ DrinfeldCenter.ofBraided S ⋙ DrinfeldCenter.forget S).Faithful :=
    Functor.Faithful.of_iso (NatIso.ofComponents (fun V => Iso.refl (H.obj V))
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
      H ≅ H ⋙ DrinfeldCenter.ofBraided S ⋙ DrinfeldCenter.forget S)
  let K := centralizer s.essImage
  let F := K.lift s (centralizer_essImage_obj s)
  let hF := liftCentralizerBraided s
  have hFs : F.EssSurj := ⟨fun Z => by
    have h : centralizer (DrinfeldCenter.ofBraided S).essImage Z.obj := by
      rintro Y ⟨X, ⟨e⟩⟩
      exact Z.property Y ⟨H.objPreimage X,
        ⟨(DrinfeldCenter.ofBraided S).mapIso (H.objObjPreimageIso X) ≪≫ e⟩⟩
    rw [centralizer_essImage_ofBraided_of_symmetric] at h
    obtain ⟨X, ⟨e⟩⟩ := h
    exact ⟨H.objPreimage X,
      ⟨K.isoMk ((DrinfeldCenter.ofBraided S).mapIso (H.objObjPreimageIso X) ≪≫ e)⟩⟩⟩
  have : F.Full := ⟨fun {X Y} q => ⟨s.preimage q.hom, by ext; simp [F]⟩⟩
  have : F.Faithful := ⟨fun {X Y} g h hgh => s.map_injective (congrArg (fun m => m.hom) hgh)⟩
  have : F.Additive := SubcategoryLift.additive _ s _
  have : F.Linear k := SubcategoryLift.linear _ s _
  have : F.IsEquivalence := { }
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, s, inferInstance, F, hF, hS, inferInstance, inferInstance, he, hf,
    ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩, Iso.refl _, ?_⟩
  constructor
  · simp [F]
    rfl
  · intro X Y
    simp [F]
    rfl

/-- **A product of a Drinfeld centre with super vector spaces is a relative centre**: for a
fusion category `A`, some braided fusion category `Z` with a central embedding of super vector
spaces is both the product of `Z(A)` with them and a relative centre. -/
theorem exists_relativeCenter_drinfeldCenter (A : Type (v + 1)) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] :
    ∃ (Z : Type (v + 1)) (_ : Category.{v} Z) (_ : Preadditive Z) (_ : Linear k Z)
      (_ : MonoidalCategory Z) (_ : BraidedCategory Z) (_ : IsFusion k Z)
      (f : (SuperVec k).1 ⥤ Z) (_ : f.Braided),
      f.Additive ∧ f.Linear k ∧ f.Full ∧ f.Faithful ∧ f.essImage ≤ mugerCenter Z ∧
      (∃ (T : DrinfeldCenter A × (SuperVec k).1 ⥤ Z) (_ : T.Monoidal),
        IsDeligneProduct k T ∧ IsProdBraided T ∧
          Nonempty (f ≅ CategoryTheory.Prod.sectR (𝟙_ (DrinfeldCenter A)) (SuperVec k).1 ⋙ T)) ∧
      ∃ (B : Type (v + 1)) (_ : Category.{v} B) (_ : Preadditive B) (_ : Linear k B)
        (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
        (s : (SuperVec k).1 ⥤ DrinfeldCenter B) (_ : s.Braided)
        (F : Z ⥤ (centralizer s.essImage).FullSubcategory) (_ : F.Braided),
        IsFusion k B ∧ s.Additive ∧ s.Linear k ∧
          (s ⋙ DrinfeldCenter.forget B).Full ∧ (s ⋙ DrinfeldCenter.forget B).Faithful ∧
          IsBraidedEquivalence k F ∧
          ∃ α : f ⋙ F ⋙ (centralizer s.essImage).ι ≅ s, NatTrans.IsMonoidal α.hom := by
  obtain ⟨S, _, _, _, _, _, hS, H, _, _, _, _⟩ := exists_small_superVec k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory S := IsMultitensor.rigidCategory k S
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := IsLocallyFinite.hasFiniteBiproducts k S
  let E := DeligneProduct k A S
  let _ : Linear k E := matCompletionLinear k _
  let T₀ : A × S ⥤ E := DeligneProduct.box k A S
  let _ : T₀.Monoidal := DeligneProduct.boxMonoidal k A S
  have hT : IsDeligneProduct k T₀ := DeligneProduct.isDeligneProduct_box k A S
  have hE : IsFusion k E := hT.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  have : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter S) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter E) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hd : FPdimCat k (DrinfeldCenter E) =
      FPdimCat k (DrinfeldCenter A) * FPdimCat k (DrinfeldCenter S) := by
    rw [DrinfeldCenter.FPdimCat_eq_sq, DrinfeldCenter.FPdimCat_eq_sq,
      DrinfeldCenter.FPdimCat_eq_sq, hT.FPdimCat_eq_mul, mul_pow]
  let i := DrinfeldCenter.fstEmbedding hT
  let j := DrinfeldCenter.sndEmbedding hT
  have hij := DrinfeldCenter.centralize_fstEmbedding_sndEmbedding hT
  obtain ⟨hM, -, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul k i j
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance)
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance) hij hd
  have := DrinfeldCenter.full_ofBraided (C := S)
  have := DrinfeldCenter.faithful_ofBraided (C := S)
  have := DrinfeldCenter.additive_ofBraided (C := S)
  have := DrinfeldCenter.linear_ofBraided (C := S) k
  let s₀ : (SuperVec k).1 ⥤ DrinfeldCenter S := H ⋙ DrinfeldCenter.ofBraided S
  have hs₀ : centralizer s₀.essImage ≤ s₀.essImage := by
    intro W hW
    have h : centralizer (DrinfeldCenter.ofBraided S).essImage W := by
      rintro Y ⟨X, ⟨e⟩⟩
      exact hW Y ⟨H.objPreimage X,
        ⟨(DrinfeldCenter.ofBraided S).mapIso (H.objObjPreimageIso X) ≪≫ e⟩⟩
    rw [centralizer_essImage_ofBraided_of_symmetric] at h
    obtain ⟨X, ⟨e⟩⟩ := h
    exact ⟨H.objPreimage X,
      ⟨(DrinfeldCenter.ofBraided S).mapIso (H.objObjPreimageIso X) ≪≫ e⟩⟩
  let s := s₀ ⋙ j
  have := hT.full_sndFunctor
  have := hT.faithful_sndFunctor
  have hiso : H ⋙ sndFunctor T₀ ≅ s ⋙ DrinfeldCenter.forget E :=
    NatIso.ofComponents (fun V => Iso.refl _) fun {X Y} g =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : (s ⋙ DrinfeldCenter.forget E).Full := Functor.Full.of_iso hiso
  have : (s ⋙ DrinfeldCenter.forget E).Faithful := Functor.Faithful.of_iso hiso
  obtain ⟨hK, hfa, hfl, hff, hft, hfm, hrel⟩ := exists_relativeCenter_of_fusion k s
  obtain ⟨T, hTm, hTd, hTb, hTi⟩ :=
    exists_isDeligneProduct_centralizer i j s₀ hij hM hs₀ (centralizer_essImage_obj s)
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hK,
    _, liftCentralizerBraided s, hfa, hfl, hff, hft, hfm, ⟨T, hTm, hTd, hTb, hTi⟩, hrel⟩

end Relative

end TensorCat
