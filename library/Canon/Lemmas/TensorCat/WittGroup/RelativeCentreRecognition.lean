import Canon.Lemmas.DrinfeldCenter.ToricSimples
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.CentralizerNondegenerate
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf
import Canon.Lemmas.TensorCat.WittGroup.FourClasses
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.TensorCat.SuperWitt

/-!
# Recognition of relative centres over super vector spaces

* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter.exists_centerEmbedding`: a relative centre
  is the centralizer of a fermion in a Drinfeld centre, of half its dimension.
* `TensorCat.DrinfeldCenter.isEmpty_forget_iso_unit_of_fermion`: a fermion of a Drinfeld centre
  does not lie over the unit object.
* `TensorCat.isRelativeCenter_of_fullyFaithful`: a category `Q` over super vector spaces that
  embeds in the centre of a fusion category `A` with `2 * FPdim Q = (FPdim A) ^ 2` is a relative
  centre.
* `TensorCat.IsSuperWittEquivalent.IsRelativeCenter.essImage_eq_mugerCenter`: in a relative
  centre the image of super vector spaces is the Müger centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

universe w v u

namespace TensorCat

section Fermion

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

include k in
/-- An object of a Drinfeld centre whose braiding with itself is `-1` does not lie over the unit
object: the half-braiding of such an object at the unit object is the trivial one. -/
theorem DrinfeldCenter.isEmpty_forget_iso_unit_of_fermion (h2 : (2 : k) ≠ 0)
    (hA : 𝟙 (𝟙_ A) ≠ 0) {Y : DrinfeldCenter A} (hY : (β_ Y Y).hom = (-1 : k) • 𝟙 (Y ⊗ Y)) :
    IsEmpty ((DrinfeldCenter.forget A).obj Y ≅ 𝟙_ A) := by
  refine ⟨fun u => ?_⟩
  have hb : (DrinfeldCenter.halfBraiding Y ((DrinfeldCenter.forget A).obj Y)).hom =
      (-1 : k) • 𝟙 _ := by
    rw [← DrinfeldCenter.forget_map_braiding_hom, hY, Functor.map_smul,
      CategoryTheory.Functor.map_id]
    rfl
  have h := DrinfeldCenter.halfBraiding_naturality Y u.hom
  rw [hb, ToricCenter.halfBraiding_unit_hom, Linear.smul_comp, Category.id_comp] at h
  have h' := congrArg (fun f => (u.inv ⊗ₘ u.inv) ≫ f ≫ (𝟙_ A ◁ u.hom) ≫ (λ_ (𝟙_ A)).hom) h
  simp only [Linear.smul_comp, Linear.comp_smul] at h'
  have hu : ((DrinfeldCenter.forget A).obj Y ◁ u.hom : _) = 𝟙 _ ⊗ₘ u.hom :=
    (id_tensorHom _ _).symm
  have e₁ : (u.inv ⊗ₘ u.inv) ≫ ((DrinfeldCenter.forget A).obj Y ◁ u.hom) = u.inv ▷ 𝟙_ A := by
    rw [hu, tensorHom_comp_tensorHom, Category.comp_id, u.inv_hom_id, tensorHom_id]
  have e₂ : (u.inv ⊗ₘ u.inv) ≫ (u.hom ▷ (DrinfeldCenter.forget A).obj Y) = 𝟙_ A ◁ u.inv := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, u.inv_hom_id, id_tensorHom]
  have hl : (u.inv ⊗ₘ u.inv) ≫ ((DrinfeldCenter.forget A).obj Y ◁ u.hom ≫
      (ρ_ ((DrinfeldCenter.forget A).obj Y)).hom ≫ (λ_ ((DrinfeldCenter.forget A).obj Y)).inv) ≫
      (𝟙_ A ◁ u.hom) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom := by
    simp only [Category.assoc]
    rw [reassoc_of% e₁, rightUnitor_naturality_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc,
      u.inv_hom_id, Category.comp_id, unitors_equal]
  have hr : (u.inv ⊗ₘ u.inv) ≫ (u.hom ▷ (DrinfeldCenter.forget A).obj Y) ≫
      (𝟙_ A ◁ u.hom) ≫ (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ A)).hom := by
    rw [reassoc_of% e₂, ← MonoidalCategory.whiskerLeft_comp_assoc, u.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [Category.assoc] at h' hl
  rw [hl, hr, neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← two_smul k] at h'
  have h0 : (λ_ (𝟙_ A)).hom = 0 := by
    rw [← inv_smul_smul₀ h2 (λ_ (𝟙_ A)).hom, h', smul_zero]
  exact hA (by rw [← (λ_ (𝟙_ A)).inv_hom_id, h0, comp_zero])

end Fermion

section Recognition

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- **Recognition of relative centres.**  Let `g` embed super vector spaces in the Müger centre
of a braided fusion category `Q`, and let `Φ` be a full and faithful braided linear functor from
`Q` to the Drinfeld centre of a fusion category `A` with `2 * FPdim Q = (FPdim A) ^ 2`.  Then `Q`
is, by `g`, a relative centre: it is the centralizer of the image of `g ⋙ Φ`. -/
theorem isRelativeCenter_of_fullyFaithful {A : Type (v + 1)} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion k Q]
    (g : (SuperVec k).1 ⥤ Q) [g.Braided] [g.Additive] [g.Linear k]
    (hg : g.essImage ≤ mugerCenter Q)
    (Φ : Q ⥤ DrinfeldCenter A) [Φ.Braided] [Φ.Additive] [Φ.Linear k] [Φ.Full] [Φ.Faithful]
    (hd : 2 * FPdimCat k Q = FPdimCat k A ^ 2) :
    IsSuperWittEquivalent.IsRelativeCenter k g := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : Simple (𝟙_ (DrinfeldCenter A)) := IsFusion.simple_unit k _
  have : Simple (𝟙_ A) := IsFusion.simple_unit k A
  have hZM : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A)
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  let s : (SuperVec k).1 ⥤ DrinfeldCenter A := g ⋙ Φ
  let ψ := SuperVec.fermionLine k
  -- the image of the odd line is a fermion
  obtain ⟨t⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit k
  have hψ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) := by
    rw [neg_smul, one_smul]
    exact VecG.braiding_single_sVec k
  have hY : (β_ (s.obj ψ) (s.obj ψ)).hom = (-1 : k) • 𝟙 (s.obj ψ ⊗ s.obj ψ) :=
    map_braiding_self_eq_smul s hψ
  have hinv : IsInvertible (s.obj ψ) :=
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2
      (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k
        (Functor.Monoidal.μIso s ψ ψ ≪≫ s.mapIso t ≪≫ (Functor.Monoidal.εIso s).symm))
  have hnt : ¬ mugerCenter (DrinfeldCenter A) (s.obj ψ) := fun hm => by
    obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hZM _ (hinv.simple k) hm
    exact (isEmpty_fermion_iso_unit k hinv hY two_ne_zero).false e
  -- `Q` is the centralizer of the image
  let K : ObjectProperty (DrinfeldCenter A) := IsSuperWittEquivalent.relativeCenter s
  have hK : IsFusion k (centralizer s.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (centralizer s.essImage)
  have hK' : IsFusion k K.FullSubcategory := hK
  have hmem : ∀ X, K (Φ.obj X) := by
    rintro X W ⟨V, ⟨e⟩⟩
    exact Centralize.of_iso_right e
      (Centralize.map Φ (((mugerCenter_iff Q).1 (hg _ (g.obj_mem_essImage V)) X).symm))
  let F : Q ⥤ K.FullSubcategory := K.lift Φ hmem
  let hFm : F.Monoidal := SubcategoryLift.monoidal _ Φ hmem
  let hFb : F.Braided :=
    { hFm with
      braided := fun X Y => ObjectProperty.hom_ext _ (Functor.Braided.braided (F := Φ) X Y) }
  have : F.Additive := SubcategoryLift.additive _ Φ _
  have : F.Linear k := SubcategoryLift.linear _ Φ _
  have : F.Full := ⟨fun {X Y} q => ⟨Φ.preimage q.hom, by ext; simp [F]⟩⟩
  have : F.Faithful := ⟨fun {X Y} q q' h => Φ.map_injective (congrArg (fun m => m.hom) h)⟩
  have : F.EssSurj := essSurj_of_FPdimCat_le k F (by
    have h := (FPdimCat_eq_two_mul_of_centralizes k hZM
      (Functor.Monoidal.μIso s ψ ψ ≪≫ s.mapIso t ≪≫ (Functor.Monoidal.εIso s).symm)
      (isEmpty_fermion_iso_unit k hinv hY two_ne_zero) (centralizer s.essImage)
      fun X _ => centralizer_essImage_iff_centralize_fermionLine s X).ge
    rw [DrinfeldCenter.FPdimCat_eq_sq k, ← hd] at h
    exact le_of_mul_le_mul_left h two_pos)
  have : F.IsEquivalence := { }
  -- the embedding is fully faithful below the centre
  have hA1 : 𝟙 (𝟙_ A) ≠ 0 := by
    have := IsFusion.simple_unit k A
    exact id_nonzero _
  let Fs := s ⋙ DrinfeldCenter.forget A
  have hsψ : Simple (Fs.obj ψ) :=
    simple_of_tensorIso_unit
      (Functor.Monoidal.μIso Fs ψ ψ ≪≫ Fs.mapIso t ≪≫ (Functor.Monoidal.εIso Fs).symm)
      (Functor.Monoidal.μIso Fs ψ ψ ≪≫ Fs.mapIso t ≪≫ (Functor.Monoidal.εIso Fs).symm)
  have : (s ⋙ DrinfeldCenter.forget A).Faithful := faithful_of_monoidal k _ hA1
  have : (s ⋙ DrinfeldCenter.forget A).Full :=
    full_of_forall_hom_unit_eq_zero k _ fun X hX f hf => by
      have hX' : Simple (C := VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))) X := hX
      obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple (k := k)
        (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) X
      obtain ⟨x, ⟨e⟩⟩ : ∃ x, Nonempty ((X : VecG k _) ≅ VecG.single k
          (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) x) :=
        ⟨_, ⟨(asIso (VecG.incl X i)).symm⟩⟩
      rcases (show ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 by decide) x
        with rfl | rfl
      · exact ⟨e ≪≫ VecG.nonempty_unit_iso_single.some.symm⟩
      · exfalso
        have hsX : Simple ((s ⋙ DrinfeldCenter.forget A).obj X) := by
          exact Simple.of_iso ((s ⋙ DrinfeldCenter.forget A).mapIso e)
        have := IsLocallyFinite.hasKernels k A
        have := isIso_of_hom_simple hf
        exact (DrinfeldCenter.isEmpty_forget_iso_unit_of_fermion k two_ne_zero hA1 hY).false
          ((s ⋙ DrinfeldCenter.forget A).mapIso e.symm ≪≫ asIso f)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, s, inferInstance, F, hFb, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩,
    Iso.refl _, ⟨?_, fun X Y => ?_⟩⟩
  · simp [s, F]
    rfl
  · simp [s, F]
    rfl

/-- In a relative centre the image of super vector spaces is the Müger centre: the centralizer
of the centralizer of the image in the Drinfeld centre is the image. -/
theorem IsSuperWittEquivalent.IsRelativeCenter.essImage_eq_mugerCenter {Z : Type u} [Category.{v} Z]
    [Preadditive Z] [Linear k Z] [MonoidalCategory Z] [BraidedCategory Z]
    {f : (SuperVec k).1 ⥤ Z} [f.Braided]
    (h : IsSuperWittEquivalent.IsRelativeCenter k f) : f.essImage = mugerCenter Z := by
  obtain ⟨A, _, _, _, _, _, _, s, _, F, _, hA, _, _, hsfull, hsfaith, ⟨_, hF⟩, α, _⟩ := h
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZM : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  let _ : RigidCategory (SuperVec k).1 := IsMultitensor.rigidCategory k _
  have : s.Faithful := Functor.Faithful.of_comp s (DrinfeldCenter.forget A)
  have : s.Full := Functor.Full.of_comp_faithful s (DrinfeldCenter.forget A)
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  have : IsIdempotentComplete (SuperVec k).1 := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := (SuperVec k).1)
    exact Idempotents.isIdempotentComplete_of_abelian _
  have := hasBinaryBiproducts_of_finite_biproducts (SuperVec k).1
  have hT : IsThickMonoidal s.essImage := isThickMonoidal_essImage s
  have : Simple (𝟙_ (DrinfeldCenter A)) := IsFusion.simple_unit k _
  ext X
  have hiso : f.essImage X ↔ s.essImage (F.obj X).obj := by
    constructor
    · rintro ⟨V, ⟨e⟩⟩
      exact ⟨V, ⟨α.symm.app V ≪≫ (F ⋙ (relativeCenter s).ι).mapIso e⟩⟩
    · rintro ⟨V, ⟨e⟩⟩
      exact ⟨V, ⟨(F ⋙ (relativeCenter s).ι).preimageIso (α.app V ≪≫ e)⟩⟩
  rw [hiso, mugerCenter_iff]
  constructor
  · rintro hX Y
    exact (centralize_map_iff (F ⋙ (relativeCenter s).ι)).1
      ((F.obj Y).property _ hX).symm
  · intro hX
    rw [← centralizer_centralizer_eq_of_mugerCenter_simple_iso_unit k
      ((hasTrivialMugerCenter_iff_forall_simple k).1 hZM) s.essImage]
    intro W hW
    obtain ⟨Y, ⟨e⟩⟩ : F.essImage ⟨W, hW⟩ :=
      Functor.EssSurj.mem_essImage (F := F) ⟨W, hW⟩
    exact Centralize.of_iso_right ((relativeCenter s).ι.mapIso e)
      (Centralize.map (F ⋙ (relativeCenter s).ι) (hX Y))

/-- **A relative centre inside a Drinfeld centre.**  A relative centre `Z` embeds by a full and
faithful braided functor in the centre of a fusion category `A` with
`2 * FPdim Z = (FPdim A) ^ 2`, and its image centralizes that of the odd line, a fermion of
order two. -/
theorem IsSuperWittEquivalent.IsRelativeCenter.exists_centerEmbedding {Z : Type u} [Category.{v} Z]
    [Preadditive Z] [Linear k Z] [MonoidalCategory Z] [BraidedCategory Z] [IsFusion k Z]
    {f : (SuperVec k).1 ⥤ Z} [f.Braided]
    (h : IsSuperWittEquivalent.IsRelativeCenter k f) :
    ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (_ : IsFusion k A) (ι : Z ⥤ DrinfeldCenter A) (_ : ι.Braided),
      ι.Additive ∧ ι.Linear k ∧ ι.Full ∧ ι.Faithful ∧
      (∀ X, Centralize (ι.obj X) (ι.obj (f.obj (SuperVec.fermionLine k)))) ∧
      IsInvertible (ι.obj (f.obj (SuperVec.fermionLine k))) ∧
      (β_ (ι.obj (f.obj (SuperVec.fermionLine k))) (ι.obj (f.obj (SuperVec.fermionLine k)))).hom =
        (-1 : k) • 𝟙 _ ∧
      Nonempty (ι.obj (f.obj (SuperVec.fermionLine k)) ⊗
        ι.obj (f.obj (SuperVec.fermionLine k)) ≅ 𝟙_ (DrinfeldCenter A)) ∧
      2 * FPdimCat k Z = FPdimCat k A ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, s, _, F, _, hA, _, _, _, _, ⟨hFt, hFe⟩, α, _⟩ := h
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : Simple (𝟙_ (DrinfeldCenter A)) := IsFusion.simple_unit k _
  have hZM : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter A)
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  let ψ := SuperVec.fermionLine k
  obtain ⟨t⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit k
  let e : s.obj ψ ⊗ s.obj ψ ≅ 𝟙_ (DrinfeldCenter A) :=
    Functor.Monoidal.μIso s ψ ψ ≪≫ s.mapIso t ≪≫ (Functor.Monoidal.εIso s).symm
  have hinv : IsInvertible (s.obj ψ) :=
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).2
      (GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k e)
  have hψ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ) := by
    rw [neg_smul, one_smul]
    exact VecG.braiding_single_sVec k
  have hY : (β_ (s.obj ψ) (s.obj ψ)).hom = (-1 : k) • 𝟙 (s.obj ψ ⊗ s.obj ψ) :=
    map_braiding_self_eq_smul s hψ
  have hnt : ¬ mugerCenter (DrinfeldCenter A) (s.obj ψ) := fun hm => by
    obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hZM _ (hinv.simple k) hm
    exact (isEmpty_fermion_iso_unit k hinv hY two_ne_zero).false e
  have hK : IsFusion k (centralizer s.essImage).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (centralizer s.essImage)
  have hK' : IsFusion k (relativeCenter s).FullSubcategory := hK
  have hdK : 2 * FPdimCat k (relativeCenter s).FullSubcategory =
      FPdimCat k (DrinfeldCenter A) :=
    (FPdimCat_eq_two_mul_of_centralizes k hZM e (isEmpty_fermion_iso_unit k hinv hY two_ne_zero)
      (centralizer s.essImage) fun X _ => centralizer_essImage_iff_centralize_fermionLine s X).symm
  have hFd : FPdimCat k Z = FPdimCat k (relativeCenter s).FullSubcategory :=
    FPdimCat_eq_of_isTensorEquivalent k
      (IsBraidedEquivalent.isTensorEquivalent ⟨F, inferInstance, hFt, hFe⟩)
  have := hFt.additive
  have := hFt.linear
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hA, F ⋙ (relativeCenter s).ι, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun X => ?_, ?_, ?_, ⟨?_⟩, ?_⟩
  · exact Centralize.of_iso_right (α.app ψ).symm
      ((F.obj X).property _ (s.obj_mem_essImage ψ))
  · exact hinv.of_iso (α.app ψ).symm
  · exact braiding_self_eq_smul_of_iso (α.app ψ).symm hY
  · exact tensorIso (α.app ψ) (α.app ψ) ≪≫ e
  · rw [hFd, hdK, DrinfeldCenter.FPdimCat_eq_sq]

end Recognition

end TensorCat
