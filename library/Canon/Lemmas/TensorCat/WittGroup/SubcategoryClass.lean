/-
The super Witt classes of the fusion subcategories that contain super vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerGeneration
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup

/-!
# The super Witt classes of the fusion subcategories over super vector spaces

Let `e : sVec ⥤ D` embed super vector spaces onto the Müger centre of a braided fusion category.
A fusion subcategory `M` of `D` that contains the image of `e` and meets its centralizer only in
it is a category over `sVec`, and has a class.

* `TensorCat.SuperSubcategory.subClass`: this class (`1` for other classes of objects);
* `TensorCat.SuperSubcategory.subClass_eq_mul`: if `K ≤ M` are two of them, and `M ⊓ K'` is one,
  then the class of `M` is the product of those of `K` and of `M ⊓ K'`, as these two subcategories
  generate `M` and exhibit it as their tensor product over `sVec`;
* `TensorCat.SuperSubcategory.subClass_top`, `subClass_mugerCenter`: the classes of `D` and of
  super vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

noncomputable section

namespace TensorCat

namespace SuperSubcategory

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

/-- The subcategory `M` contains the image of `e` and meets its centralizer only there. -/
structure IsSuperSubcategory (M : ObjectProperty D) : Prop where
  isThickMonoidal : IsThickMonoidal M
  le : e.essImage ≤ M
  inf_centralizer_le : M ⊓ centralizer M ≤ e.essImage

variable {e} {K M : ObjectProperty D}

omit [IsAlgClosed k] [CharZero k] [IsFusion k D] in
/-- An object of a full braided subcategory is transparent there exactly when it centralizes the
subcategory. -/
theorem mugerCenter_fullSubcategory_iff [IsThickMonoidal M] (X : M.FullSubcategory) :
    mugerCenter M.FullSubcategory X ↔ centralizer M X.obj := by
  rw [mugerCenter_iff]
  exact ⟨fun h Y hY => Centralize.map M.ι (h ⟨Y, hY⟩),
    fun h Y => Centralize.of_map M.ι (h Y.obj Y.property)⟩

/-- A subcategory over super vector spaces, in the bundled form. -/
def obj (he : e.essImage = mugerCenter D) (hM : IsSuperSubcategory e M) :
    SuperBraidedFusionCat.{v, v} k :=
  have : IsThickMonoidal M := hM.isThickMonoidal
  have hi : ∀ X, M (e.obj X) := fun X => hM.le _ (e.obj_mem_essImage X)
  let : (M.lift e hi).Monoidal := SubcategoryLift.monoidal M e hi
  let : (M.lift e hi).Braided :=
    { braided := fun X Y => ObjectProperty.hom_ext _ (Functor.LaxBraided.braided (F := e) X Y) }
  ⟨M.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    M.lift e hi, inferInstance, IsThickMonoidal.isFusion_fullSubcategory k M,
    SubcategoryLift.additive M e hi, SubcategoryLift.linear M e hi,
    ⟨fun f => ⟨e.preimage f.hom, ObjectProperty.hom_ext _ (e.map_preimage f.hom)⟩⟩,
    ⟨fun h => e.map_injective (congrArg M.ι.map h)⟩, by
      ext X
      rw [mugerCenter_fullSubcategory_iff]
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨V, ⟨i⟩⟩ Y -
        exact ((mugerCenter_iff D).1 (he ▸ e.obj_mem_essImage V) Y).of_iso_left (M.ι.mapIso i)
      · obtain ⟨V, ⟨i⟩⟩ := hM.inf_centralizer_le _ ⟨X.property, h⟩
        exact ⟨V, ⟨M.isoMk i⟩⟩⟩

open scoped Classical in
/-- The class of a subcategory over super vector spaces, and `1` for other classes of objects. -/
def subClass (he : e.essImage = mugerCenter D) (M : ObjectProperty D) :
    SuperWittGroup.{v, v} k :=
  if hM : IsSuperSubcategory e M then PresentedGroup.of (obj he hM) else 1

/-- On a subcategory over super vector spaces the class is the presented generator. -/
theorem subClass_eq (he : e.essImage = mugerCenter D) (hM : IsSuperSubcategory e M) :
    subClass he M = PresentedGroup.of (obj he hM) :=
  dif_pos hM

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- Braided equivalent categories over super vector spaces have the same class. -/
theorem _root_.TensorCat.SuperBraidedFusionCat.of_eq_of_isBraidedEquivalent
    {A B : SuperBraidedFusionCat.{v, v} k} (h : IsBraidedEquivalent k A.Obj B.Obj) :
    (PresentedGroup.of A : SuperWittGroup.{v, v} k) = PresentedGroup.of B := by
  rw [SuperBraidedFusionCat.of_eq_of_iff, ← SuperBraidedFusionCat.superClass_eq_iff]
  exact SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent h

omit [IsAlgClosed k] [CharZero k] [BraidedCategory D] [IsFusion k D] in
/-- The inclusion of a fusion subcategory in another one is linear. -/
theorem additive_and_linear_ιOfLE [IsThickMonoidal K] [IsThickMonoidal M] (h : K ≤ M) :
    (ObjectProperty.ιOfLE h).Additive ∧ (ObjectProperty.ιOfLE h).Linear k := by
  have : (ObjectProperty.ιOfLE h).Additive := ⟨fun {_ _ _ _} => rfl⟩
  exact ⟨this, ⟨fun {_ _} _ _ => rfl⟩⟩

/-- **Splitting.**  If `K ≤ M` and `M ⊓ K'` are subcategories over super vector spaces, the class
of `M` is the product of those of `K` and `M ⊓ K'`. -/
theorem subClass_eq_mul (he : e.essImage = mugerCenter D) (hM : IsSuperSubcategory e M)
    (hK : IsSuperSubcategory e K) (hKM : K ≤ M)
    (hL : IsSuperSubcategory e (M ⊓ centralizer K)) :
    subClass he M = subClass he K * subClass he (M ⊓ centralizer K) := by
  have := hM.isThickMonoidal
  have := hK.isThickMonoidal
  have := hL.isThickMonoidal
  have hLM : M ⊓ centralizer K ≤ M := inf_le_left
  rw [subClass_eq he hM, subClass_eq he hK, subClass_eq he hL]
  obtain ⟨P, hP⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct (obj he hK) (obj he hL)
  rw [← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct hP]
  refine SuperBraidedFusionCat.of_eq_of_isBraidedEquivalent ?_
  have := IsThickMonoidal.isFusion_fullSubcategory k M
  have := IsThickMonoidal.isFusion_fullSubcategory k K
  have := IsThickMonoidal.isFusion_fullSubcategory k (M ⊓ centralizer K)
  obtain ⟨_, _⟩ := additive_and_linear_ιOfLE (k := k) hKM
  obtain ⟨_, _⟩ := additive_and_linear_ιOfLE (k := k) hLM
  let G : (obj he hK).Obj ⥤ M.FullSubcategory := ObjectProperty.ιOfLE hKM
  let G' : (obj he hL).Obj ⥤ M.FullSubcategory := ObjectProperty.ιOfLE hLM
  let _ : G.Braided := (inferInstance : (ObjectProperty.ιOfLE hKM).Braided)
  let _ : G'.Braided := (inferInstance : (ObjectProperty.ιOfLE hLM).Braided)
  have : G.Additive := (inferInstance : (ObjectProperty.ιOfLE hKM).Additive)
  have : G'.Additive := (inferInstance : (ObjectProperty.ιOfLE hLM).Additive)
  have : G.Linear k := (inferInstance : (ObjectProperty.ιOfLE hKM).Linear k)
  have : G'.Linear k := (inferInstance : (ObjectProperty.ιOfLE hLM).Linear k)
  have : G.Full := (inferInstance : (ObjectProperty.ιOfLE hKM).Full)
  have : G'.Full := (inferInstance : (ObjectProperty.ιOfLE hLM).Full)
  have : G.Faithful := (inferInstance : (ObjectProperty.ιOfLE hKM).Faithful)
  have : G'.Faithful := (inferInstance : (ObjectProperty.ιOfLE hLM).Faithful)
  obtain ⟨F, _, _, _, _, _, F', _, _, _, _, _, Ψ, _, _, _, _, _, -, -, -, hF, hF'⟩ :=
    hP.exists_lift_of_pair k G G' (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter _)
      (fun a a' => Centralize.of_map M.ι (a'.property.2 a.obj a.property).symm) (Iso.refl _)
  have : Ψ.EssSurj := by
    refine essSurj_of_forall_essImage_out k Ψ fun a => ?_
    have := IsLocallyFinite.hasFiniteBiproducts k P.Obj
    have : IsIdempotentComplete P.Obj := by
      obtain ⟨_, -⟩ := (inferInstance : IsFusion k P.Obj).abelian
      infer_instance
    have := hasBinaryBiproducts_of_finite_biproducts P.Obj
    have : IsThickMonoidal Ψ.essImage := isThickMonoidal_essImage Ψ
    have : Simple a.out.obj :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k M a.out).1 inferInstance
    obtain ⟨x, y, f, _, _, hx, hy, hf⟩ :=
      exists_hom_tensor_ne_zero_of_centralizer k K a.out.obj fun X hX hX' =>
        ((mugerCenter_iff D).1 (he ▸ hK.inf_centralizer_le X ⟨hX, hX'⟩) a.out.obj).symm
    obtain ⟨hr⟩ := IsMultitensor.rigid (k := k) (C := D)
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
    -- the second factor lies in `M`
    have hyM : M y := by
      let g₀ : y ⟶ (ᘁx : D) ⊗ a.out.obj :=
        tensorLeftHomEquiv y (ᘁx : D) x a.out.obj f
      have hg₀ : g₀ ≠ 0 := fun h0 => hf (by
        rw [← (tensorLeftHomEquiv y (ᘁx : D) x a.out.obj).symm_apply_apply f]
        change (tensorLeftHomEquiv y (ᘁx : D) x a.out.obj).symm g₀ = 0
        rw [h0]
        simp [tensorLeftHomEquiv])
      obtain ⟨r⟩ := nonempty_retract_of_hom_ne_zero k g₀ hg₀
      exact M.prop_of_retract r (M.prop_tensor (IsThickMonoidal.prop_leftDual k M (hKM _ hx))
        a.out.property)
    let A : (obj he hK).Obj := ⟨x, hx⟩
    let B : (obj he hL).Obj := ⟨y, hyM, hy⟩
    let f' : G.obj A ⊗ G'.obj B ⟶ a.out := ObjectProperty.homMk f
    obtain ⟨r⟩ := nonempty_retract_of_hom_to_simple_ne_zero k f'
      fun h0 => hf (congrArg InducedCategory.Hom.hom h0)
    exact Ψ.essImage.prop_of_retract r
      ⟨F.obj A ⊗ F'.obj B, ⟨(Functor.Monoidal.μIso Ψ _ _).symm ≪≫
        ((hF A).some ⊗ᵢ (hF' B).some)⟩⟩
  have : Ψ.IsEquivalence := { }
  have h : IsBraidedEquivalent k P.Obj M.FullSubcategory :=
    ⟨Ψ, inferInstance, IsTensorFunctor.of_isEquivalence Ψ, inferInstance⟩
  exact h.symm

omit [IsAlgClosed k] [CharZero k] [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful] in
/-- The image of super vector spaces is a subcategory over super vector spaces. -/
theorem isSuperSubcategory_mugerCenter (he : e.essImage = mugerCenter D) :
    IsSuperSubcategory e (mugerCenter D) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  exact ⟨inferInstance, he.le, inf_le_left.trans he.ge⟩

omit [IsAlgClosed k] [CharZero k] [Linear k D] [IsFusion k D] [e.Braided] [e.Additive] [e.Linear k]
  [e.Full] [e.Faithful] in
/-- The whole category is a subcategory over super vector spaces. -/
theorem isSuperSubcategory_top (he : e.essImage = mugerCenter D) :
    IsSuperSubcategory e ⊤ :=
  ⟨inferInstance, le_top, inf_le_right.trans he.ge⟩

/-- The class of super vector spaces is trivial. -/
theorem subClass_mugerCenter (he : e.essImage = mugerCenter D) :
    subClass he (mugerCenter D) = 1 := by
  have hs := isSuperSubcategory_mugerCenter he
  have heq : mugerCenter D ⊓ centralizer (mugerCenter D) = mugerCenter D := by
    rw [centralizer_mugerCenter, inf_top_eq]
  have h := subClass_eq_mul he hs hs le_rfl (by rw [heq]; exact hs)
  rw [heq] at h
  exact mul_eq_left.1 h.symm

/-- The class of the whole category. -/
theorem subClass_top (he : e.essImage = mugerCenter D) :
    subClass he ⊤ = superWittClass k e he := by
  rw [subClass_eq he (isSuperSubcategory_top he)]
  refine SuperBraidedFusionCat.of_eq_of_isBraidedEquivalent ?_
  have := IsThickMonoidal.isFusion_fullSubcategory k (⊤ : ObjectProperty D)
  have hE : (ObjectProperty.ι (⊤ : ObjectProperty D)).IsEquivalence :=
    { essSurj := ⟨fun X => ⟨⟨X, trivial⟩, ⟨Iso.refl _⟩⟩⟩ }
  have : (ObjectProperty.ι (⊤ : ObjectProperty D)).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : (ObjectProperty.ι (⊤ : ObjectProperty D)).Linear k := ⟨fun {_ _} _ _ => rfl⟩
  have h : IsBraidedEquivalent k (⊤ : ObjectProperty D).FullSubcategory D :=
    ⟨(ObjectProperty.ι (⊤ : ObjectProperty D)), inferInstance,
      IsTensorFunctor.of_isEquivalence _, hE⟩
  exact h

end SuperSubcategory

end TensorCat

end
