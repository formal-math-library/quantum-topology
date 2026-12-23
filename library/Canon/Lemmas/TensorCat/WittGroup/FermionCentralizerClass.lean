/-
The superization of a category with a fermion and the centralizer of the fermion.
-/
import Canon.Lemmas.TensorCat.WittGroup.RelativeCentreProducts
import Canon.Lemmas.TensorCat.WittGroup.SuperKernel

/-!
# The super Witt class of a category with a fermion

Let `C` be a non-degenerate braided fusion category and `t : D ⥤ C` a fully faithful braided
functor from a category over super vector spaces of half its dimension, so that `D` is the
centralizer of a fermion.  In the centre `Z(C) = C ⊠ C^rev` the centralizer of the fermion of
`C^rev` is `C ⊠ D^rev`, a relative centre, so `C ⊠ sVec` has the super Witt class of `D`.

* `TensorCat.of_superization_eq_of_fermion_centralizer`: the two classes agree;
* `TensorCat.sq_of_superization_eq_one_of_isBraidedEquivalent_reverse`: if `D` is braided
  equivalent to its reverse, the square of this class is neutral.
-/

open CategoryTheory MonoidalCategory TensorCat.IsSuperWittEquivalent

universe v

noncomputable section

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- The class of the reverse of a category over super vector spaces is the inverse class. -/
theorem of_reverse_eq_inv (D : SuperBraidedFusionCat.{v, v} k) :
    (PresentedGroup.of D.reverse : SuperWittGroup.{v, v} k) = (PresentedGroup.of D)⁻¹ := by
  obtain ⟨Q, hQ⟩ := SuperBraidedFusionCat.exists_isSuperTensorProduct D D.reverse
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct hQ]
  exact SuperBraidedFusionCat.of_eq_one
    (SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hQ)

/-- **The superization of a category with a fermion has the class of the centralizer of the
fermion.** -/
theorem of_superization_eq_of_fermion_centralizer (C : NondegenerateBraidedFusionCat.{v, v} k)
    (P D : SuperBraidedFusionCat.{v, v} k) (hP : IsSuperization k C.Obj P.emb)
    (t : D.Obj ⥤ C.Obj) [t.Braided] [t.Additive] [t.Linear k] [t.Full] [t.Faithful]
    (hd : FPdimCat k C.Obj = 2 * FPdimCat k D.Obj) :
    (PresentedGroup.of P : SuperWittGroup.{v, v} k) = PresentedGroup.of D := by
  have hC := NondegenerateBraidedFusionCat.hasTrivialMugerCenter_obj C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.Obj)
  let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory k C.Obj
  have hZ : IsFusion k (DrinfeldCenter C.Obj) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter C.Obj)
  let _ : RigidCategory (DrinfeldCenter C.Obj) := IsMultitensor.rigidCategory k _
  have hZM : HasTrivialMugerCenter (DrinfeldCenter C.Obj) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  let i : C.Obj ⥤ DrinfeldCenter C.Obj := DrinfeldCenter.ofBraided C.Obj
  let j₀ : RevBraided C.Obj ⥤ DrinfeldCenter C.Obj := DrinfeldCenter.ofReverseBraided C.Obj
  let _ : j₀.Braided := (DrinfeldCenter.ofReverseBraidedBundle C.Obj).2
  have : i.Additive := DrinfeldCenter.additive_ofBraided (C := C.Obj)
  have : i.Linear k := DrinfeldCenter.linear_ofBraided (C := C.Obj) k
  have : j₀.Additive := DrinfeldCenter.additive_ofReverseBraided (C := C.Obj)
  have : j₀.Linear k := DrinfeldCenter.linear_ofReverseBraided (C := C.Obj) k
  have hij : ∀ X Y, Centralize (i.obj X) (j₀.obj Y) :=
    DrinfeldCenter.centralize_ofBraided_ofReverseBraided (C := C.Obj)
  have hC' : HasTrivialMugerCenter (RevBraided C.Obj) :=
    RevBraided.hasTrivialMugerCenter_iff.2 hC
  have h1Z : Simple (𝟙_ (DrinfeldCenter C.Obj)) := IsFusion.simple_unit k _
  have hsc := (IsTensor.unit_end (k := k) (C := DrinfeldCenter C.Obj)).2
  have hj₀f : j₀.Faithful := faithful_of_monoidal k j₀ (id_nonzero _)
  have hj₀ : j₀.Full := full_of_hasTrivialMugerCenter k j₀ hC' hsc
  let t' : RevBraided D.Obj ⥤ RevBraided C.Obj := RevBraided.map t
  have : t'.Full := inferInstanceAs t.Full
  have : t'.Faithful := inferInstanceAs t.Faithful
  let j : RevBraided D.Obj ⥤ DrinfeldCenter C.Obj := t' ⋙ j₀
  let eR : (SuperVec k).1 ⥤ RevBraided D.Obj := D.reverse.emb
  let _ : eR.Braided := D.reverse.embBraided
  have : eR.Additive := D.reverse.embAdditive
  have : eR.Linear k := D.reverse.embLinear
  have : eR.Full := D.reverse.embFull
  have : eR.Faithful := D.reverse.embFaithful
  have heR : eR.essImage = mugerCenter (RevBraided D.Obj) := D.reverse.2.2.2.2.2.2.2.2.2.2.2.2.2
  let s : (SuperVec k).1 ⥤ DrinfeldCenter C.Obj := eR ⋙ j
  let ψ := SuperVec.fermionLine k
  have hψ : IsEmpty (s.obj ψ ≅ 𝟙_ (DrinfeldCenter C.Obj)) := ⟨fun e => id_nonzero
    (𝟙_ (DrinfeldCenter C.Obj)) (by
      rw [← e.inv_hom_id, SuperVec.hom_unit_map_fermionLine_eq_zero k s e.inv,
        Limits.zero_comp])⟩
  obtain ⟨tψ⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k s
  let K : ObjectProperty (DrinfeldCenter C.Obj) := centralizer s.essImage
  have hK : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hhalf : FPdimCat k (DrinfeldCenter C.Obj) = 2 * FPdimCat k K.FullSubcategory :=
    FPdimCat_eq_two_mul_of_centralizes k hZM tψ hψ K
      fun X _ => centralizer_essImage_iff_centralize_fermionLine s X
  rw [DrinfeldCenter.FPdimCat_eq_sq k, hd] at hhalf
  have hdK : FPdimCat k K.FullSubcategory =
      FPdimCat k C.Obj * FPdimCat k (RevBraided D.Obj) := by
    change _ = FPdimCat k C.Obj * FPdimCat k D.Obj
    rw [hd]
    linarith
  -- the two functors to the centralizer
  have hiK : ∀ X, K (i.obj X) := by
    rintro X W ⟨V, ⟨e⟩⟩
    exact Centralize.of_iso_right e (hij X (t'.obj (eR.obj V)))
  have hjK : ∀ Y, K (j.obj Y) := by
    rintro Y W ⟨V, ⟨e⟩⟩
    exact Centralize.of_iso_right e (Centralize.map j
      (((mugerCenter_iff _).1 (heR.le _ (eR.obj_mem_essImage V)) Y).symm))
  let iK : C.Obj ⥤ K.FullSubcategory := K.lift i hiK
  let jK : RevBraided D.Obj ⥤ K.FullSubcategory := K.lift j hjK
  let _ : iK.Braided :=
    { SubcategoryLift.monoidal _ i hiK with
      braided := fun X Y => ObjectProperty.hom_ext _ (Functor.Braided.braided (F := i) X Y) }
  let _ : jK.Braided :=
    { SubcategoryLift.monoidal _ j hjK with
      braided := fun X Y => ObjectProperty.hom_ext _ (Functor.Braided.braided (F := j) X Y) }
  have : iK.Additive := SubcategoryLift.additive _ i _
  have : iK.Linear k := SubcategoryLift.linear _ i _
  have : jK.Additive := SubcategoryLift.additive _ j _
  have : jK.Linear k := SubcategoryLift.linear _ j _
  have : jK.Full := ⟨fun {X Y} f => ⟨j.preimage f.hom, by ext; simp [jK]⟩⟩
  have : jK.Faithful := ⟨fun {X Y} f g h => j.map_injective (congrArg (fun m => m.hom) h)⟩
  obtain ⟨hT, hTb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul_of_fullyFaithful k iK jK hC
    (fun X Y => Centralize.of_map K.ι (hij X (t'.obj Y))) hdK
  -- the relative centre
  let g : (SuperVec k).1 ⥤ K.FullSubcategory := eR ⋙ jK
  have hg : g.essImage ≤ mugerCenter K.FullSubcategory := by
    rintro Z ⟨V, ⟨e⟩⟩
    refine centralizer_of_iso e ((mugerCenter_iff _).2 fun W => ?_)
    exact Centralize.of_map K.ι (W.property _ (s.obj_mem_essImage V)).symm
  have hrel : IsRelativeCenter k g := isRelativeCenter_of_fullyFaithful k g hg K.ι (by
    rw [hdK]; change 2 * (FPdimCat k C.Obj * FPdimCat k D.Obj) = _; rw [hd]; ring)
  let W : SuperBraidedFusionCat.{v, v} k :=
    ⟨K.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, g, inferInstance, hK, inferInstance, inferInstance, inferInstance,
      inferInstance, hrel.essImage_eq_mugerCenter⟩
  obtain ⟨T, _, hT', hb', he⟩ := hP
  have hprod : IsSuperTensorProduct k P.emb D.reverse.emb W.Obj :=
    isSuperTensorProduct_of_isDeligneProduct k P.emb eR hC hT' hb' he heR.le hT hTb
  have h := SuperBraidedFusionCat.of_eq_mul_of_isSuperTensorProduct (P := W) hprod
  rwa [SuperBraidedFusionCat.of_eq_one (C := W) hrel, of_reverse_eq_inv, eq_comm,
    mul_inv_eq_one] at h

/-- **A self-reverse centralizer of a fermion gives a class of square one.** -/
theorem sq_of_superization_eq_one_of_isBraidedEquivalent_reverse
    (C : NondegenerateBraidedFusionCat.{v, v} k) (P D : SuperBraidedFusionCat.{v, v} k)
    (hP : IsSuperization k C.Obj P.emb)
    (t : D.Obj ⥤ C.Obj) [t.Braided] [t.Additive] [t.Linear k] [t.Full] [t.Faithful]
    (hd : FPdimCat k C.Obj = 2 * FPdimCat k D.Obj)
    (hrev : IsBraidedEquivalent k D.Obj (RevBraided D.Obj)) :
    (PresentedGroup.of P : SuperWittGroup.{v, v} k) ^ 2 = 1 := by
  rw [of_superization_eq_of_fermion_centralizer C P D hP t hd, sq]
  nth_rw 2 [show (PresentedGroup.of D : SuperWittGroup.{v, v} k) = PresentedGroup.of D.reverse from
    (SuperBraidedFusionCat.of_eq_of_iff.2 (SuperBraidedFusionCat.superClass_eq_iff.1
      (SuperBraidedFusionCat.superClass_eq_of_isBraidedEquivalent hrev)))]
  rw [of_reverse_eq_inv, mul_inv_cancel]

end TensorCat
