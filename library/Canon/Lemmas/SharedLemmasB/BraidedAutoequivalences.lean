import Canon.TensorCat.Picard.AutoequivalenceGroup

/-!
# Braided autoequivalences among the tensor autoequivalences

The group of braided autoequivalences of a linear braided category is the subgroup of its group of
tensor autoequivalences that consists of the classes of braided functors.
-/

universe v u w

open CategoryTheory MonoidalCategory LaxMonoidalFunctor FurtherTheory

namespace SharedLemmasB.BraidedAutoequivalences

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The tensor functor that a braided autoequivalence is. -/
def linearFunctor (F : BraidedAutGroupoid k C) : (isStrong C ⊓ isLinear k C).FullSubcategory :=
  ⟨F.of.obj, F.of.property.1, F.of.property.2.1⟩

/-- Two braided autoequivalences are isomorphic when they are so as tensor functors. -/
theorem nonempty_iso_iff (F G : BraidedAutGroupoid k C) :
    Nonempty (F ≅ G) ↔ Nonempty (linearFunctor F ≅ linearFunctor G) :=
  ⟨fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso e.hom.iso)⟩,
    fun ⟨e⟩ => ⟨Core.isoMk (ObjectProperty.isoMk _
      ((isStrong C ⊓ isLinear k C).ι.mapIso e))⟩⟩

/-- **The group of braided autoequivalences, in the group of tensor autoequivalences.** -/
noncomputable def toLinearTensorAut : BraidedAutGroup k C →* LinearTensorAut k C :=
  MonoidHom.toHomUnits
    { toFun := Quotient.lift (fun F => toSkeleton (linearFunctor F)) fun F G h =>
        toSkeleton_eq_toSkeleton_iff.2 ((nonempty_iso_iff F G).1 h)
      map_one' := (congrArg _ (Skeleton.one_eq (C := BraidedAutGroupoid k C))).trans
        (Skeleton.one_eq (C := (isStrong C ⊓ isLinear k C).FullSubcategory)).symm
      map_mul' := by
        rintro ⟨F⟩ ⟨G⟩
        exact (congrArg _ (Skeleton.toSkeleton_tensorObj F G).symm).trans
          (Skeleton.toSkeleton_tensorObj (linearFunctor F) (linearFunctor G)) }

/-- It takes the class of a functor to its class. -/
theorem toLinearTensorAut_toSkeleton (F : BraidedAutGroupoid k C) :
    (toLinearTensorAut (toSkeleton F : BraidedAutGroup k C)).val = toSkeleton (linearFunctor F) :=
  rfl

/-- No element is lost. -/
theorem injective_toLinearTensorAut :
    Function.Injective (toLinearTensorAut : BraidedAutGroup k C →* LinearTensorAut k C) := by
  rintro ⟨F⟩ ⟨G⟩ h
  exact toSkeleton_eq_toSkeleton_iff.2 ((nonempty_iso_iff F G).2
    (toSkeleton_eq_toSkeleton_iff.1 (congrArg Units.val h)))

omit [BraidedCategory C] in
/-- A tensor functor whose class is invertible is an equivalence of categories. -/
theorem isEquivalence_of_isUnit {F : (isStrong C ⊓ isLinear k C).FullSubcategory}
    (h : IsUnit (toSkeleton F)) : F.obj.toFunctor.IsEquivalence := by
  have key {A B : (isStrong C ⊓ isLinear k C).FullSubcategory} (e : A ≅ B) :
      A.obj.toFunctor ≅ B.obj.toFunctor :=
    let e' := (isStrong C ⊓ isLinear k C).ι.mapIso e
    ⟨e'.hom.hom, e'.inv.hom, congrArg (fun t => t.hom) e'.hom_inv_id,
      congrArg (fun t => t.hom) e'.inv_hom_id⟩
  obtain ⟨x, hx⟩ := h
  let G := (fromSkeleton _).obj x⁻¹.val
  have hG : toSkeleton G = x⁻¹.val := toSkeleton_fromSkeleton_obj _
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 (((Skeleton.toSkeleton_tensorObj F G).trans
    (congr($hx.symm * $hG))).trans (x.val_inv.trans Skeleton.one_eq))
  obtain ⟨e'⟩ := toSkeleton_eq_toSkeleton_iff.1 (((Skeleton.toSkeleton_tensorObj G F).trans
    (congr($hG * $hx.symm))).trans (x.inv_val.trans Skeleton.one_eq))
  exact (CategoryTheory.Equivalence.mk F.obj.toFunctor G.obj.toFunctor (key e').symm
    (key e)).isEquivalence_functor

/-- **The elements of the subgroup are the classes of braided functors.** -/
theorem mem_range_toLinearTensorAut_iff (x : LinearTensorAut k C) :
    x ∈ (toLinearTensorAut (k := k) (C := C)).range ↔
      ∃ F : (isStrong C ⊓ isLinear k C).FullSubcategory,
        toSkeleton F = x.val ∧ isBraidedEndo C F.obj := by
  constructor
  · rintro ⟨⟨F⟩, rfl⟩
    exact ⟨linearFunctor F, rfl, F.of.property.2.2.2⟩
  · rintro ⟨F, hF, hβ⟩
    exact ⟨toSkeleton (⟨⟨F.obj, F.property.1, F.property.2,
      isEquivalence_of_isUnit (hF ▸ x.isUnit), hβ⟩⟩ : BraidedAutGroupoid k C), Units.ext hF⟩

end SharedLemmasB.BraidedAutoequivalences
