import Canon.Other.Proofs.Category.Ribbon.Equivalence
import Canon.Other.Proofs.Category.TensorEquivalence
import Canon.Other.Proofs.Lemmas.Category.Braided.Equivalence

/-!
# Properties of equivalences of linear monoidal categories

Tensor equivalence, braided tensor equivalence and ribbon tensor equivalence are reflexive,
symmetric and transitive, and each of them implies the previous one.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace Canon

open CategoryTheory MonoidalCategory

variable {k : Type w} [Semiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

variable (k C) in
theorem TensorEquivalent.refl : TensorEquivalent k C C :=
  ⟨𝟭 C, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem tensorEquivalent_symm_aux (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] : TensorEquivalent k D C :=
  ⟨e.inverse, e.inverseMonoidal, inferInstance, inferInstance, inferInstance⟩

theorem TensorEquivalent.symm (h : TensorEquivalent k C D) : TensorEquivalent k D C := by
  obtain ⟨F, hm, ha, hl, he⟩ := h
  exact @tensorEquivalent_symm_aux k _ C _ _ _ _ D _ _ _ _ F.asEquivalence hm ha hl

theorem TensorEquivalent.trans (h : TensorEquivalent k C D) (h' : TensorEquivalent k D E) :
    TensorEquivalent k C E := by
  obtain ⟨F, _, _, _, _⟩ := h
  obtain ⟨G, _, _, _, _⟩ := h'
  exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance⟩

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

variable (k C) in
theorem BraidedTensorEquivalent.refl : BraidedTensorEquivalent k C C :=
  ⟨𝟭 C, inferInstance, inferInstance, inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private theorem braidedTensorEquivalent_symm_aux (e : C ≌ D) [e.functor.Braided]
    [e.functor.Additive] [e.functor.Linear k] : BraidedTensorEquivalent k D C := by
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  exact ⟨e.inverse, inverseBraided e, inferInstance, inferInstance, inferInstance⟩

theorem BraidedTensorEquivalent.symm (h : BraidedTensorEquivalent k C D) :
    BraidedTensorEquivalent k D C := by
  obtain ⟨F, hb, ha, hl, he⟩ := h
  exact @braidedTensorEquivalent_symm_aux k _ C _ _ _ _ D _ _ _ _ _ _ F.asEquivalence hb ha hl

theorem BraidedTensorEquivalent.trans (h : BraidedTensorEquivalent k C D)
    (h' : BraidedTensorEquivalent k D E) : BraidedTensorEquivalent k C E := by
  obtain ⟨F, _, _, _, _⟩ := h
  obtain ⟨G, _, _, _, _⟩ := h'
  exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem BraidedTensorEquivalent.tensorEquivalent (h : BraidedTensorEquivalent k C D) :
    TensorEquivalent k C D := by
  obtain ⟨F, _, ha, hl, he⟩ := h
  exact ⟨F, inferInstance, ha, hl, he⟩

section Ribbon

variable [RightRigidCategory C] [RibbonCategory C] [RightRigidCategory D] [RibbonCategory D]
  [RightRigidCategory E] [RibbonCategory E]

variable (k C) in
theorem RibbonTensorEquivalent.refl : RibbonTensorEquivalent k C C :=
  ⟨𝟭 C, inferInstance, ⟨fun X Y => by simp, fun X => rfl⟩, inferInstance, inferInstance,
    inferInstance⟩

/-- The braided structure of a ribbon functor. -/
@[instance_reducible]
def IsRibbonFunctor.braided {F : C ⥤ D} [F.Monoidal] (hF : IsRibbonFunctor F) : F.Braided where
  braided := hF.map_braiding

set_option backward.isDefEq.respectTransparency false in
private theorem ribbonTensorEquivalent_symm_aux (e : C ≌ D) [e.functor.Monoidal]
    (he : IsRibbonFunctor e.functor) [e.functor.Additive] [e.functor.Linear k] :
    RibbonTensorEquivalent k D C := by
  let _ := he.braided
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  let _ := inverseBraided e
  refine ⟨e.inverse, inferInstance, ⟨fun X Y => Functor.LaxBraided.braided X Y, fun Y => ?_⟩,
    inferInstance, inferInstance, inferInstance⟩
  apply e.functor.map_injective
  rw [he.map_twist, ← cancel_mono (e.counitIso.hom.app Y)]
  have h := e.counitIso.hom.naturality (RibbonCategory.twist Y).hom
  simp only [Functor.comp_map, Functor.id_map] at h
  rw [h, ← RibbonCategory.twist_naturality]
  simp

theorem RibbonTensorEquivalent.symm (h : RibbonTensorEquivalent k C D) :
    RibbonTensorEquivalent k D C := by
  obtain ⟨F, hm, hr, ha, hl, he⟩ := h
  exact @ribbonTensorEquivalent_symm_aux k _ C _ _ _ _ D _ _ _ _ _ _ _ _ _ _ F.asEquivalence
    hm hr ha hl

theorem RibbonTensorEquivalent.trans (h : RibbonTensorEquivalent k C D)
    (h' : RibbonTensorEquivalent k D E) : RibbonTensorEquivalent k C E := by
  obtain ⟨F, _, hF, _, _, _⟩ := h
  obtain ⟨G, _, hG, _, _, _⟩ := h'
  let _ := hF.braided
  let _ := hG.braided
  refine ⟨F ⋙ G, inferInstance, ⟨fun X Y => Functor.LaxBraided.braided X Y, fun X => ?_⟩,
    inferInstance, inferInstance, inferInstance⟩
  rw [Functor.comp_map, hF.map_twist, hG.map_twist]
  rfl

theorem RibbonTensorEquivalent.braidedTensorEquivalent (h : RibbonTensorEquivalent k C D) :
    BraidedTensorEquivalent k C D := by
  obtain ⟨F, _, hr, ha, hl, he⟩ := h
  exact ⟨F, hr.braided, ha, hl, he⟩

end Ribbon

end Braided

end Canon
