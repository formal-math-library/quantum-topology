import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence

/-!
# The centre of a multifusion category is the centre of its dual

Let a multifusion category `C` act on a semisimple category `M` and let `m` be an object of `M`
on which the endomorphisms of the unit object act faithfully. Then the unit of the internal
endomorphisms of `m` has a retraction, so the centre of `C` is braided equivalent to the centre
of the dual category with the reversed tensor product. For a fusion category every nonzero
object will do (`TensorCat.DoubleCentralizer.exists_retraction_unit`).

* `TensorCat.DoubleCentralizer.exists_retraction_unit_of_faithful`: the retraction;
* `TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop_of_faithful`: the
  equivalence.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.DoubleCentralizer

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- If the endomorphisms of the unit object act faithfully on `m`, the unit of the internal
endomorphisms of `m` has a retraction: every morphism of `C` is von Neumann regular, and an
endomorphism of the unit object that kills this unit kills `m`. -/
theorem exists_retraction_unit_of_faithful {m : M}
    (hm : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ⊵ₗ m = 0 → e = 0) (ih : ∀ p : M, InternalHom C m p) :
    ∃ u' : (ih m).obj ⟶ 𝟙_ C, (ih m).unit ≫ u' = 𝟙 _ := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (ih m).unit
  refine ⟨g, ?_⟩
  have h0 : (𝟙 (𝟙_ C) - (ih m).unit ≫ g) ≫ (ih m).unit = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hg, sub_self]
  have h1 : (𝟙 (𝟙_ C) - (ih m).unit ≫ g) ⊵ₗ m = 0 := by
    have h := congrArg (fun f => f ⊵ₗ m ≫ (ih m).ev) h0
    simp only [comp_actionHomLeft, Category.assoc, (ih m).unit_ev] at h
    rw [ActionLinear.zero_actionHomLeft k, zero_comp] at h
    rw [← cancel_mono (λₗ[C] m).hom, zero_comp]
    exact h
  exact (sub_eq_zero.1 (hm _ h1)).symm

variable (C M) in
/-- **The centre of a multifusion category is the centre of its dual.** If some object of the
semisimple module category `M` is acted on faithfully by the endomorphisms of the unit object,
the centre of `C` is braided equivalent to the centre of the dual category of `M` with the
reversed tensor product. -/
theorem isBraidedEquivalent_center_moduleEnd_mop_of_faithful [IsAlgClosed k]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k M] [IsSemisimple M] (m : M)
    (hm : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ⊵ₗ m = 0 → e = 0) :
    haveI := monoidalPreadditive_moduleEnd_mop k C M
    haveI := monoidalLinear_moduleEnd_mop k C M
    IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C M)ᴹᵒᵖ) := by
  have := monoidalPreadditive_moduleEnd_mop k C M
  have := monoidalLinear_moduleEnd_mop k C M
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : ∀ X : C, PreservesFiniteColimits (actionLeft M X) := fun X =>
    TensorCat.preservesFiniteColimits_actionLeft M X
  have : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have ih : ∀ p : M, InternalHom C m p := fun p => (nonempty_internalHom k m p).some
  obtain ⟨u', hu⟩ := exists_retraction_unit_of_faithful k hm ih
  let F : DrinfeldCenter C ⥤ DrinfeldCenter (ModuleEnd k C M)ᴹᵒᵖ := centerFunctor k C M
  let _ : F.Braided := centerFunctorBraided k C M
  have : F.IsEquivalence := isEquivalence_centerFunctor k ih hu
  have : F.Additive := ⟨fun {X Y f g} => Center.ext _ _ (Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.add_actionHomLeft (k := k) f.f g.f n))⟩
  have : F.Linear k := ⟨fun {X Y} f r => Center.ext _ _ (Quiver.Hom.unmop_inj
    (ModuleEnd.hom_ext fun n => ActionLinear.smul_actionHomLeft (k := k) r f.f n))⟩
  exact ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

end TensorCat.DoubleCentralizer
