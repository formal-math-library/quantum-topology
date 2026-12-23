import Canon.Other.Proofs.Category.AbelianCategory
import Canon.Other.Proofs.Category.IndFiniteSemisimple
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Ind-completions of finite semisimple categories and equivalences

Being abelian and being the ind-completion of a finite semisimple category pass along linear
equivalences of categories.
-/

open CategoryTheory Limits

namespace Canon

universe w v u u'

/-- A preadditive category equivalent to an abelian one by an additive functor is abelian. -/
theorem IsAbelianCategory.of_equivalence {P : Type u} [Category.{v} P] [Abelian P]
    {Q : Type u'} [Category.{v} Q] [Preadditive Q] (e : P ≌ Q) [e.functor.Additive] :
    IsAbelianCategory Q := by
  have : HasFiniteProducts Q :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let h : Abelian Q := abelianOfEquivalence e.inverse
  exact
    { toIsNormalMonoCategory := h.toIsNormalMonoCategory
      toIsNormalEpiCategory := h.toIsNormalEpiCategory
      hasFiniteProducts := inferInstance
      hasKernels := h.has_kernels
      hasCokernels := h.has_cokernels }

/-- A linear category equivalent to the ind-completion of a finite semisimple category, by a
linear functor, is one too. -/
theorem IsIndFiniteSemisimple.of_equivalence {k : Type w} [Field k] {P : Type u} [Category.{v} P]
    [Abelian P] [Linear k P] [hP : IsIndFiniteSemisimple k P] {Q : Type u'} [Category.{v} Q]
    [Abelian Q] [Linear k Q] (e : P ≌ Q) [e.functor.Additive] [e.functor.Linear k] :
    IsIndFiniteSemisimple k Q := by
  have hinv : ∀ S : Q, Simple S → Simple (e.inverse.obj S) := fun S h ↦
    have := h; simple_obj e.inverse S
  have hfun : ∀ S : P, Simple S → Simple (e.functor.obj S) := fun S h ↦
    have := h; simple_obj e.functor S
  refine ⟨?_, ?_, fun S T hS hT ↦ ?_, fun S hS ↦ ?_, fun X ↦ ?_⟩
  · have := hP.hasCoproducts
    exact fun J ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  · have := hP.finite_simpleClass
    refine Finite.of_surjective (fun s : SimpleClass P ↦
      @SimpleClass.mk _ _ _ (e.functor.obj s.rep) (hfun _ inferInstance)) fun t ↦ ?_
    refine ⟨@SimpleClass.mk _ _ _ (e.inverse.obj t.rep) (hinv _ inferInstance), ?_⟩
    conv_rhs => rw [← Quotient.out_eq t]
    refine Quotient.sound ⟨e.functor.mapIso ?_ ≪≫ e.counitIso.app t.rep⟩
    exact (Quotient.mk_out (s := simpleObjectSetoid P)
      ⟨e.inverse.obj t.rep, hinv _ inferInstance⟩).some
  · have := hP.finiteDimensional_hom _ _ (hinv S hS) (hinv T hT)
    let f : (e.inverse.obj S ⟶ e.inverse.obj T) →ₗ[k] (S ⟶ T) :=
      ((Linear.rightComp k S (e.counitIso.hom.app T) :
          (S ⟶ e.functor.obj (e.inverse.obj T)) →ₗ[k] (S ⟶ T)).comp
        (Linear.leftComp k (e.functor.obj (e.inverse.obj T)) (e.counitIso.inv.app S) :
          (e.functor.obj (e.inverse.obj S) ⟶ e.functor.obj (e.inverse.obj T)) →ₗ[k]
            (S ⟶ e.functor.obj (e.inverse.obj T)))).comp (e.functor.mapLinearMap k)
    refine Module.Finite.of_surjective f fun φ ↦ ⟨e.inverse.map φ, ?_⟩
    simp [f]
  · have := hP.isFinitelyPresentable_simple _ (hinv S hS)
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    have := isCardinalPresentable_of_equivalence (e.inverse.obj S) Cardinal.aleph0.{v} e
    have : IsCardinalPresentable ((e.inverse ⋙ e.functor).obj S) Cardinal.aleph0.{v} :=
      inferInstanceAs (IsCardinalPresentable (e.functor.obj (e.inverse.obj S)) _)
    exact isCardinalPresentable_of_iso (e.counitIso.app S) Cardinal.aleph0.{v}
  · obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨i⟩⟩ := hP.exists_simple_cofan (e.inverse.obj X)
    exact ⟨ι, fun j ↦ e.functor.obj (f j), Cofan.mk _ fun j ↦ e.functor.map (c.inj j),
      fun j ↦ hfun _ (hf j), ⟨isColimitCofanMkObjOfIsColimit e.functor f c.inj
        (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))⟩,
      ⟨e.functor.mapIso i ≪≫ e.counitIso.app X⟩⟩

end Canon
