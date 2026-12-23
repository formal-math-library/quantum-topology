/-
An invertible module category has a two-sided inverse.
-/
import Canon.Lemmas.TensorCat.Picard.PicardModel
import Canon.Lemmas.TensorCat.Picard.SelfTransport

/-!
# Two-sided inverses of invertible module categories

Over a non-degenerate braided fusion category a module category with `M ⊠_C N ≃ C` for some `N`
has one with `N ⊠_C M ≃ C` as well.

* `TensorCat.SemisimpleModuleCat.IsInvertible.exists_two_sided`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

namespace SemisimpleModuleCat

/-- **Both orders of the product with an inverse are `C`.** -/
theorem IsInvertible.exists_two_sided {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) {M : SemisimpleModuleCat k C} (hM : M.IsInvertible) :
    ∃ N : SemisimpleModuleCat k C, N.IsInvertible ∧ Nonempty (Product M N (self C)) ∧
      Nonempty (Product N M (self C)) := by
  let X : PicardModel hC := ULiftHom.objUp ⟨M, hM⟩
  have : IsCategoricalGroup (PicardModel hC) := PicardModel.isCategoricalGroup
  obtain ⟨b, h, h'⟩ := isUnit_iff_exists.1 (IsCategoricalGroup.isUnit_skeleton (toSkeleton X))
  obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = b := _root_.Quotient.exists_rep b
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h h'
  obtain ⟨e⟩ := _root_.Quotient.exact h
  obtain ⟨e'⟩ := _root_.Quotient.exact h'
  obtain ⟨hf, hf', -⟩ := PicardModel.functor_spec e.hom
  obtain ⟨hg, hg', -⟩ := PicardModel.functor_spec e'.hom
  exact ⟨(PicardModel.toSub Y).1, (PicardModel.toSub Y).2,
    ⟨⟨(PicardModel.prodPresentation hC (PicardModel.toSub X) (PicardModel.toSub Y)).1.postcomp
        (PicardModel.functor e.hom) hf',
      isModuleComposite_postcomp
        (PicardModel.prodPresentation hC (PicardModel.toSub X) (PicardModel.toSub Y)).2 hf hf'⟩⟩,
    ⟨⟨(PicardModel.prodPresentation hC (PicardModel.toSub Y) (PicardModel.toSub X)).1.postcomp
        (PicardModel.functor e'.hom) hg',
      isModuleComposite_postcomp
        (PicardModel.prodPresentation hC (PicardModel.toSub Y) (PicardModel.toSub X)).2 hg hg'⟩⟩⟩

end SemisimpleModuleCat

end TensorCat

end
