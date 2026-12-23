/-
The dimension of a braided G-crossed extension.
-/
import Canon.TensorCat.Picard.CrossedExtension
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.NilpotentExtension

/-!
# The dimension of an extension

* `TensorCat.BraidedGCrossedExtension.card_mul_FPdimCat`: an extension of a fusion category `C`
  by `G` has `|G|` times the Frobenius–Perron dimension of `C`, every component having that of `C`.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat.BraidedGCrossedExtension

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [IsFusion k C]

/-- An extension by `G` has `|G|` times the dimension of the extended category. -/
theorem card_mul_FPdimCat (E : BraidedGCrossedExtension k G C) :
    (Nat.card G : ℝ) * FPdimCat k C = FPdimCat k E.total.carrier := by
  have := E.total.crossed.grading.finite_of_isFusion k E.isFaithful
  have : IsFusion k (E.total.crossed.grading.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (E.total.crossed.grading.component 1)
  rw [FPdimCat_eq_of_isTensorEquivalent k
    (⟨E.emb, E.monoidal, E.isTensorFunctor, E.isEquivalence⟩ :
      IsTensorEquivalent k C (E.total.crossed.grading.component 1).FullSubcategory)]
  exact E.total.crossed.grading.card_mul_FPdimCat_component_one k E.isFaithful

end TensorCat.BraidedGCrossedExtension

end
