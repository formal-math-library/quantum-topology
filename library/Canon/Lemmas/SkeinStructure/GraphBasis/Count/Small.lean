/-
The weights of an annulus and of a strand.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Contraction
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight

/-!
# The weights of an annulus and of a strand

A graph without coupons that is connected is one strand or one annulus.  For a family of objects
with one-dimensional endomorphisms the weight of the two ends of a strand is one, and so the
weight of no labels in genus one is the size of the family.

## Main results

* `SkeinStructure.GraphBasis.fusionWeight_pair`, `genusWeight_one_zero`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} {V : ι → C} {dual : ι → ι}

/-- The weight of a member and its dual is one. -/
theorem fusionWeight_pair (hend : ∀ i, finrank k (V i ⟶ V i) = 1)
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (i : ι) :
    fusionWeight k V (i ::ₘ dual i ::ₘ 0) = 1 := by
  obtain ⟨e⟩ := hdual i
  rw [← hend i, ← Semisimple.finrank_unit_hom_tensor (k := k) (V i) ((V i)ᘁ : C)]
  exact (fusionWeight_coe [i, dual i]).trans
    (Linear.homCongr k (Iso.refl _) (whiskerLeftIso (V i) e.symm)).finrank_eq

/-- In genus one the weight of no labels is the size of the family. -/
theorem genusWeight_one_zero [Fintype ι] (hend : ∀ i, finrank k (V i ⟶ V i) = 1)
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) :
    genusWeight dual (fusionWeight k V) 1 0 = Fintype.card ι := by
  rw [genusWeight, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun j _ => fusionWeight_pair hend hdual j

end SkeinStructure.GraphBasis

end
