/-
The Frobenius–Perron dimension and the rank of the Müger centre of a braided fusion category.
-/
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.MugerCenterDim

/-!
# The Frobenius–Perron dimension of the Müger centre

The Müger centre of a braided fusion category `C` over an algebraically closed field `k` is
the fusion subcategory
`(TensorCat.mugerCenter C).FullSubcategory` of its transparent objects.  Its classes of simple
objects are the classes of the transparent simple objects of `C`, and the inclusion preserves
Frobenius–Perron dimensions.

* `TensorCat.FPdimCat_mugerCenter_eq_finsum`: the Frobenius–Perron dimension of the Müger centre
  is the sum, over the classes of transparent simple objects of `C`, of the squares of their
  Frobenius–Perron dimensions in `C`; and the Müger centre has at most as many classes of simple
  objects as `C`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- The Frobenius–Perron dimension of the Müger centre of a braided fusion category is the sum of
the squares of the Frobenius–Perron dimensions, in the category, of the classes of its
transparent simple objects; and the Müger centre has at most as many classes of simple objects
as the category. -/
theorem FPdimCat_mugerCenter_eq_finsum (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [IsFusion k C] :
    haveI := isFusion_mugerCenter k (C := C)
    FPdimCat k (mugerCenter C).FullSubcategory =
        ∑ᶠ a : {a : SimpleClass C // mugerCenter C a.out}, FPdim a.1.out ^ 2 ∧
      rank (mugerCenter C).FullSubcategory ≤ rank C := by
  have := isFusion_mugerCenter k (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k (mugerCenter C)
  refine ⟨?_, ?_⟩
  · rw [FPdimCat, ← finsum_comp_equiv e]
    refine finsum_congr fun a => ?_
    rw [FPdim_fullSubcategory k (mugerCenter C) a.out,
      FrobeniusPerron.FPdim_eq_of_iso (he a).some]
  · have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    rw [rank, rank, Nat.card_congr e]
    exact Finite.card_subtype_le _

end TensorCat
