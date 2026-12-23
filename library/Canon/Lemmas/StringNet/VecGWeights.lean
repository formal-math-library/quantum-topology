import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum

/-!
# Square roots of the dimensions for graded vector spaces

For the category `Vec_G^ω` of graded vector spaces of a finite group `G`, every simple object
has dimension `1` and the sum of the squares of the dimensions is the order of `G`. So the
square roots of the dimensions of the simple objects are the functions with values `1` and
`-1`, and a square root of the sum of the squares of the dimensions is a square root of the
order of `G`.

## Main statements

* `TensorCat.VecG.sq_smul_id_eq_dim_out`: a scalar of square `1` is a square root of the
  dimension of every simple object.
* `TensorCat.VecG.sq_smul_id_eq_finsum_dim_out`: a scalar whose square is the order of `G` is a
  square root of the sum of the squares of the dimensions.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [Finite G] in
/-- The chosen simple object of every class has scalar dimension `1`. -/
theorem scalarDim_simpleClass_out (i : SimpleClass (VecG k ω)) :
    PivotalCategoryB.scalarDim k i.out = 1 := by
  obtain ⟨g, rfl⟩ := (simpleClassEquiv k ω).surjective i
  exact scalarDim_out g

/-- The chosen simple object of every class has dimension the identity of the unit object. -/
theorem dim_simpleClass_out (i : SimpleClass (VecG k ω)) :
    PivotalCategoryB.dim i.out = 𝟙 (𝟙_ (VecG k ω)) := by
  rw [← StringNet.scalarDim_smul_id k i.out, scalarDim_simpleClass_out, one_smul]

/-- A scalar of square `1` is a square root of the dimension of every simple object. -/
theorem sq_smul_id_eq_dim_out {a : k} (ha : a ^ 2 = 1) (i : SimpleClass (VecG k ω)) :
    a ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out := by
  rw [ha, one_smul, dim_simpleClass_out]

/-- A scalar whose square is the order of the group is a square root of the sum of the squares
of the dimensions of the simple objects. -/
theorem sq_smul_id_eq_finsum_dim_out {a : k} (ha : a ^ 2 = (Nat.card G : k)) :
    a ^ 2 • 𝟙 (𝟙_ (VecG k ω)) =
      ∑ᶠ i : SimpleClass (VecG k ω), PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out := by
  have := Fintype.ofFinite G
  have : Fintype (SimpleClass (VecG k ω)) := Fintype.ofEquiv G (simpleClassEquiv k ω)
  simp only [dim_simpleClass_out, Category.comp_id]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ha,
    Nat.card_congr (simpleClassEquiv k ω), Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

end VecG

end TensorCat
