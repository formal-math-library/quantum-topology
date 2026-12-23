/-
The value of the unknot with framing `0` in the Reshetikhin–Turaev construction.
-/
import Canon.Lemmas.StatementNotions.Dichromatic.DottedUnknot

/-!
# The Reshetikhin–Turaev value of the unknot with framing `0`

The empty word on one strand closes to the unknot with framing `0`, which presents the product of
the circle and the 2-sphere. Coloured by the Kirby colour it has the dimension of the category as
invariant, and the normalisation divides by this dimension.

## Main results

* `ReshetikhinTuraev.braidClosureValue_nil_one`: the value of the empty word on one strand is `1`.
-/

open CategoryTheory Limits TensorCat

universe w v u

namespace ReshetikhinTuraev

/-- The value of the empty word on one strand, whose closure is the unknot with framing `0`, is
`1`, for a pre-modular category and a square root `D ≠ 0` of its dimension. -/
theorem braidClosureValue_nil_one {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {θ : 𝟭 C ≅ 𝟭 C} {D : k} [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsPremodular k θ)
    (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0) :
    braidClosureValue k θ D ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  let _ : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    { default := Component.mk _ 0, uniq := by decide }
  have hsum : braidClosureValue.kirbySum k θ (fun a : SimpleClass C => a.out)
      ([] : List (Fin (1 - 1) × Bool)) = D ^ 2 := by
    rw [hD, hθ.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype,
      braidClosureValue.kirbySum, ← (Equiv.funUnique _ _).symm.sum_comp]
    simp only [StatementNotions.colouredTrace_unknot _ hθ.2.1, Fintype.prod_unique]
    simp [ribbonScalarDim, sq]
  rw [braidClosureValue, braidClosureValue.ofFamily, braidClosureValue.signature,
    signature_linkingMatrix_nil_one, card_component_nil_one, hsum, zpow_zero, one_mul,
    show (-0 - ((1 : ℕ) : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hD0)

end ReshetikhinTuraev
