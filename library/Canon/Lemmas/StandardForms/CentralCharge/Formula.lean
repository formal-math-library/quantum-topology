import Canon.Lemmas.StandardForms.CentralCharge.GaloisLabel
import Canon.Lemmas.TensorCat.HigherCentralCharge.Signature
import Canon.TensorCat.HigherGaussSum

/-!
# Higher central charges of a modular category through an automorphism of `ℂ`

For a modular category over `ℂ` with any ribbon structure, an automorphism `σ'` of `ℂ` that
extends an automorphism `σ` of the algebraic numbers, and the label `c` of the conjugate of the
dimensions, the higher Gauss sum, the twist of `c` and the higher central charge are given by the
first central charge, `σ'` and the signature of the global dimension.

* `StandardForms.CentralCharge.isAlgebraic_of_pow_three_eq`: a cube root of the first central
  charge is algebraic;
* `StandardForms.CentralCharge.higherGaussSum_and_centralCharge`: the formulas.
-/

universe v u

namespace StandardForms.CentralCharge

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The higher Gauss sum of a pre-modular category as a sum over the finitely many labels. -/
theorem higherGaussSum_eq_sum [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (n : ℤ) : higherGaussSum ℂ θ n =
      ∑ a : SimpleClass C, twistScalar ℂ θ a.out ^ n * ribbonScalarDim ℂ θ a.out ^ 2 := by
  rw [higherGaussSum, if_pos h, finsum_eq_sum_of_fintype]

/-- The first Gauss sum is the Gauss sum of exponent one. -/
theorem higherGaussSum_one [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ) :
    higherGaussSum ℂ θ 1 = gaussSum ℂ θ 1 := by
  have := h.1
  rw [higherGaussSum_eq_sum h, IsPremodular.gaussSum_eq_sum ℂ h]
  rfl

/-- The first central charge of a modular category is a root of unity. -/
theorem isOfFinOrder_higherCentralCharge_one [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) : IsOfFinOrder (higherCentralCharge θ 1) := by
  have := h.1.1
  rw [higherCentralCharge, higherGaussSum_one h.1]
  exact h.isOfFinOrder_gaussSum_div_norm

/-- A cube root of the first central charge of a modular category is an algebraic number. -/
theorem isAlgebraic_of_pow_three_eq [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) {γ : ℂ} (hγ : γ ^ 3 = higherCentralCharge θ 1) : IsAlgebraic ℚ γ := by
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_higherCentralCharge_one h)
  exact IsAlgebraic.of_pow three_pos (hγ ▸ IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one))

/-- **Higher central charges of a modular category.**  With `ζ` a primitive root of unity of the
order of the T-matrix, `σ' ζ = ζ ^ m`, `m * n ≡ 1` and `c` the label of the conjugate of the
dimensions. -/
theorem higherGaussSum_and_centralCharge [IsFusion ℂ C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) {σ : Gal(algebraicClosure ℚ ℂ/ℚ)} {σ' : ℂ ≃+* ℂ}
    (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (orderOf (twistMatrix ℂ θ))) {m n : ℤ}
    (hσζ : σ' ζ = ζ ^ m) (hmn : m * n ≡ 1 [ZMOD (orderOf (twistMatrix ℂ θ) : ℤ)])
    {c : SimpleClass C}
    (hc : ∀ i, σ' (ribbonScalarDim ℂ θ i.out) =
      sMatrix ℂ θ i c / sMatrix ℂ θ (SimpleClass.unit ℂ C) c) :
    higherGaussSum ℂ θ n ≠ 0 ∧
      higherGaussSum ℂ θ n = globalDim ℂ C / σ' (globalDim ℂ C) * twistScalar ℂ θ c.out ^ n *
        σ' (higherGaussSum ℂ θ 1) ∧
      ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
        twistScalar ℂ θ c.out = γ / σ' (σ' γ) ∧
        higherCentralCharge θ n = ((dimensionSignature σ C : ℤ) : ℂ) *
          σ' (higherCentralCharge θ 1) * (γ ^ n / σ' (σ' γ) ^ n) := by
  have : NeZero (orderOf (twistMatrix ℂ θ)) :=
    ⟨(h.isOfFinOrder_diagonal_twistScalar ℂ).orderOf_pos.ne'⟩
  have hn := map_twistScalar_zpow ℂ σ' hζ hσζ hmn
  have hξ1 : higherCentralCharge θ 1 = gaussSum ℂ θ 1 / (‖gaussSum ℂ θ 1‖ : ℂ) := by
    rw [higherCentralCharge, higherGaussSum_one h.1]
  obtain ⟨c₀, -, hu⟩ := h.existsUnique_galois_label ℂ σ'
  have key : ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 →
      higherGaussSum ℂ θ n ≠ 0 ∧
      higherGaussSum ℂ θ n = globalDim ℂ C / σ' (globalDim ℂ C) * twistScalar ℂ θ c.out ^ n *
        σ' (higherGaussSum ℂ θ 1) ∧
      twistScalar ℂ θ c.out = γ / σ' (σ' γ) ∧
      higherCentralCharge θ n = ((dimensionSignature σ C : ℤ) : ℂ) *
        σ' (higherCentralCharge θ 1) * (γ ^ n / σ' (σ' γ) ^ n) := by
    intro γ hγ
    obtain ⟨c', hc', hτn, hne, hθc, hξn, hsig, -⟩ :=
      h.exists_galois_centralCharge σ' hn (hξ1 ▸ hγ)
    obtain rfl : c' = c := (hu c' hc').trans (hu c hc).symm
    rw [coe_dimensionSignature_eq_sign hσ C, hξ1, ← hsig, higherCentralCharge,
      higherGaussSum_eq_sum h.1 n, higherGaussSum_one h.1]
    exact ⟨hne, hτn, hθc, hξn⟩
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (higherCentralCharge θ 1) three_pos
  exact ⟨(key γ hγ).1, (key γ hγ).2.1, fun γ hγ => (key γ hγ).2.2⟩

end StandardForms.CentralCharge
