import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportCoeff
import Canon.Published3.QuantumTorus.FormalProduct

/-!
# Products of series in a quantum torus

The proofs on quantum theta functions multiply a formal sum `w` of monomials by a series `a` in the
monomials `z ^ (B n)`, on the right or on the left. Both are products of formal sums in the quantum
torus of the form `Λ`.

## Main results

* `Published3.Links.FormalProduct.weylMul_one`: the product with the series on the right.
* `Published3.Links.FormalProduct.weylMul_neg_one`: the product with the series on the left.
-/

open Canon.QuantumSeed Matrix Published3.QuantumTorus

namespace Published3.Links.FormalProduct

variable {ι : Type*} {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- A sum over the lattice of terms that vanish off the exponents `B n` is a sum over the `n`. -/
theorem finsum_seriesExponent (hB : Function.Injective (seriesExponent B))
    (a : (ex →₀ ℕ) → RatFunc ℚ) (f : (ι → ℤ) → RatFunc ℚ) :
    ∑ᶠ x, f x * Function.extend (seriesExponent B) a 0 x =
      ∑ᶠ n, f (seriesExponent B n) * a n := by
  have h : (Set.range (seriesExponent B)).indicator
      (fun x => f x * Function.extend (seriesExponent B) a 0 x) =
        fun x => f x * Function.extend (seriesExponent B) a 0 x :=
    Set.indicator_eq_self.2 fun x hx => by
      by_contra hx'
      exact hx (by simp [Function.extend_apply' _ _ _ hx'])
  rw [← h, ← finsum_mem_def, finsum_mem_range hB]
  simp only [hB.extend_apply]

variable [Fintype ι] {Λ : Matrix ι ι ℤ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}
  (hB : Function.Injective (seriesExponent B)) (hΛ : ∀ i j, Λ i j = -Λ j i)
  (hω : ∀ x y, ω x y = x ⬝ᵥ Λ *ᵥ y) (w : (ι → ℤ) → RatFunc ℚ) (a : (ex →₀ ℕ) → RatFunc ℚ)

include hB hΛ hω

/-- **Series on the right.** For `s = 1` the product of the proofs is the product of the formal sum
`w` with the series `a` on its right, for the form `Λ (x, y)`. -/
theorem weylMul_one :
    weylMul B Λ 1 w a = formalProduct qUnit ω w (Function.extend (seriesExponent B) a 0) := by
  funext α
  have h (n : ex →₀ ℕ) : 1 * seriesPairing B Λ n α =
      ω (α - seriesExponent B n) (seriesExponent B n) := by
    rw [one_mul, map_sub, AddMonoidHom.sub_apply, hω, hω]
    exact (sub_eq_self.2 (seriesPairing_self B Λ hΛ n)).symm
  rw [formalProduct, ← finsum_comp_equiv (Equiv.subLeft α)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, ← mul_assoc]
  rw [finsum_seriesExponent hB a fun x =>
    ((qUnit ^ ω (α - x) x : (RatFunc ℚ)ˣ) : RatFunc ℚ) * w (α - x)]
  simp only [weylMul, h]

/-- **Series on the left.** For `s = -1` the product of the proofs is the product of the formal sum
`w` with the series `a` on its left. -/
theorem weylMul_neg_one :
    weylMul B Λ (-1) w a = formalProduct qUnit ω (Function.extend (seriesExponent B) a 0) w := by
  funext α
  have hT : Λᵀ = -Λ := ext fun i j => hΛ j i
  have h (n : ex →₀ ℕ) : -1 * seriesPairing B Λ n α =
      ω (seriesExponent B n) (α - seriesExponent B n) := by
    rw [neg_one_mul, map_sub, hω, hω]
    refine Eq.trans ?_ (sub_eq_self.2 (seriesPairing_self B Λ hΛ n)).symm
    rw [seriesPairing, dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct,
      neg_neg, dotProduct_comm]
  simp only [formalProduct, mul_comm (Function.extend (seriesExponent B) a 0 _), ← mul_assoc]
  rw [finsum_seriesExponent hB a fun x =>
    ((qUnit ^ ω x (α - x) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * w (α - x)]
  simp only [weylMul, h]

end Published3.Links.FormalProduct
