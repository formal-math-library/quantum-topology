/-
The defining properties of the representation of Schiffmann and Vasserot and of its ray maps.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.FurtherTheory.EllipticHall.GenericParameters
import Canon.Lemmas.SkeinStructure.Macdonald.Pairing
import Mathlib.Algebra.Field.GeomSum

/-!
# The representation and its ray maps

The half algebra, the predicates of the representation and of a ray map, and the eigenvalue of a
vertical element are read off and built through the lemmas of this file alone.

## Main results

* `EllipticHall.HallAlgebra.IsMacdonaldRepresentation.horizontal`, `.vertical`: the values on
  the `u_x`, with the eigenvalue `EllipticHall.HallAlgebra.verticalEigenvalue`.
* `SkeinStructure.nonnegative_eq_adjoin`: the generators of `E^≥`.
* `SkeinStructure.isMacdonaldRepresentation_of`: building the representation.
* `SkeinStructure.rayMap_powerSum`, `SkeinStructure.isRayMap_of`: ray maps on power sums.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open MvPolynomial SymmetricFunction

variable {K : Type*} [Field K]

/-- The eigenvalue of `u_(0,k)` on the Macdonald function of `μ`: the sign of `k` times
`∑ (q^(-j) t^i)^k` over the boxes of `μ` in row `i` and column `j`, counted from `0`. -/
def verticalEigenvalue (q t : K) (μ : YoungDiagram) (k : ℤ) : K :=
  (Int.sign k : K) * ∑ b ∈ μ.cells, (q⁻¹ ^ b.2 * t ^ b.1) ^ k

/-- The rows of a diagram as geometric series, for a positive multiple. -/
theorem sub_one_mul_verticalEigenvalue (q t : K) (μ : YoungDiagram) {k : ℕ} (hk : 0 < k) :
    (q⁻¹ ^ k - 1) * verticalEigenvalue q t μ k = positiveEigenvalue q⁻¹ t⁻¹ μ k := by
  rw [verticalEigenvalue, positiveEigenvalue, Int.sign_natCast_of_ne_zero hk.ne', Int.cast_one,
    one_mul, inv_inv, YoungDiagram.sum_cells _ le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul, pow_mul, ← geom_sum_mul (q⁻¹ ^ k), mul_comm _ (q⁻¹ ^ k - 1), mul_assoc,
    Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [zpow_natCast, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j, mul_comm i]

/-- The rows of a diagram as geometric series, for a negative multiple. -/
theorem sub_one_mul_verticalEigenvalue_neg (q t : K) (hq : q ≠ 0) (μ : YoungDiagram) {k : ℕ}
    (hk : 0 < k) :
    (q⁻¹ ^ k - 1) * verticalEigenvalue q t μ (-k) = negativeEigenvalue q⁻¹ t⁻¹ μ k := by
  have hc : q⁻¹ ^ k - 1 = -(q⁻¹ ^ k * (q ^ k - 1)) := by
    rw [mul_sub, ← mul_pow, inv_mul_cancel₀ hq, one_pow]
    ring
  rw [verticalEigenvalue, negativeEigenvalue, Int.sign_neg, Int.sign_natCast_of_ne_zero hk.ne',
    Int.cast_neg, Int.cast_one, neg_one_mul, hc, neg_mul_neg, mul_assoc, inv_inv,
    YoungDiagram.sum_cells _ le_rfl, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [pow_mul, pow_mul, ← geom_sum_mul (q ^ k), mul_comm _ (q ^ k - 1), mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow, inv_inv,
    ← inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j, mul_comm i]

variable {q t : K}

/-- For `q` no root of unity the element `nonnegativeU` is the generator `u_x`. -/
theorem coe_nonnegativeU (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (x : Index)
    (hx : 0 ≤ (x : ℤ × ℤ).1) : (nonnegativeU q t x hx : HallAlgebra q t) = u q t x :=
  inv_smul_smul₀ (sub_ne_zero.2 (hq _ (deg_pos x.2))) _

/-- An element of `E^≥` that is a multiple of `u_x` in the whole algebra. -/
theorem eq_smul_nonnegativeU (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) {x : Index}
    (hx : 0 ≤ (x : ℤ × ℤ).1) {c : K} {v : nonnegative q t}
    (hv : (v : HallAlgebra q t) = c • u q t x) : v = c • nonnegativeU q t x hx :=
  Subtype.ext <| by rw [hv, Subalgebra.coe_smul, coe_nonnegativeU hq]

/-- The parameters of a representation are neither `0` nor roots of unity. -/
theorem IsMacdonaldRepresentation.generic
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q t ρ) :
    q ≠ 0 ∧ t ≠ 0 ∧ ∀ k : ℕ, 0 < k → q ^ k ≠ 1 ∧ t ^ k ≠ 1 := by
  obtain ⟨_, h⟩ := h.independent
  exact FurtherTheory.pow_ne_one_of_algebraicIndependent h

/-- The parameter `q` of a representation is no root of unity. -/
theorem IsMacdonaldRepresentation.not_root
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q t ρ) : ∀ k : ℕ, 0 < k → q ^ k ≠ 1 :=
  fun k hk => (h.generic.2.2 k hk).1

/-- The element `(q⁻¹ - 1) u_(1,0)` multiplies by `p₁`. -/
theorem IsMacdonaldRepresentation.horizontal
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q t ρ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
    (he : (x : ℤ × ℤ) = (1, 0)) (f : MvPolynomial ℕ K) :
    (q⁻¹ - 1) • ρ (nonnegativeU q t x hx) f = powerSum K 1 * f := by
  rw [← LinearMap.smul_apply, ← map_smul]
  refine (h.action x _ ?_).1 he f
  rw [Subalgebra.coe_smul, coe_nonnegativeU h.not_root, renormalisedU,
    show deg (x : ℤ × ℤ) = 1 by rw [he]; rfl, pow_one]

/-- The values of the vertical `u_(0,k)` on Macdonald functions. -/
theorem IsMacdonaldRepresentation.vertical
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (h : IsMacdonaldRepresentation q t ρ) (k : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
    (he : (x : ℤ × ℤ) = (0, k)) (μ : YoungDiagram) (P : MvPolynomial ℕ K)
    (hP : IsMacdonaldFunction q t μ P) :
    ρ (nonnegativeU q t x hx) P = verticalEigenvalue q t μ k • P := by
  obtain ⟨hq, ht, hroot⟩ := h.generic
  have hk : 0 < k.natAbs := Int.natAbs_pos.2 fun e => x.2 (by rw [he, e]; rfl)
  have hd : deg (x : ℤ × ℤ) = k.natAbs := by rw [he]; simp [deg]
  have hq1 : q⁻¹ ^ k.natAbs - 1 ≠ 0 := sub_ne_zero.2 fun e => (hroot _ hk).1 (by
    rwa [inv_pow, inv_eq_one] at e)
  have key := (h.action x ((q⁻¹ ^ k.natAbs - 1) • nonnegativeU q t x hx) (by
    rw [Subalgebra.coe_smul, coe_nonnegativeU h.not_root, renormalisedU, hd])).2 _ hk μ P
    ((SkeinStructure.Macdonald.isMacdonaldFunction_inv_iff hq ht).2 hP)
  rw [map_smul, LinearMap.smul_apply] at key
  refine smul_right_injective _ hq1 ?_
  show _ • _ = _ • _ • P
  obtain h0 | h0 := Int.natAbs_eq k
  · rw [key.1 (by rw [he, ← h0]), ← sub_one_mul_verticalEigenvalue q t μ hk, ← h0, mul_smul]
  · rw [key.2 (by rw [he, ← h0]), ← sub_one_mul_verticalEigenvalue_neg q t hq μ hk, ← h0, mul_smul]

end EllipticHall.HallAlgebra

namespace SkeinStructure

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra

variable {K : Type*} [Field K] {q t : K}

variable (q t) in
/-- For `q` no root of unity the algebra `E^≥` is generated by the `u_x` with first entry not
negative. -/
theorem nonnegative_eq_adjoin (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) :
    nonnegative q t = Algebra.adjoin K (u q t '' {x : Index | 0 ≤ (x : ℤ × ℤ).1}) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hu : u q t x ∈ Algebra.adjoin K (u q t '' {x : Index | 0 ≤ (x : ℤ × ℤ).1}) :=
      Algebra.subset_adjoin ⟨x, hx, rfl⟩
    exact Subalgebra.smul_mem _ hu _
  · rintro _ ⟨x, hx, rfl⟩
    rw [← coe_nonnegativeU hq x hx]
    exact SetLike.coe_mem _

variable (q t) in
/-- The eigenvalue of a vertical element, box by box. -/
theorem verticalEigenvalue_eq (μ : YoungDiagram) (k : ℤ) :
    verticalEigenvalue q t μ k =
      (Int.sign k : K) * ∑ b ∈ μ.cells, (q⁻¹ ^ b.2 * t ^ b.1) ^ k :=
  rfl

/-- The representation from its values on `u_(1,0)` and on the vertical generators, for
algebraically independent parameters. -/
theorem isMacdonaldRepresentation_of [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])
    {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (horizontal : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, 0) →
      ∀ f, (q⁻¹ - 1) • ρ (nonnegativeU q t x hx) f = powerSum K 1 * f)
    (vertical : ∀ (k : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (0, k) →
      ∀ μ P, IsMacdonaldFunction q t μ P →
        ρ (nonnegativeU q t x hx) P = verticalEigenvalue q t μ k • P) :
    IsMacdonaldRepresentation q t ρ := by
  obtain ⟨hq, ht, hroot⟩ := FurtherTheory.pow_ne_one_of_algebraicIndependent hqt
  refine ⟨⟨inferInstance, hqt⟩, fun x v hv => ⟨fun he f => ?_, fun k hk μ P hP =>
    ⟨fun he => ?_, fun he => ?_⟩⟩⟩
  all_goals
    have hx : 0 ≤ (x : ℤ × ℤ).1 := by simp [he]
    rw [eq_smul_nonnegativeU (fun k hk => (hroot k hk).1) hx hv, map_smul, LinearMap.smul_apply]
  · rw [show deg (x : ℤ × ℤ) = 1 by rw [he]; rfl, pow_one, horizontal x hx he f]
  all_goals
    rw [show deg (x : ℤ × ℤ) = k by rw [he]; simp [deg], vertical _ x hx he μ P
      ((Macdonald.isMacdonaldFunction_inv_iff hq ht).1 hP), smul_smul]
  · rw [sub_one_mul_verticalEigenvalue q t μ hk]
  · rw [sub_one_mul_verticalEigenvalue_neg q t hq μ hk]

/-- A ray map takes the power sums to multiples of the generators of the ray. -/
theorem rayMap_powerSum {c : ℕ → K} {x : Index} {φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t}
    (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
    (h : IsRayMap c x φ) {k : ℕ} (hk : 0 < k) (hx : 0 ≤ ((scale x k hk : Index) : ℤ × ℤ).1) :
    φ (powerSum K k) = c k • nonnegativeU q t (scale x k hk) hx :=
  Subtype.ext <| by rw [h k hk, Subalgebra.coe_smul, coe_nonnegativeU hq]

/-- A map with these values on the power sums is a ray map. -/
theorem isRayMap_of {c : ℕ → K} {x : Index} {φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t}
    (h : ∀ (k : ℕ) (hk : 0 < k),
      (φ (powerSum K k) : HallAlgebra q t) = c k • u q t (scale x k hk)) :
    IsRayMap c x φ :=
  h

end SkeinStructure

end
