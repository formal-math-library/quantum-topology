import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Degree
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HasNumbers
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Canon.Lemmas.GopakumarVafa.ConstantMap
import Canon.Lemmas.TopologicalVertex.Gluing.Geometry

/-!
# The invariants of the constant maps

On a Calabi–Yau threefold the integral at a fixed point is a symmetric form of degree three in the
tangent weights, whose sum is zero, so it is a multiple of their product.  By Mumford's relation the
factor is half the integral of `λ_(g-1)³` over the space of stable curves, up to the sign.

## Main results

* `StatementNotions.GromovWitten.gwInvariant_zero_eq_constantMapNumber`: the invariants are rational
  numbers, in proportion to the number of fixed points.
* `StatementNotions.GromovWitten.gwInvariant_zero_eq`: the number in genus `g ≥ 2`.
-/

open Finset GromovWitten MvPolynomial

noncomputable section

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A symmetric cubic form in three variables is a multiple of their product where their sum
vanishes. -/
theorem sum_symmetric_cubic {c : ℕ → ℕ → ℕ → ℚ} (h₁ : ∀ p q r, c p q r = c q p r)
    (h₂ : ∀ p q r, c p q r = c p r q) (h₀ : ∀ p q r, p + q + r ≠ 3 → c p q r = 0) {x y z : K}
    (h : x + y + z = 0) (n : ℕ) :
    ∑ p ∈ range (n + 4), ∑ q ∈ range (n + 4), ∑ r ∈ range (n + 4),
        algebraMap ℚ K (c p q r) * (x ^ p * y ^ q * z ^ r) =
      algebraMap ℚ K (3 * c 3 0 0 - 3 * c 2 1 0 + c 1 1 1) * (x * y * z) := by
  have hs : range 4 ⊆ range (n + 4) := range_mono (by omega)
  have h3 (p q r : ℕ) (hpqr : p + q + r ≠ 3) :
      algebraMap ℚ K (c p q r) * (x ^ p * y ^ q * z ^ r) = 0 := by
    rw [h₀ p q r hpqr, map_zero, zero_mul]
  rw [← sum_subset hs fun p _ hp => sum_eq_zero fun q _ => sum_eq_zero fun r _ =>
    h3 p q r (by rw [mem_range] at hp; omega)]
  rw [sum_congr rfl fun p _ => (sum_subset hs fun q _ hq => sum_eq_zero fun r _ =>
    h3 p q r (by rw [mem_range] at hq; omega)).symm]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => (sum_subset hs fun r _ hr =>
    h3 p q r (by rw [mem_range] at hr; omega)).symm]
  obtain rfl : z = -x - y := by linear_combination h
  simp [sum_range_succ, h₀, h₂ 0 0 3, h₁ 0 3 0, h₂ 1 0 2, h₁ 1 2 0, h₂ 2 0 1, h₁ 0 2 1, h₁ 0 1 2,
    map_ofNat (algebraMap ℚ K) 3, -eq_ratCast]
  ring

/-- The integral of `λ_(g-p) λ_(g-q) λ_(g-r)` over `M̄_g` with its sign in a product of three dual
Hodge polynomials, and zero if an index is above `g`. -/
def tripleIntegral (g p q r : ℕ) : ℚ :=
  if p ≤ g ∧ q ≤ g ∧ r ≤ g then
    (-1) ^ (g - p + (g - q) + (g - r)) *
      hodgeIntegral g 0 (X (g - p) * X (g - q) * X (g - r) : MvPolynomial ℕ ℚ) else 0

/-- The contribution of the constant maps at a fixed point of a torus on a Calabi–Yau threefold. -/
def constantMapNumber (g : ℕ) : ℚ :=
  3 * tripleIntegral g 3 0 0 - 3 * tripleIntegral g 2 1 0 + tripleIntegral g 1 1 1

/-- **The integral of three dual Hodge classes** over `M̄_g` is a rational multiple of the product
of the weights, if these have sum zero. -/
theorem hodgeIntegral_prod_eq (g : ℕ) {w : Fin 3 → K} (hw : ∑ i, w i = 0) :
    hodgeIntegral g 0 (∏ i, dualHodgePolynomial g (w i)) =
      algebraMap ℚ K (constantMapNumber g) * ∏ i, w i := by
  have h₁ (p q r : ℕ) : tripleIntegral g p q r = tripleIntegral g q p r := by
    simp only [tripleIntegral, and_left_comm (a := p ≤ g), add_comm (g - p), mul_comm (X (g - p))]
  have h₂ (p q r : ℕ) : tripleIntegral g p q r = tripleIntegral g p r q := by
    simp only [tripleIntegral, and_comm (a := q ≤ g), add_right_comm _ (g - q),
      mul_right_comm _ (X (g - q))]
  have h₀ (p q r : ℕ) (h : p + q + r ≠ 3) : tripleIntegral g p q r = 0 := by
    refine ite_eq_right_iff.2 fun hg => mul_eq_zero_of_right _ (hodgeIntegral_eq_zero g 0
      (((isWeightedHomogeneous_X ℚ id (g - p)).mul (isWeightedHomogeneous_X ℚ id (g - q))).mul
        (isWeightedHomogeneous_X ℚ id (g - r))) ?_)
    simp only [id_eq, Multiset.sum_zero, Multiset.card_zero]
    omega
  have hI (p q r : ℕ) (h : ¬ (p ≤ g ∧ q ≤ g ∧ r ≤ g)) : tripleIntegral g p q r = 0 := if_neg h
  have hΛ (x : K) : dualHodgePolynomial g x =
      ∑ p ∈ range (g + 1), C ((-1) ^ (g - p) * x ^ p) * X (g - p) := by
    rw [dualHodgePolynomial, ← sum_range_reflect]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega)]
  have hs : range (g + 1) ⊆ range (g + 4) := range_mono (by omega)
  rw [Fin.sum_univ_three] at hw
  refine .trans ?_ ((sum_symmetric_cubic h₁ h₂ h₀ hw g).trans
    (by rw [constantMapNumber, Fin.prod_univ_three]))
  rw [Fin.prod_univ_three, hΛ, hΛ, hΛ]
  rw [← sum_subset hs fun p _ hp => sum_eq_zero fun q _ => sum_eq_zero fun r _ => by
    rw [hI p q r (by rw [mem_range] at hp; omega), map_zero, zero_mul]]
  rw [sum_mul_sum, sum_mul, hodgeIntegral_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_subset hs fun q _ hq => sum_eq_zero fun r _ => by
    rw [hI p q r (by rw [mem_range] at hq; omega), map_zero, zero_mul],
    sum_mul, hodgeIntegral_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_subset hs fun r _ hr => by
    rw [hI p q r (by rw [mem_range] at hr; omega), map_zero, zero_mul],
    mul_sum, hodgeIntegral_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hp hq hr
  rw [tripleIntegral, if_pos (by omega), map_mul (algebraMap ℚ K), map_hodgeIntegral,
    mul_right_comm (algebraMap ℚ K _), ← hodgeIntegral_C_mul]
  refine congrArg _ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_X]
  ring

/-- By **Mumford's relation** this number is half the integral of `λ_(g-1)³`, up to the sign. -/
theorem constantMapNumber_eq {g : ℕ} (H : HasHodgeNumbers g) (hg : 2 ≤ g) :
    constantMapNumber g = (-1) ^ g / 2 * hodgeIntegral g 0 (X (g - 1) ^ 3 : MvPolynomial ℕ ℚ) := by
  let c (i : ℕ) := Ideal.Quotient.mk (GopakumarVafa.integralKernel g 0) (X i)
  have hrel (k : ℕ) (hk : 0 < k) : ∑ a ∈ range (k + 1), (-1) ^ a * c a * c (k - a) = 0 := by
    simpa [c] using Ideal.Quotient.eq_zero_iff_mem.2
      (GopakumarVafa.sum_neg_one_pow_mul_mem_integralKernel g 0 hk)
  have hvan (i : ℕ) (hi : g < i) : c i = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 <| GopakumarVafa.X_mem_integralKernel
      (fun d i P hi => by rw [← H.hodgeIntegral_eq le_rfl, hodgeIntegral_X_mul_eq_zero hi]) 0 hi
  have h0 : X g ^ 2 ∈ GopakumarVafa.integralKernel g 0 := Ideal.Quotient.eq_zero_iff_mem.1 <| by
    simpa [c] using GopakumarVafa.sq_eq_zero_of_relation (by omega) hrel hvan
  have h1 : X (g - 1) ^ 2 - 2 * X g * X (g - 2) ∈ GopakumarVafa.integralKernel g 0 :=
    Ideal.Quotient.eq_zero_iff_mem.1 <| by
      simpa [c, sub_eq_zero, map_ofNat] using
        GopakumarVafa.sq_eq_two_mul_of_relation hg hrel hvan
  have h2 := h0 (X (g - 3))
  have h3 := h1 (X (g - 1))
  rw [← H.hodgeIntegral_eq le_rfl] at h2 h3
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have h4 : tripleIntegral (k + 2) 3 0 0 = 0 := by
    refine ite_eq_right_iff.2 fun _ => ?_
    rw [show X (k + 2 - 3) * X (k + 2 - 0) * X (k + 2 - 0) =
      (X (k + 2) ^ 2 * X (k + 2 - 3) : MvPolynomial ℕ ℚ) by rw [Nat.sub_zero]; ring, h2, mul_zero]
  have h5 : hodgeIntegral (k + 2) 0 (X (k + 1) ^ 3 : MvPolynomial ℕ ℚ) =
      2 * hodgeIntegral (k + 2) 0 (X k * X (k + 1) * X (k + 2) : MvPolynomial ℕ ℚ) := by
    rw [← hodgeIntegral_smul, ← sub_eq_zero, ← h3]
    simp only [← hodgeIntegralLinear_apply, ← map_sub]
    congr 1
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, smul_eq_C_mul, map_ofNat]
    ring
  rw [constantMapNumber, h4, tripleIntegral, tripleIntegral, if_pos (by omega), if_pos (by omega)]
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, Nat.sub_zero]
  rw [show X (k + 1) * X (k + 1) * X (k + 1) = (X (k + 1) ^ 3 : MvPolynomial ℕ ℚ) by ring, h5]
  have h6 : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [pow_add, pow_one, pow_two]
  linear_combination (hodgeIntegral (k + 2) 0 (X k * X (k + 1) * X (k + 2)) * (-1) ^ k) * h6

/-- Without nodes the contribution of a vertex is this number, if the weights have sum zero. -/
theorem vertexContribution_eq_constantMapNumber (g : ℕ) {w : Fin 3 → K} (hw : ∑ i, w i = 0)
    (h : ∏ i, w i ≠ 0) (flag : Fin 0 → K × ℕ) :
    vertexContribution g w flag = algebraMap ℚ K (constantMapNumber g) := by
  rw [vertexContribution, if_neg (by simp), if_neg (by simp)]
  simp [hodgeIntegral_prod_eq g hw, -eq_ratCast, inv_mul_eq_div, div_eq_iff h]

/-- **The invariant of the constant maps** to a smooth toric Calabi–Yau threefold: a rational number
for each fixed point of the torus. -/
theorem gwInvariant_zero_eq_constantMapNumber (X : ToricTriangulation) (g : ℕ) :
    X.gwInvariant g 0 = algebraMap ℚ EquivariantField (X.numTriangles * constantMapNumber g) := by
  rw [X.gwInvariant_class_zero, sum_congr rfl fun σ _ => vertexContribution_eq_constantMapNumber g
    (by rw [Fin.sum_univ_three, X.sum_tangentWeight])
    (prod_ne_zero_iff.2 fun i _ => X.tangentWeight_ne_zero σ i) _]
  simp

/-- **The invariant of the constant maps** of genus `g ≥ 2` to a smooth toric Calabi–Yau threefold
with `χ` fixed points of the torus is `(-1)^g χ / 2` times the integral of `λ_(g-1)³` over the space
of stable curves. -/
theorem gwInvariant_zero_eq (X : ToricTriangulation) {g : ℕ} (H : HasHodgeNumbers g) (hg : 2 ≤ g) :
    X.gwInvariant g 0 = algebraMap ℚ EquivariantField ((-1) ^ g * (X.numTriangles / 2) *
      hodgeIntegral g 0 (MvPolynomial.X (g - 1) ^ 3 : MvPolynomial ℕ ℚ)) := by
  rw [gwInvariant_zero_eq_constantMapNumber, constantMapNumber_eq H hg]
  ring_nf

end StatementNotions.GromovWitten
