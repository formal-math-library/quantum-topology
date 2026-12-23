/-
The scalar product of symmetric functions between two shifts of the power sums.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.SymmetricFunction.MacdonaldPairing
import Canon.Lemmas.TopologicalVertex.SkewExpansion

/-!
# The scalar product between two shifts

The symmetric functions are the polynomials in `X j = p_(j+1)` over a ring `L`.  `hallPairing` is
the product with `⟨p_μ, p_ν⟩ = δ z_μ` and `shiftedPairing x y G H` is the product of `G` at `p + x`
and `H` at `p + y`.  A factor `exp (∑ c_k p_k t^k / k)` in the first argument becomes the scalar
`exp (∑ c_k x_k t^k / k)` and the shift `p_k ↦ p_k + c_k t^k` of the second.  On two Schur
functions the shifted product is `∑_η s_(α/η)(x) s_(β/η)(y)`, the sum of the topological vertex.

## Main results

* `TopologicalVertex.hallPairing_expCoeff_mul`: the adjoint of a factor.
* `TopologicalVertex.shiftedPairing_expCoeff_mul`: the same between two shifts.
* `TopologicalVertex.shiftedPairing_schurPower`: the values on Schur functions.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction

namespace TopologicalVertex.Continuation

variable {L : Type*} [CommRing L]

/-- The product with `⟨p_μ, p_ν⟩ = δ z_μ`. -/
def hallPairing : MvPolynomial ℕ L →ₗ[L] MvPolynomial ℕ L →ₗ[L] L :=
  (basisMonomials ℕ L).constr L fun μ => (cycleTypeCentralizer μ : L) • lcoeff L μ

/-- The product with a monomial. -/
theorem hallPairing_monomial (μ : ℕ →₀ ℕ) (c : L) (H : MvPolynomial ℕ L) :
    hallPairing (monomial μ c) H = c * (cycleTypeCentralizer μ * H.coeff μ) := by
  rw [show monomial μ c = c • basisMonomials ℕ L μ by simp [smul_monomial], map_smul,
    hallPairing, Module.Basis.constr_basis, LinearMap.smul_apply, LinearMap.smul_apply,
    lcoeff_apply, smul_eq_mul, smul_eq_mul]

/-- The product is symmetric. -/
theorem hallPairing_comm (G H : MvPolynomial ℕ L) : hallPairing G H = hallPairing H G := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq]
  | monomial μ a =>
    induction H using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq]
    | monomial ν b =>
      rw [hallPairing_monomial, hallPairing_monomial, coeff_monomial, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | h
      · rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg h, if_neg h.symm]; ring

/-- Multiplication by a power sum is adjoint to `k ∂ / ∂ p_k`. -/
theorem hallPairing_X_mul (j : ℕ) (G H : MvPolynomial ℕ L) :
    hallPairing (X j * G) H = ((j + 1 : ℕ) : L) * hallPairing G (pderiv j H) := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, LinearMap.add_apply, hp, hq, map_add, LinearMap.add_apply, mul_add]
  | monomial μ c =>
    rw [mul_comm, ← pow_one (X j), X_pow_eq_monomial, monomial_mul, mul_one, hallPairing_monomial,
      hallPairing_monomial, coeff_pderiv, cycleTypeCentralizer_add_single]
    push_cast
    ring

/-- The coefficient of `t^n` in `exp (∑ c_k p_k t^k / k)`. -/
def expCoeff [Algebra ℚ L] (c : ℕ → L) : ℕ → MvPolynomial ℕ L :=
  completeOfPowerSum fun k => C (c k) * X (k - 1)

/-- The substitution `p_k ↦ p_k + c_k t^k`. -/
def shiftBy (c : ℕ → L) : MvPolynomial ℕ L →+* Polynomial (MvPolynomial ℕ L) :=
  eval₂Hom (Polynomial.C.comp C) fun j =>
    Polynomial.C (X j) + Polynomial.C (C (c (j + 1))) * Polynomial.X ^ (j + 1)

/-- The values of the substitution on the variables. -/
theorem shiftBy_X (c : ℕ → L) (j : ℕ) : shiftBy c (X j) =
    Polynomial.C (X j) + Polynomial.C (C (c (j + 1))) * Polynomial.X ^ (j + 1) :=
  eval₂Hom_X' _ _ _

/-- The values of the substitution on constants. -/
theorem shiftBy_C (c : ℕ → L) (a : L) : shiftBy c (C a) = Polynomial.C (C a) :=
  eval₂Hom_C _ _ _

/-- The substitution of two shifts by the constants `x`. -/
def translate (x : ℕ → L) : MvPolynomial ℕ L →ₐ[L] MvPolynomial ℕ L :=
  aeval fun j => X j + C (x (j + 1))

/-- A translation is the shift at `t = 1`. -/
theorem translate_eq_eval (x : ℕ → L) (H : MvPolynomial ℕ L) :
    translate x H = (shiftBy x H).eval 1 := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [translate, shiftBy_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
  | mul_X p j hp => simp [translate, shiftBy_X, ← hp]

/-- The constant coefficient of a shift. -/
theorem coeff_zero_shiftBy (c : ℕ → L) (H : MvPolynomial ℕ L) : (shiftBy c H).coeff 0 = H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [shiftBy_C]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.mul_coeff_zero, hp, shiftBy_X]
    simp

/-- The derivative of a shift in `t`. -/
theorem derivative_shiftBy (c : ℕ → L) (H : MvPolynomial ℕ L) :
    ∃ N₀, ∀ N, N₀ ≤ N → Polynomial.derivative (shiftBy c H) =
      ∑ i ∈ range N, Polynomial.C (C (((i + 1 : ℕ) : L) * c (i + 1))) * Polynomial.X ^ i *
        shiftBy c (pderiv i H) := by
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun N _ => by simp [shiftBy_C]⟩
  | add p q hp hq =>
    obtain ⟨N₁, h₁⟩ := hp
    obtain ⟨N₂, h₂⟩ := hq
    exact ⟨max N₁ N₂, fun N hN => by
      rw [map_add, map_add, h₁ N (le_trans (le_max_left _ _) hN),
        h₂ N (le_trans (le_max_right _ _) hN), ← sum_add_distrib]
      simp only [map_add, mul_add]⟩
  | mul_X p j hp =>
    classical
    obtain ⟨N₁, h₁⟩ := hp
    refine ⟨max N₁ (j + 1), fun N hN => ?_⟩
    have key : ∀ i, pderiv i (p * X j) = pderiv i p * X j + if i = j then p else 0 := fun i => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp [add_comm, mul_comm]
      · simp [hij, hij.symm, mul_comm]
    have hd : Polynomial.derivative (shiftBy c (X j)) =
        Polynomial.C (C (((j + 1 : ℕ) : L) * c (j + 1))) * Polynomial.X ^ j := by
      rw [shiftBy_X, map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_C_mul_X_pow,
        Nat.add_sub_cancel]
      simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [map_mul, Polynomial.derivative_mul, h₁ N (le_trans (le_max_left _ _) hN), hd, sum_mul]
    simp only [key, map_add, map_mul, mul_add, sum_add_distrib, apply_ite (shiftBy c), map_zero,
      mul_ite, mul_zero, sum_ite_eq', mem_range, show j < N by omega, if_true]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => by ring) (by ring)

/-- The coefficients of the derivative of a shift. -/
theorem succ_mul_coeff_shiftBy (c : ℕ → L) (H : MvPolynomial ℕ L) (n : ℕ) :
    ((n + 1 : ℕ) : MvPolynomial ℕ L) * (shiftBy c H).coeff (n + 1) =
      ∑ i ∈ range (n + 1),
        C (((i + 1 : ℕ) : L) * c (i + 1)) * (shiftBy c (pderiv i H)).coeff (n - i) := by
  obtain ⟨N₀, h⟩ := derivative_shiftBy c H
  have e := congrArg (fun P => Polynomial.coeff P n) (h (max N₀ (n + 1)) (le_max_left _ _))
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at e
  rw [mul_comm, Nat.cast_succ, e]
  refine (sum_subset (range_mono (le_max_right N₀ (n + 1))) fun i _ hi => ?_).symm.trans
    (sum_congr rfl fun i hi => ?_)
  · rw [if_neg (by simpa using hi), mul_zero]
  · rw [if_pos (by simpa using hi)]

variable [Algebra ℚ L]

/-- The factor at the index `0`. -/
theorem expCoeff_zero (c : ℕ → L) : expCoeff c 0 = 1 := by
  simp [expCoeff, completeOfPowerSum]

/-- Newton's recursion of the factor. -/
theorem succ_mul_expCoeff (c : ℕ → L) (n : ℕ) :
    ((n + 1 : ℕ) : MvPolynomial ℕ L) * expCoeff c (n + 1) =
      ∑ i ∈ range (n + 1), C (c (i + 1)) * X i * expCoeff c (n - i) := by
  rw [expCoeff, completeOfPowerSum, ← Fin.sum_univ_eq_sum_range,
    show ((n + 1 : ℕ) : MvPolynomial ℕ L) = algebraMap ℚ _ ((n : ℚ) + 1) by simp,
    ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rfl

/-- Multiplication by `exp (∑ c_k p_k t^k / k)` is adjoint to the shift by `c`. -/
theorem hallPairing_expCoeff_mul (c : ℕ → L) (n : ℕ) (G H : MvPolynomial ℕ L) :
    hallPairing (expCoeff c n * G) H = hallPairing G ((shiftBy c H).coeff n) := by
  induction n using Nat.strong_induction_on generalizing G H with
  | _ n ih =>
    cases n with
    | zero => rw [expCoeff_zero, one_mul, coeff_zero_shiftBy]
    | succ n =>
      refine sub_eq_zero.1 (eq_zero_of_natCast_mul n.succ_ne_zero ?_)
      have e1 : ((n + 1 : ℕ) : L) * hallPairing (expCoeff c (n + 1) * G) H =
          ∑ i ∈ range (n + 1), c (i + 1) * (((i + 1 : ℕ) : L) *
            hallPairing G ((shiftBy c (pderiv i H)).coeff (n - i))) := by
        rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, smul_eq_C_mul, map_natCast,
          ← mul_assoc, succ_mul_expCoeff, sum_mul, map_sum, LinearMap.sum_apply]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_assoc, mul_assoc, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply,
          hallPairing_X_mul, ih _ (by omega), smul_eq_mul]
      have e2 : ((n + 1 : ℕ) : L) * hallPairing G ((shiftBy c H).coeff (n + 1)) =
          ∑ i ∈ range (n + 1), c (i + 1) * (((i + 1 : ℕ) : L) *
            hallPairing G ((shiftBy c (pderiv i H)).coeff (n - i))) := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul, map_natCast, succ_mul_coeff_shiftBy, map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
        ring
      rw [mul_sub, Nat.succ_eq_add_one, e1, e2, sub_self]

/-- The translate of a factor. -/
theorem translate_expCoeff (x c : ℕ → L) (n : ℕ) :
    translate x (expCoeff c n) = ∑ z ∈ antidiagonal n,
      C (completeOfPowerSum (fun k => c k * x k) z.1) * expCoeff c z.2 := by
  rw [expCoeff, show translate x (completeOfPowerSum _ n) = _ from
      ringHom_completeOfPowerSum (translate x).toRingHom _ n,
    completeOfPowerSum_congr (p' := fun k => C (c k * x k) + C (c k) * X (k - 1)) fun k hk => ?_,
    completeOfPowerSum_add]
  · exact sum_congr rfl fun z _ => by
      rw [← ringHom_completeOfPowerSum (C : L →+* MvPolynomial ℕ L)]
  · simp [translate, Nat.sub_add_cancel hk, mul_add, add_comm]

omit [Algebra ℚ L] in
/-- The coefficients of a shift commute with translations. -/
theorem translate_coeff_shiftBy (x c : ℕ → L) (n : ℕ) (H : MvPolynomial ℕ L) :
    translate x ((shiftBy c H).coeff n) = (shiftBy c (translate x H)).coeff n := by
  have h : (Polynomial.mapRingHom (translate x).toRingHom).comp (shiftBy c) =
      (shiftBy c).comp (translate x).toRingHom := by
    refine ringHom_ext (fun a => ?_) fun j => ?_
    · simp [shiftBy_C, translate]
    · simp [shiftBy_X, shiftBy_C, translate]
      ring
  have := congrArg (fun P => Polynomial.coeff P n) (RingHom.congr_fun h H)
  simpa [Polynomial.coeff_map] using this

/-- The product of `G` at `p + x` and `H` at `p + y`. -/
def shiftedPairing (x y : ℕ → L) : MvPolynomial ℕ L →ₗ[L] MvPolynomial ℕ L →ₗ[L] L :=
  hallPairing.compl₁₂ (translate x).toLinearMap (translate y).toLinearMap

omit [Algebra ℚ L] in
/-- Exchanging the arguments exchanges the shifts. -/
theorem shiftedPairing_comm (x y : ℕ → L) (G H : MvPolynomial ℕ L) :
    shiftedPairing x y G H = shiftedPairing y x H G :=
  hallPairing_comm _ _

/-- **A factor in the first argument** becomes a scalar series and a shift of the second. -/
theorem shiftedPairing_expCoeff_mul (x y c : ℕ → L) (n : ℕ) (G H : MvPolynomial ℕ L) :
    shiftedPairing x y (expCoeff c n * G) H = ∑ z ∈ antidiagonal n,
      completeOfPowerSum (fun k => c k * x k) z.1 *
        shiftedPairing x y G ((shiftBy c H).coeff z.2) := by
  simp only [shiftedPairing, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, map_mul,
    translate_expCoeff, sum_mul, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, hallPairing_expCoeff_mul,
    smul_eq_mul, translate_coeff_shiftBy]

/-- The expansion of a Schur function in power sums. -/
def schurPower (α : YoungDiagram) : MvPolynomial ℕ L :=
  specializePowerSum (fun k => X (k - 1)) (schur ℚ α)

/-- The expansions of the Schur functions as a basis. -/
def schurPowerBasis : Module.Basis YoungDiagram L (MvPolynomial ℕ L) :=
  (schurBasis L).map (Homfly.TorusKnot.completeToPowerSum L).toLinearEquiv

/-- The members of the basis. -/
@[simp]
theorem schurPowerBasis_apply (α : YoungDiagram) :
    schurPowerBasis (L := L) α = schurPower α := by
  simp [schurPowerBasis, schurPower, Homfly.TorusKnot.completeToPowerSum_schur]

/-- The expansion over `L` is that over the rational numbers. -/
theorem schurPower_eq_map (α : YoungDiagram) :
    schurPower (L := L) α = MvPolynomial.map (algebraMap ℚ L) (powerSumExpansion α) := by
  rw [schurPower, powerSumExpansion,
    Homfly.TorusKnot.ringHom_specializePowerSum (MvPolynomial.map (algebraMap ℚ L))]
  simp

/-- The Schur functions are orthonormal. -/
theorem hallPairing_schurPower (α β : YoungDiagram) [Decidable (α = β)] :
    hallPairing (schurPower (L := L) α) (schurPower β) = if α = β then 1 else 0 := by
  rw [schurPower_eq_map, schurPower_eq_map, as_sum (powerSumExpansion α), map_sum, map_sum,
    LinearMap.sum_apply]
  simp only [map_monomial, hallPairing_monomial, coeff_map]
  rw [sum_congr rfl fun μ _ => show algebraMap ℚ L ((powerSumExpansion α).coeff μ) *
      ((cycleTypeCentralizer μ : L) * algebraMap ℚ L ((powerSumExpansion β).coeff μ)) =
      algebraMap ℚ L ((powerSumExpansion α).coeff μ * (powerSumExpansion β).coeff μ *
        cycleTypeCentralizer μ) by rw [map_mul, map_mul, map_natCast]; ring,
    ← map_sum, sum_coeff_mul_coeff_mul_centralizer]
  split_ifs <;> simp

/-- The product with a Schur function reads off a coordinate. -/
theorem hallPairing_schurPower_left (α : YoungDiagram) (G : MvPolynomial ℕ L) :
    hallPairing (schurPower α) G = schurPowerBasis.repr G α := by
  classical
  conv_lhs => rw [← schurPowerBasis.linearCombination_repr G]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, sum_eq_single α]
  · rw [map_smul, schurPowerBasis_apply, hallPairing_schurPower, if_pos rfl, smul_eq_mul, mul_one]
  · intro β _ h
    rw [map_smul, schurPowerBasis_apply, hallPairing_schurPower, if_neg h.symm, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul, map_zero]

/-- The coefficient of `t^n` of a shifted Schur function at `p = 0`. -/
theorem coeff_zero_coeff_shiftBy_schurPower (x : ℕ → L) (n : ℕ) (β : YoungDiagram) :
    ((shiftBy x (schurPower β)).coeff n).coeff 0 =
      if β.card = n then specializePowerSum x (schur ℚ β) else 0 := by
  classical
  set ev : Polynomial (MvPolynomial ℕ L) →+* Polynomial L :=
    Polynomial.mapRingHom (constantCoeff : MvPolynomial ℕ L →+* L)
  have h1 : ((shiftBy x (schurPower β)).coeff n).coeff 0 =
      (ev (shiftBy x (schurPower β))).coeff n := by
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, constantCoeff_eq]
  have h2 : ev (shiftBy x (schurPower β)) = specializePowerSum
      (fun k => ev (shiftBy x (X (k - 1)))) (schur ℚ β) :=
    Homfly.TorusKnot.ringHom_specializePowerSum (ev.comp (shiftBy x)) _ _
  have h3 : ev (shiftBy x (schurPower β)) =
      aeval (fun j => Polynomial.C (x (j + 1)) * Polynomial.X ^ (j + 1)) (powerSumExpansion β) := by
    rw [h2, powerSumExpansion]
    refine Eq.trans ?_ (Homfly.TorusKnot.ringHom_specializePowerSum
      ((aeval fun j => Polynomial.C (x (j + 1)) * Polynomial.X ^ (j + 1)) :
        MvPolynomial ℕ ℚ →ₐ[ℚ] Polynomial L).toRingHom _ _).symm
    refine congrArg (fun p => specializePowerSum p (schur ℚ β)) (funext fun k => ?_)
    simp [ev, shiftBy_X]
  have h4 : specializePowerSum x (schur ℚ β) =
      aeval (fun j => x (j + 1)) (powerSumExpansion β) := by
    rw [powerSumExpansion]
    refine Eq.trans ?_ (Homfly.TorusKnot.ringHom_specializePowerSum
      (aeval fun j => x (j + 1) : MvPolynomial ℕ ℚ →ₐ[ℚ] L).toRingHom _ _).symm
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun m => ?_) _
    simp only [specializePowerSum, aeval_X]
    refine completeOfPowerSum_congr (fun k hk => ?_) _
    simp [Nat.sub_add_cancel hk]
  have hmon : ∀ μ : ℕ →₀ ℕ, (μ.prod fun j e =>
      (Polynomial.C (x (j + 1)) * Polynomial.X ^ (j + 1)) ^ e) =
      Polynomial.C (μ.prod fun j e => x (j + 1) ^ e) *
        Polynomial.X ^ Finsupp.weight partWeight μ := fun μ => by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.prod, Finsupp.sum, map_prod, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [mul_pow, map_pow, ← pow_mul, smul_eq_mul, partWeight, mul_comm (j + 1)]
  rw [h1, h3, h4, as_sum (powerSumExpansion β), map_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [show (if β.card = n then ∑ μ ∈ (powerSumExpansion β).support,
      aeval (fun j => x (j + 1)) (monomial μ ((powerSumExpansion β).coeff μ)) else 0) =
      ∑ μ ∈ (powerSumExpansion β).support, if β.card = n then
        aeval (fun j => x (j + 1)) (monomial μ ((powerSumExpansion β).coeff μ)) else 0 by
    split_ifs <;> simp]
  refine sum_congr rfl fun μ hμ => ?_
  rw [aeval_monomial, aeval_monomial, hmon, Polynomial.algebraMap_apply, ← mul_assoc, ← map_mul,
    Polynomial.coeff_C_mul_X_pow, weight_eq_card_of_coeff_ne_zero (mem_support_iff.1 hμ)]
  simp only [eq_comm]

/-- **The coordinates of the factor** are the values of the Schur functions. -/
theorem repr_expCoeff (x : ℕ → L) (n : ℕ) (β : YoungDiagram) :
    schurPowerBasis.repr (expCoeff x n) β =
      if β.card = n then specializePowerSum x (schur ℚ β) else 0 := by
  rw [← hallPairing_schurPower_left, hallPairing_comm, ← mul_one (expCoeff x n),
    hallPairing_expCoeff_mul, show (1 : MvPolynomial ℕ L) = monomial 0 1 from rfl,
    hallPairing_monomial, one_mul, show cycleTypeCentralizer 0 = 1 from rfl, Nat.cast_one,
    one_mul, coeff_zero_coeff_shiftBy_schurPower]

/-- A product of two expanded Schur functions against a third. -/
theorem hallPairing_mul_schurPower (β η α : YoungDiagram) :
    hallPairing (schurPower (L := L) β * schurPower η) (schurPower α) = (lrCoeff η β α : L) := by
  classical
  have h1 : schur ℚ β * schur ℚ η =
      ((schurBasis ℤ).repr (schur ℤ η * schur ℤ β)).sum fun μ r => r • schur ℚ μ := by
    have h := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) (schur_mul_schur_eq_repr ℤ η β)
    rw [map_mul, map_intCast_schur, map_intCast_schur, Finsupp.sum, map_sum, mul_comm] at h
    rw [h, Finsupp.sum]
    exact sum_congr rfl fun μ _ => by rw [map_zsmul, map_intCast_schur]
  rw [schurPower, schurPower, ← map_mul, h1, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply,
    sum_eq_single α]
  · rw [map_zsmul, map_zsmul, LinearMap.smul_apply]
    change _ • hallPairing (schurPower α) (schurPower α) = _
    rw [hallPairing_schurPower, if_pos rfl, zsmul_one, lrCoeff]
  · intro μ _ h
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply]
    change _ • hallPairing (schurPower μ) (schurPower α) = _
    rw [hallPairing_schurPower, if_neg h, smul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- A factor times a Schur function against a third, by the coordinates of the factor. -/
theorem hallPairing_expCoeff_mul_schurPower (x : ℕ → L) (b : ℕ) (η α : YoungDiagram) :
    hallPairing (expCoeff x b * schurPower η) (schurPower α) =
      ∑ β ∈ (finite_setOf_card_le α.card).toFinset,
        (if β.card = b then specializePowerSum x (schur ℚ β) else 0) * (lrCoeff η β α : L) := by
  classical
  set F : MvPolynomial ℕ L →ₗ[L] L :=
    (hallPairing.flip (schurPower α)).comp (LinearMap.mulRight L (schurPower η))
  have hF : F (expCoeff x b) =
      ∑ᶠ β, schurPowerBasis.repr (expCoeff x b) β * F (schurPower β) := by
    conv_lhs => rw [← schurPowerBasis.linearCombination_repr (expCoeff x b)]
    have hs : (Function.support fun β => schurPowerBasis.repr (expCoeff x b) β * F (schurPower β)) ⊆
        ((schurPowerBasis.repr (expCoeff x b)).support : Set YoungDiagram) := fun β hβ =>
      Finsupp.mem_support_iff.2 fun h0 => hβ (by simp only [h0, zero_mul])
    rw [finsum_eq_sum_of_support_subset _ hs, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact sum_congr rfl fun β _ => by rw [map_smul, schurPowerBasis_apply, smul_eq_mul]
  have hv : ∀ β, F (schurPower β) = (lrCoeff η β α : L) := fun β => by
    rw [← hallPairing_mul_schurPower (L := L) β η α]
    simp only [F, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulRight_apply]
  rw [show hallPairing (expCoeff x b * schurPower η) (schurPower α) = F (expCoeff x b) by
    simp only [F, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulRight_apply]]
  simp only [hF, hv, repr_expCoeff]
  refine finsum_eq_sum_of_support_subset _ fun β hβ => ?_
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  have hne : lrCoeff η β α ≠ 0 := fun h0 => hβ (by simp [h0])
  have := card_add_card_of_lrCoeff_ne_zero hne
  omega

/-- The coordinates of a translated Schur function are the skew Schur functions. -/
theorem repr_translate_schurPower (x : ℕ → L) (α η : YoungDiagram) :
    schurPowerBasis.repr (translate x (schurPower α)) η =
      specializePowerSum x (skewSchur ℚ α η) := by
  classical
  set d := (shiftBy x (schurPower α)).natDegree + α.card + 1 with hd
  rw [← hallPairing_schurPower_left, translate_eq_eval,
    Polynomial.eval_eq_sum_range' (show (shiftBy x (schurPower α)).natDegree < d by omega),
    map_sum, sum_congr rfl fun b _ => by
      rw [one_pow, mul_one, ← hallPairing_expCoeff_mul, hallPairing_expCoeff_mul_schurPower],
    sum_comm, skewSchur_eq_finsum_lrCoeff,
    finsum_eq_sum_of_support_subset _ (s := (finite_setOf_card_le α.card).toFinset) ?_, map_sum]
  · refine sum_congr rfl fun β hβ => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ
    rw [sum_eq_single_of_mem β.card (mem_range.2 (by omega)) fun b _ hb => by
      rw [if_neg hb.symm, zero_mul], if_pos rfl, map_zsmul, zsmul_eq_mul, mul_comm]
  · intro β hβ
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    have hne : lrCoeff η β α ≠ 0 := fun h0 => hβ (by simp [h0])
    have := card_add_card_of_lrCoeff_ne_zero hne
    omega

/-- **The shifted product of two Schur functions.** -/
theorem shiftedPairing_schurPower (x y : ℕ → L) (α β : YoungDiagram) :
    shiftedPairing x y (schurPower α) (schurPower β) =
      ∑ᶠ η, specializePowerSum x (skewSchur ℚ α η) * specializePowerSum y (skewSchur ℚ β η) := by
  classical
  set c := schurPowerBasis.repr (translate x (schurPower α)) with hc
  rw [shiftedPairing, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    ← schurPowerBasis.linearCombination_repr (translate x (schurPower α)),
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
    finsum_eq_sum_of_support_subset _ (s := c.support) fun η hη => ?_]
  · refine sum_congr rfl fun η _ => ?_
    rw [map_smul, LinearMap.smul_apply, schurPowerBasis_apply, hallPairing_schurPower_left,
      repr_translate_schurPower, repr_translate_schurPower, smul_eq_mul]
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, hc, repr_translate_schurPower]
    exact left_ne_zero_of_mul hη

end TopologicalVertex.Continuation
