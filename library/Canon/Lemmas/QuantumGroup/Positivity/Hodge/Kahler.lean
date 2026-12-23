/-
The commutators of a symplectic form, its inverse and a derivative in coordinates.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Fock
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Sl2
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Kähler commutation relations in coordinates

For functions with commuting derivations `D a` along the coordinates, a matrix `A` of functions
gives the wedge `L` with the two-form `∑ A a b dx_a ∧ dx_b`, a matrix `P` the double contraction
`Λ`, and a constant matrix `M` the derivative `d_M = ∑ M c b dx_c ∧ ∂_b`: the exterior derivative
for `M = 1`, the twisted one for a constant complex structure.

If `A` is closed along `M`, `A P = 1/4` and `P` satisfies the Jacobi identity along `M`, then
`(d_M, [Λ, d_M])` is a doublet for `L` and `Λ`.

## Main results

* `HodgeRiemann.Coord.commute_quadWedge_derivOp`: `[L, d_M] = 0`.
* `HodgeRiemann.Coord.commute_quadContract_codiff`: `[Λ, [Λ, d_M]] = 0`.
* `HodgeRiemann.Coord.quadWedge_mul_quadContract`: `[L, Λ]` is the degree, shifted.
* `HodgeRiemann.Coord.derivOp_mul_codiff`: the two Laplacians agree up to sign.
-/

open Finset Module

namespace HodgeRiemann

namespace Coord

variable {σ : Type*} [LinearOrder σ] [Fintype σ] {R : Type*} [CommRing R] [Algebra ℝ R]
  {A P : σ → σ → R} (D : σ → Derivation ℝ R R)

variable (σ) in
/-- Multiplication of all coefficients by a function. -/
noncomputable def coeffMul : R →ₐ[ℝ] End ℝ (Finset σ → R) :=
  AlgHom.mk ((mapCoeff σ).comp (Algebra.lmul ℝ R).toRingHom) fun r => by
    refine LinearMap.ext fun f => funext fun S => ?_
    simp [Algebra.smul_def]

/-- The wedge with the two-form of a matrix. -/
noncomputable def quadWedge (A : σ → σ → R) : End ℝ (Finset σ → R) :=
  ∑ a, ∑ b, coeffMul σ (A a b) * (wedgeOne R a * wedgeOne R b)

/-- The double contraction with a matrix. -/
noncomputable def quadContract (P : σ → σ → R) : End ℝ (Finset σ → R) :=
  ∑ a, ∑ b, coeffMul σ (P a b) * (contract R a * contract R b)

/-- The derivative of forms along a constant matrix. -/
noncomputable def derivOp (M : σ → σ → ℝ) : End ℝ (Finset σ → R) :=
  ∑ b, ∑ c, M c b • (wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R))

/-- The commutator of the contraction with the derivative. -/
noncomputable def codiff (P : σ → σ → R) (M : σ → σ → ℝ) : End ℝ (Finset σ → R) :=
  quadContract P * derivOp D M - derivOp D M * quadContract P

variable (σ R) in
/-- The degree of a form, as an operator. -/
noncomputable def degreeOp : End ℝ (Finset σ → R) :=
  ∑ a, wedgeOne R a * contract R a

omit [Fintype σ] in
theorem commute_coeffMul_wedgeOne (x : R) (a : σ) : Commute (coeffMul σ x) (wedgeOne R a) :=
  commute_mapCoeff_wedgeOne _ a

omit [Fintype σ] in
theorem commute_coeffMul_contract (x : R) (a : σ) : Commute (coeffMul σ x) (contract R a) :=
  commute_mapCoeff_contract _ a

omit [Fintype σ] [LinearOrder σ] in
/-- A derivation against a multiplication. -/
theorem mapCoeff_mul_coeffMul (D : Derivation ℝ R R) (x : R) :
    mapCoeff σ (D : R →ₗ[ℝ] R) * coeffMul σ x =
      coeffMul σ x * mapCoeff σ (D : R →ₗ[ℝ] R) + coeffMul σ (D x) := by
  refine LinearMap.ext fun f => funext fun S => ?_
  simp [coeffMul, mul_comm (f S)]

omit [LinearOrder σ] [Fintype σ] [Algebra ℝ R] in
/-- A product of two elements anticommuting with a third commutes with it. -/
theorem commute_mul_of_anticommute {S : Type*} [Ring S] {x y z : S} (hx : x * z + z * x = 0)
    (hy : y * z + z * y = 0) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left hy, mul_neg, ← mul_assoc,
    eq_neg_of_add_eq_zero_left hx, neg_mul, neg_neg, mul_assoc]

omit [LinearOrder σ] in
/-- A cubic in anticommuting operators with cyclically vanishing coefficients is zero. -/
theorem sum_cubic_eq_zero {x : σ → End ℝ (Finset σ → R)} (hx : ∀ a b, x a * x b + x b * x a = 0)
    {T : σ → σ → σ → R} (hT : ∀ a b c, T a b c + T b c a + T c a b = 0) :
    ∑ a, ∑ b, ∑ c, coeffMul σ (T a b c) * (x a * x b * x c) = 0 := by
  have hcyc : ∀ a b c, x b * x c * x a = x a * x b * x c := fun a b c => by
    rw [(commute_mul_of_anticommute (hx b a) (hx c a)).eq, mul_assoc]
  set S := ∑ a, ∑ b, ∑ c, coeffMul σ (T a b c) * (x a * x b * x c) with hS
  have h1 : S = ∑ a, ∑ b, ∑ c, coeffMul σ (T b c a) * (x a * x b * x c) := by
    rw [hS, sum_comm_cycle]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [hcyc a b c]
  have h2 : S = ∑ a, ∑ b, ∑ c, coeffMul σ (T c a b) * (x a * x b * x c) := by
    rw [h1, sum_comm_cycle]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [hcyc a b c]
  have h3 : S + S + S = 0 := by
    nth_rw 2 [h1]
    nth_rw 2 [h2]
    rw [hS]
    simp [← sum_add_distrib, ← add_mul, ← map_add, hT]
  have h4 : (3 : ℝ) • S = 0 := by rw [← h3]; module
  simpa using h4

omit [Fintype σ] in
/-- A contraction past two wedges. -/
theorem contract_mul_wedge_wedge (c a b : σ) :
    contract R c * (wedgeOne R a * wedgeOne R b) - wedgeOne R a * wedgeOne R b * contract R c =
      (if a = c then wedgeOne R b else 0) - if b = c then wedgeOne R a else 0 := by
  have h1 : contract R c * wedgeOne R a = (if a = c then 1 else 0) - wedgeOne R a * contract R c :=
    eq_sub_of_add_eq' (wedgeOne_mul_contract a c)
  have h2 : contract R c * wedgeOne R b = (if b = c then 1 else 0) - wedgeOne R b * contract R c :=
    eq_sub_of_add_eq' (wedgeOne_mul_contract b c)
  rw [← mul_assoc, h1, sub_mul, mul_assoc (wedgeOne R a), h2, mul_sub]
  split_ifs <;> noncomm_ring

omit [Fintype σ] in
/-- A wedge past two contractions. -/
theorem contract_contract_mul_wedge (a b c : σ) :
    contract R a * contract R b * wedgeOne R c - wedgeOne R c * (contract R a * contract R b) =
      (if c = b then contract R a else 0) - if c = a then contract R b else 0 := by
  have h1 : contract R b * wedgeOne R c = (if c = b then 1 else 0) - wedgeOne R c * contract R b :=
    eq_sub_of_add_eq' (wedgeOne_mul_contract c b)
  have h2 : contract R a * wedgeOne R c = (if c = a then 1 else 0) - wedgeOne R c * contract R a :=
    eq_sub_of_add_eq' (wedgeOne_mul_contract c a)
  rw [mul_assoc, h1, mul_sub, ← mul_assoc, h2, sub_mul]
  split_ifs <;> noncomm_ring

omit [Fintype σ] in
/-- A quadratic monomial of contractions commutes with a contraction. -/
theorem commute_contract_mul_contract (a b c : σ) :
    Commute (contract R a * contract R b) (contract R c) :=
  commute_mul_of_anticommute (contract_mul_contract a c) (contract_mul_contract b c)

omit [Fintype σ] in
/-- A wedge against a quadratic monomial of wedges. -/
theorem commute_wedgeOne_mul_wedgeOne (a b c : σ) :
    Commute (wedgeOne R a * wedgeOne R b) (wedgeOne R c) :=
  commute_mul_of_anticommute (wedgeOne_mul_wedgeOne a c) (wedgeOne_mul_wedgeOne b c)

theorem commute_quadWedge_wedgeOne (A : σ → σ → R) (c : σ) :
    Commute (quadWedge A) (wedgeOne R c) :=
  .sum_left _ _ _ fun a _ => .sum_left _ _ _ fun b _ =>
    (commute_coeffMul_wedgeOne _ c).mul_left (commute_wedgeOne_mul_wedgeOne a b c)

theorem commute_quadContract_contract (P : σ → σ → R) (c : σ) :
    Commute (quadContract P) (contract R c) :=
  .sum_left _ _ _ fun a _ => .sum_left _ _ _ fun b _ =>
    (commute_coeffMul_contract _ c).mul_left (commute_contract_mul_contract a b c)

theorem commute_quadContract_coeffMul (P : σ → σ → R) (x : R) :
    Commute (quadContract P) (coeffMul σ x) :=
  .sum_left _ _ _ fun a _ => .sum_left _ _ _ fun b _ =>
    ((Commute.all _ x).map (coeffMul σ)).mul_left
      ((commute_coeffMul_contract x a).symm.mul_left (commute_coeffMul_contract x b).symm)

theorem commute_quadWedge_coeffMul (A : σ → σ → R) (x : R) :
    Commute (quadWedge A) (coeffMul σ x) :=
  .sum_left _ _ _ fun a _ => .sum_left _ _ _ fun b _ =>
    ((Commute.all _ x).map (coeffMul σ)).mul_left
      ((commute_coeffMul_wedgeOne x a).symm.mul_left (commute_coeffMul_wedgeOne x b).symm)

theorem commute_quadContract_quadContract (P Q : σ → σ → R) :
    Commute (quadContract P) (quadContract Q) :=
  .sum_right _ _ _ fun a _ => .sum_right _ _ _ fun b _ =>
    (commute_quadContract_coeffMul P _).mul_right
      ((commute_quadContract_contract P a).mul_right (commute_quadContract_contract P b))

theorem mapCoeff_mul_quadWedge (D : Derivation ℝ R R) (A : σ → σ → R) :
    mapCoeff σ (D : R →ₗ[ℝ] R) * quadWedge A =
      quadWedge A * mapCoeff σ (D : R →ₗ[ℝ] R) + quadWedge (fun a b => D (A a b)) := by
  simp only [quadWedge, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, mapCoeff_mul_coeffMul, add_mul, mul_assoc,
    ((commute_mapCoeff_wedgeOne _ a).mul_right (commute_mapCoeff_wedgeOne _ b)).eq]
  simp only [mul_assoc]

theorem mapCoeff_mul_quadContract (D : Derivation ℝ R R) (P : σ → σ → R) :
    mapCoeff σ (D : R →ₗ[ℝ] R) * quadContract P =
      quadContract P * mapCoeff σ (D : R →ₗ[ℝ] R) + quadContract (fun a b => D (P a b)) := by
  simp only [quadContract, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, mapCoeff_mul_coeffMul, add_mul, mul_assoc,
    ((commute_mapCoeff_contract _ a).mul_right (commute_mapCoeff_contract _ b)).eq]
  simp only [mul_assoc]

/-- A wedge with a two-form closed along `M` commutes with `d_M`. -/
theorem commute_quadWedge_derivOp {M : σ → σ → ℝ}
    (hA : ∀ a b c, (∑ e, M a e • D e (A b c)) + (∑ e, M b e • D e (A c a)) +
      ∑ e, M c e • D e (A a b) = 0) :
    Commute (quadWedge A) (derivOp D M) := by
  have key : derivOp D M * quadWedge A - quadWedge A * derivOp D M =
      ∑ a, ∑ b, ∑ c, coeffMul σ (∑ e, M a e • D e (A b c)) *
        (wedgeOne R a * wedgeOne R b * wedgeOne R c) := by
    have h : ∀ e a, wedgeOne R a * mapCoeff σ (D e : R →ₗ[ℝ] R) * quadWedge A -
        quadWedge A * (wedgeOne R a * mapCoeff σ (D e : R →ₗ[ℝ] R)) =
          ∑ b, ∑ c, coeffMul σ (D e (A b c)) *
            (wedgeOne R a * wedgeOne R b * wedgeOne R c) := fun e a => by
      rw [mul_assoc, mapCoeff_mul_quadWedge, mul_add, ← mul_assoc, ← mul_assoc,
        (commute_quadWedge_wedgeOne A a).eq, add_sub_cancel_left]
      simp only [quadWedge, mul_sum]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      rw [← mul_assoc, ← (commute_coeffMul_wedgeOne _ a).eq, mul_assoc,
        ← mul_assoc (wedgeOne R a)]
    simp only [derivOp, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_sub_distrib,
      map_sum, map_smul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [sum_comm_cycle]
    refine sum_congr rfl fun e _ => ?_
    refine ((smul_sub (M a e) _ _).symm.trans (congrArg _ (h e a))).trans ?_
    simp only [smul_sum]
  rw [sum_cubic_eq_zero wedgeOne_mul_wedgeOne hA] at key
  exact (sub_eq_zero.1 key).symm

/-- The commutator of the contraction with a wedge, for an antisymmetric matrix. -/
theorem quadContract_mul_wedgeOne (hP : ∀ a b, P b a = -P a b) (c : σ) :
    quadContract P * wedgeOne R c - wedgeOne R c * quadContract P =
      ∑ a, coeffMul σ (2 * P a c) * contract R a := by
  simp only [quadContract, sum_mul, mul_sum, ← sum_sub_distrib]
  have h : ∀ a b, coeffMul σ (P a b) * (contract R a * contract R b) * wedgeOne R c -
      wedgeOne R c * (coeffMul σ (P a b) * (contract R a * contract R b)) =
        (if c = b then coeffMul σ (P a b) * contract R a else 0) -
          if c = a then coeffMul σ (P a b) * contract R b else 0 := fun a b => by
    rw [mul_assoc, ← mul_assoc (wedgeOne R c), ← (commute_coeffMul_wedgeOne _ c).eq,
      mul_assoc (coeffMul σ (P a b)) (wedgeOne R c), ← mul_sub, contract_contract_mul_wedge,
      mul_sub]
    split_ifs <;> simp
  simp only [h, sum_sub_distrib, sum_ite_eq, sum_ite_irrel, mem_univ, if_true, sum_const_zero]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_mul, ← map_sub, hP a c, sub_neg_eq_add, two_mul]

/-- The contraction commutes with its commutator with `d_M` by the Jacobi identity. -/
theorem commute_quadContract_codiff {M : σ → σ → ℝ} (hP : ∀ a b, P b a = -P a b)
    (hJ : ∀ a b c, (∑ e, ∑ f, M f e • (P a f * D e (P b c))) +
      (∑ e, ∑ f, M f e • (P b f * D e (P c a))) +
      ∑ e, ∑ f, M f e • (P c f * D e (P a b)) = 0) :
    Commute (quadContract P) (codiff D P M) := by
  have h : ∀ e f, quadContract P * (quadContract P *
        (wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R)) -
          wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R) * quadContract P) -
      (quadContract P * (wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R)) -
          wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R) * quadContract P) * quadContract P =
      (-4 : ℝ) • ∑ a, ∑ b, ∑ c, coeffMul σ (P a f * D e (P b c)) *
        (contract R a * contract R b * contract R c) := by
    intro e f
    set X := ∑ a, coeffMul σ (2 * P a f) * contract R a with hX
    set Q := quadContract (fun a b => D e (P a b)) with hQ
    have e1 : quadContract P * wedgeOne R f = wedgeOne R f * quadContract P + X := by
      rw [eq_add_of_sub_eq (quadContract_mul_wedgeOne hP f)]; abel
    have e2 := mapCoeff_mul_quadContract (D e) P
    rw [← hQ] at e2
    have e3 : quadContract P * X = X * quadContract P :=
      Commute.sum_right _ _ _ fun a _ =>
        (commute_quadContract_coeffMul P _).mul_right (commute_quadContract_contract P a)
    have e4 : quadContract P * Q = Q * quadContract P := commute_quadContract_quadContract P _
    have e5 : X * Q = (2 : ℝ) • ∑ a, ∑ b, ∑ c, coeffMul σ (P a f * D e (P b c)) *
        (contract R a * contract R b * contract R c) := by
      rw [hX, hQ, quadContract, sum_mul, smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum, smul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_assoc, ← mul_assoc (contract R a), ← (commute_coeffMul_contract _ a).eq,
        mul_assoc (coeffMul σ _) (contract R a), ← mul_assoc, ← map_mul, ← mul_assoc (contract R a),
        mul_assoc (2 : R), ← smul_mul_assoc, ← map_smul, Algebra.smul_def, map_ofNat]
    generalize quadContract P = Λ at *
    generalize mapCoeff σ (D e : R →ₗ[ℝ] R) = d' at *
    have hY : Λ * (wedgeOne R f * d') - wedgeOne R f * d' * Λ = X * d' - wedgeOne R f * Q := by
      rw [← mul_assoc Λ, e1, mul_assoc (wedgeOne R f) d' Λ, e2]
      noncomm_ring
    rw [hY, mul_sub, ← mul_assoc Λ X, e3, sub_mul, mul_assoc X d' Λ, e2,
      ← mul_assoc Λ (wedgeOne R f), e1, add_mul, mul_assoc (wedgeOne R f) Λ Q, e4,
      show X * Λ * d' - (wedgeOne R f * (Q * Λ) + X * Q) -
          (X * (Λ * d' + Q) - wedgeOne R f * Q * Λ) = -(X * Q) - X * Q by noncomm_ring, e5]
    module
  have key : quadContract P * codiff D P M - codiff D P M * quadContract P =
      (-4 : ℝ) • ∑ a, ∑ b, ∑ c, coeffMul σ (∑ e, ∑ f, M f e • (P a f * D e (P b c))) *
        (contract R a * contract R b * contract R c) := by
    have hcd : codiff D P M = ∑ e, ∑ f, M f e •
        (quadContract P * (wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R)) -
          wedgeOne R f * mapCoeff σ (D e : R →ₗ[ℝ] R) * quadContract P) := by
      simp only [codiff, derivOp, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm,
        ← sum_sub_distrib, smul_sub]
    rw [hcd]
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    refine (sum_congr rfl fun e _ => sum_congr rfl fun f _ =>
      (smul_sub (M f e) _ _).symm.trans (congrArg _ (h e f))).trans ?_
    simp only [smul_comm _ (-4 : ℝ), ← smul_sum, map_sum, map_smul, sum_mul, smul_mul_assoc]
    congr 1
    simp only [smul_sum]
    rw [sum_comm_cycle]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm_cycle]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm_cycle]
  rw [sum_cubic_eq_zero contract_mul_contract hJ, smul_zero] at key
  exact sub_eq_zero.1 key

/-- The commutator of the wedge with the contraction is the degree, shifted. -/
theorem quadWedge_mul_quadContract (hA : ∀ a b, A b a = -A a b)
    (hAP : ∀ a b, ∑ c, A a c * P c b = if a = b then algebraMap ℝ R (1 / 4) else 0)
    (hPA : ∀ a b, ∑ c, P a c * A c b = if a = b then algebraMap ℝ R (1 / 4) else 0) :
    quadWedge A * quadContract P - quadContract P * quadWedge A =
      degreeOp σ R - algebraMap ℝ (End ℝ (Finset σ → R)) ((Fintype.card σ : ℝ) / 2) := by
  have hι : ∀ c, contract R c * quadWedge A - quadWedge A * contract R c =
      ∑ b, coeffMul σ (2 * A c b) * wedgeOne R b := fun c => by
    simp only [quadWedge, sum_mul, mul_sum, ← sum_sub_distrib]
    have h : ∀ a b, contract R c * (coeffMul σ (A a b) * (wedgeOne R a * wedgeOne R b)) -
        coeffMul σ (A a b) * (wedgeOne R a * wedgeOne R b) * contract R c =
          (if a = c then coeffMul σ (A a b) * wedgeOne R b else 0) -
            if b = c then coeffMul σ (A a b) * wedgeOne R a else 0 := fun a b => by
      rw [← mul_assoc (contract R c), ← (commute_coeffMul_contract _ c).eq, mul_assoc,
        mul_assoc (coeffMul σ (A a b)) (wedgeOne R a * wedgeOne R b), ← mul_sub,
        contract_mul_wedge_wedge, mul_sub]
      split_ifs <;> simp
    simp only [h, sum_sub_distrib, sum_ite_eq', sum_ite_irrel, mem_univ, if_true, sum_const_zero]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sub_mul, ← map_sub, hA c b, sub_neg_eq_add, two_mul]
  have h : ∀ a b, quadWedge A * (coeffMul σ (P a b) * (contract R a * contract R b)) -
      coeffMul σ (P a b) * (contract R a * contract R b) * quadWedge A =
      -∑ e, (coeffMul σ (2 * (P a b * A a e)) * (wedgeOne R e * contract R b) +
        coeffMul σ (2 * (P a b * A b e)) * (contract R a * wedgeOne R e)) := fun a b => by
    have ha : ∀ e, coeffMul σ (2 * (P a b * A a e)) * (wedgeOne R e * contract R b) =
        coeffMul σ (P a b) * (coeffMul σ (2 * A a e) * wedgeOne R e * contract R b) := fun e => by
      rw [mul_left_comm, map_mul]; noncomm_ring
    have hb : ∀ e, coeffMul σ (2 * (P a b * A b e)) * (contract R a * wedgeOne R e) =
        coeffMul σ (P a b) * (contract R a * (coeffMul σ (2 * A b e) * wedgeOne R e)) := fun e => by
      rw [mul_left_comm, map_mul, ← mul_assoc (contract R a), ← (commute_coeffMul_contract _ a).eq]
      noncomm_ring
    simp only [ha, hb, ← mul_add, sum_add_distrib, ← mul_sum, ← sum_mul, ← hι]
    rw [← mul_assoc (quadWedge A), (commute_quadWedge_coeffMul A _).eq]
    simp only [mul_sub, sub_mul, mul_add, mul_assoc, neg_sub, neg_add]
    abel
  have hPA' : ∀ a e, ∑ b, 2 * (P a b * A b e) =
      if a = e then algebraMap ℝ R (1 / 2) else 0 := fun a e => by
    rw [← mul_sum, hPA]
    split_ifs <;> simp [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num
  have hAP' : ∀ b e, ∑ a, 2 * (P a b * A a e) =
      if b = e then -algebraMap ℝ R (1 / 2) else 0 := fun b e => by
    have : ∀ a, 2 * (P a b * A a e) = -(2 * (A e a * P a b)) := fun a => by rw [hA e a]; ring
    simp only [this, sum_neg_distrib, ← mul_sum, hAP, eq_comm (a := e)]
    split_ifs <;> simp [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num
  conv_lhs => simp only [quadContract, mul_sum, sum_mul, ← sum_sub_distrib, h]
  simp only [sum_neg_distrib, sum_add_distrib]
  have t1 : ∑ a, ∑ b, ∑ e, coeffMul σ (2 * (P a b * A a e)) * (wedgeOne R e * contract R b) =
      (-(1 / 2) : ℝ) • degreeOp σ R := by
    rw [sum_comm, degreeOp, smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, hAP', apply_ite (coeffMul σ), map_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, ← map_neg, AlgHom.commutes, ← Algebra.smul_def]
  have t2 : ∑ a, ∑ b, ∑ e, coeffMul σ (2 * (P a b * A b e)) * (contract R a * wedgeOne R e) =
      ((1 / 2 : ℝ)) • ((Fintype.card σ : ℝ) • 1 - degreeOp σ R) := by
    have : (Fintype.card σ : ℝ) • (1 : End ℝ (Finset σ → R)) - degreeOp σ R =
        ∑ a, contract R a * wedgeOne R a := by
      have hw : ∀ a : σ, contract R a * wedgeOne R a = 1 - wedgeOne R a * contract R a :=
          fun a => by
        rw [eq_sub_iff_add_eq, add_comm (contract R a * _), wedgeOne_mul_contract, if_pos rfl]
      simp only [hw, sum_sub_distrib, sum_const, card_univ, degreeOp, Nat.cast_smul_eq_nsmul]
    rw [this, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, ← map_sum, hPA', apply_ite (coeffMul σ), map_zero, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, AlgHom.commutes, ← Algebra.smul_def]
  rw [t1, t2, Algebra.algebraMap_eq_smul_one]
  module

/-- The degree raises by one under `d_M`. -/
theorem degreeOp_mul_derivOp (M : σ → σ → ℝ) :
    degreeOp σ R * derivOp D M - derivOp D M * degreeOp σ R = derivOp D M := by
  have h : ∀ b c, degreeOp σ R * (wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R)) -
      wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R) * degreeOp σ R =
        wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R) := fun b c => by
    have hD : Commute (mapCoeff σ (D b : R →ₗ[ℝ] R)) (degreeOp σ R) :=
      .sum_right _ _ _ fun a _ =>
        (commute_mapCoeff_wedgeOne _ a).mul_right (commute_mapCoeff_contract _ a)
    have he : degreeOp σ R * wedgeOne R c - wedgeOne R c * degreeOp σ R = wedgeOne R c := by
      simp only [degreeOp, sum_mul, mul_sum, ← sum_sub_distrib]
      have h1 : ∀ a, wedgeOne R a * contract R a * wedgeOne R c -
          wedgeOne R c * (wedgeOne R a * contract R a) = if a = c then wedgeOne R c else 0 :=
        fun a => by
        have e1 : contract R a * wedgeOne R c =
            (if c = a then 1 else 0) - wedgeOne R c * contract R a :=
          eq_sub_of_add_eq' (wedgeOne_mul_contract (R := R) c a)
        have e2 : wedgeOne R a * wedgeOne R c + wedgeOne R c * wedgeOne R a = 0 :=
          wedgeOne_mul_wedgeOne a c
        rw [mul_assoc, e1, mul_sub, ← mul_assoc, ← mul_assoc, sub_sub, ← add_mul, e2, zero_mul,
          sub_zero]
        rcases eq_or_ne a c with rfl | hac
        · rw [if_pos rfl, if_pos rfl, mul_one]
        · rw [if_neg hac.symm, if_neg hac, mul_zero]
      simp only [h1, sum_ite_eq', mem_univ, if_true]
    rw [mul_assoc, hD.eq, ← mul_assoc, ← mul_assoc, ← sub_mul, he]
  simp only [derivOp, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    (smul_sub _ _ _).symm.trans (congrArg _ (h b c))

/-- Derivatives along constant matrices anticommute. -/
theorem derivOp_mul_derivOp (hD : ∀ a b x, D a (D b x) = D b (D a x)) (M M' : σ → σ → ℝ) :
    derivOp D M * derivOp D M' + derivOp D M' * derivOp D M = 0 := by
  have h : ∀ b c b' c', wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R) *
      (wedgeOne R c' * mapCoeff σ (D b' : R →ₗ[ℝ] R)) +
      wedgeOne R c' * mapCoeff σ (D b' : R →ₗ[ℝ] R) *
      (wedgeOne R c * mapCoeff σ (D b : R →ₗ[ℝ] R)) = 0 := fun b c b' c' => by
    have hc : mapCoeff σ (D b : R →ₗ[ℝ] R) * mapCoeff σ (D b' : R →ₗ[ℝ] R) =
        mapCoeff σ (D b' : R →ₗ[ℝ] R) * mapCoeff σ (D b : R →ₗ[ℝ] R) :=
      LinearMap.ext fun f => funext fun S => hD b b' (f S)
    rw [(commute_mapCoeff_wedgeOne _ c').mul_mul_mul_comm,
      (commute_mapCoeff_wedgeOne _ c).mul_mul_mul_comm, hc, ← add_mul, wedgeOne_mul_wedgeOne,
      zero_mul]
  have hM : ∀ N : σ → σ → ℝ, derivOp D N =
      ∑ p : σ × σ, N p.2 p.1 • (wedgeOne R p.2 * mapCoeff σ (D p.1 : R →ₗ[ℝ] R)) := fun N => by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hM M, hM M', sum_mul_sum, sum_mul_sum, sum_comm (γ := σ × σ), ← sum_add_distrib]
  refine sum_eq_zero fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun q _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (M' p.2 p.1), ← smul_add, h, smul_zero]

theorem quadWedge_pow_eq_zero (A : σ → σ → R) : quadWedge A ^ (Fintype.card σ + 1) = 0 := by
  have h : ∀ k (f : Finset σ → R) (S : Finset σ), #(S) < 2 * k → (quadWedge A ^ k) f S = 0 := by
    intro k
    induction k with
    | zero => intro f S hS; omega
    | succ k ih =>
      intro f S hS
      rw [pow_succ', End.mul_apply]
      have h0 : ∀ a b, a ∈ S → b ∈ S.erase a →
          (quadWedge A ^ k) f ((S.erase a).erase b) = 0 := fun a b ha hb => ih f _ (by
        have := card_erase_add_one ha
        have := card_erase_add_one hb
        omega)
      generalize (quadWedge A ^ k) f = g at h0 ⊢
      simp only [quadWedge, LinearMap.sum_apply, Finset.sum_apply]
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : a ∈ S
      · by_cases hb : b ∈ S.erase a
        · simp [coeffMul, wedgeOne_apply, ha, (mem_erase.1 hb).2, (mem_erase.1 hb).1, h0 a b ha hb]
        · simp [coeffMul, wedgeOne_apply, ha, hb]
      · simp [coeffMul, wedgeOne_apply, ha]
  exact LinearMap.ext fun f => funext fun S => h _ f S (by have := S.card_le_univ; omega)

theorem isNilpotent_quadWedge (A : σ → σ → R) : IsNilpotent (quadWedge A) :=
  ⟨_, quadWedge_pow_eq_zero A⟩

theorem quadContract_pow_eq_zero (P : σ → σ → R) :
    quadContract P ^ (Fintype.card σ + 1) = 0 := by
  have h : ∀ k (f : Finset σ → R) (S : Finset σ), Fintype.card σ < #(S) + 2 * k →
      (quadContract P ^ k) f S = 0 := by
    intro k
    induction k with
    | zero => intro f S hS; have := S.card_le_univ; omega
    | succ k ih =>
      intro f S hS
      rw [pow_succ', End.mul_apply]
      have h0 : ∀ a b, a ∉ S → b ∉ insert a S →
          (quadContract P ^ k) f (insert b (insert a S)) = 0 := fun a b ha hb =>
        ih f _ (by rw [card_insert_of_notMem hb, card_insert_of_notMem ha]; omega)
      generalize (quadContract P ^ k) f = g at h0 ⊢
      simp only [quadContract, LinearMap.sum_apply, Finset.sum_apply]
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
      by_cases ha : a ∈ S
      · simp [coeffMul, contract_apply, ha]
      · by_cases hb : b ∈ insert a S
        · simp [coeffMul, contract_apply, ha, hb]
        · simp [coeffMul, contract_apply, ha, hb, h0 a b ha hb]
  exact LinearMap.ext fun f => funext fun S => h _ f S (by omega)

theorem isNilpotent_quadContract (P : σ → σ → R) : IsNilpotent (quadContract P) :=
  ⟨_, quadContract_pow_eq_zero P⟩

/-- Operators are a `ℚ`-algebra through `ℝ`. -/
noncomputable local instance ratAlgebraEnd : Algebra ℚ (End ℝ (Finset σ → R)) :=
  ((algebraMap ℝ (End ℝ (Finset σ → R))).comp (Rat.castHom ℝ)).toAlgebra' fun c x =>
    Algebra.commutes (c : ℝ) x

/-- The element `exp L * exp (-Λ) * exp L`, the reflection of the pair `(L, Λ)`. -/
noncomputable def reflection (A P : σ → σ → R) : End ℝ (Finset σ → R) :=
  IsNilpotent.exp (quadWedge A) * IsNilpotent.exp (-quadContract P) *
    IsNilpotent.exp (quadWedge A)

omit [Fintype σ] [LinearOrder σ] in
/-- An exponential as a real combination of powers. -/
theorem exp_eq_sum_real {X : End ℝ (Finset σ → R)} {n : ℕ} (h : X ^ n = 0) :
    IsNilpotent.exp X = ∑ i ∈ range n, (i.factorial : ℝ)⁻¹ • X ^ i := by
  rw [IsNilpotent.exp_eq_sum h]
  refine sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  change algebraMap ℝ _ (((i.factorial : ℚ)⁻¹ : ℚ) : ℝ) * _ = _
  rw [Rat.cast_inv, Rat.cast_natCast]

omit [LinearOrder σ] [Fintype σ] in
/-- A power of the negative of a nilpotent element is zero with it. -/
theorem neg_pow_eq_zero {S : Type*} [Ring S] {x : S} {n : ℕ} (h : x ^ n = 0) : (-x) ^ n = 0 := by
  rw [neg_pow, h, mul_zero]

section Map

variable {R' : Type*} [CommRing R'] [Algebra ℝ R'] (φ : R →ₐ[ℝ] R')

variable (σ) in
/-- A map of algebras applied to every coefficient. -/
def mapHom : (Finset σ → R) →ₗ[ℝ] (Finset σ → R') where
  toFun f S := φ (f S)
  map_add' _ _ := funext fun _ => map_add φ _ _
  map_smul' _ _ := funext fun _ => map_smul φ _ _

omit [Fintype σ] in
theorem mapHom_wedgeOne (a : σ) (f : Finset σ → R) :
    mapHom σ φ (wedgeOne R a f) = wedgeOne R' a (mapHom σ φ f) := by
  ext S
  by_cases h : a ∈ S <;> simp [mapHom, wedgeOne_apply, h]

omit [Fintype σ] in
theorem mapHom_contract (a : σ) (f : Finset σ → R) :
    mapHom σ φ (contract R a f) = contract R' a (mapHom σ φ f) := by
  ext S
  by_cases h : a ∈ S <;> simp [mapHom, contract_apply, h]

theorem mapHom_quadWedge (A : σ → σ → R) (f : Finset σ → R) :
    mapHom σ φ (quadWedge A f) = quadWedge (fun a b => φ (A a b)) (mapHom σ φ f) := by
  simp only [quadWedge, LinearMap.sum_apply, map_sum, End.mul_apply, ← mapHom_wedgeOne]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ext S
  simp [mapHom, coeffMul]

theorem mapHom_quadContract (P : σ → σ → R) (f : Finset σ → R) :
    mapHom σ φ (quadContract P f) = quadContract (fun a b => φ (P a b)) (mapHom σ φ f) := by
  simp only [quadContract, LinearMap.sum_apply, map_sum, End.mul_apply, ← mapHom_contract]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ext S
  simp [mapHom, coeffMul]

omit [LinearOrder σ] [Fintype σ] in
/-- Intertwined operators have intertwined exponentials. -/
theorem intertwine_exp {σ' : Type*} {R₁ : Type*} [CommRing R₁] [Algebra ℝ R₁]
    {G : (Finset σ → R) →ₗ[ℝ] (Finset σ' → R₁)} {X : End ℝ (Finset σ → R)}
    {Y : End ℝ (Finset σ' → R₁)} (h : ∀ f, G (X f) = Y (G f)) {n : ℕ}
    (hX : X ^ n = 0) (hY : Y ^ n = 0) (f : Finset σ → R) :
    G (IsNilpotent.exp X f) = IsNilpotent.exp Y (G f) := by
  have hp : ∀ i f, G ((X ^ i) f) = (Y ^ i) (G f) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro f; simp only [pow_succ, End.mul_apply, ih, h]
  simp [exp_eq_sum_real hX, exp_eq_sum_real hY, hp]

theorem mapHom_reflection (A P : σ → σ → R) (f : Finset σ → R) :
    mapHom σ φ (reflection A P f) =
      reflection (fun a b => φ (A a b)) (fun a b => φ (P a b)) (mapHom σ φ f) := by
  have hL := intertwine_exp (mapHom_quadWedge φ A) (quadWedge_pow_eq_zero A)
    (quadWedge_pow_eq_zero fun a b => φ (A a b))
  have hΛ : ∀ f, mapHom σ φ (IsNilpotent.exp (-quadContract P) f) =
      IsNilpotent.exp (-quadContract fun a b => φ (P a b)) (mapHom σ φ f) :=
    intertwine_exp (n := Fintype.card σ + 1)
      (fun f => by rw [LinearMap.neg_apply, map_neg, mapHom_quadContract, LinearMap.neg_apply])
      (neg_pow_eq_zero (quadContract_pow_eq_zero _))
      (neg_pow_eq_zero (quadContract_pow_eq_zero _))
  simp only [reflection, End.mul_apply, hL, hΛ]

end Map

section Doublet

variable {M : σ → σ → ℝ} (hA : ∀ a b, A b a = -A a b) (hP : ∀ a b, P b a = -P a b)
  (hAP : ∀ a b, ∑ c, A a c * P c b = if a = b then algebraMap ℝ R (1 / 4) else 0)
  (hPA : ∀ a b, ∑ c, P a c * A c b = if a = b then algebraMap ℝ R (1 / 4) else 0)
  (hdA : ∀ a b c, (∑ e, M a e • D e (A b c)) + (∑ e, M b e • D e (A c a)) +
    ∑ e, M c e • D e (A a b) = 0)
  (hJ : ∀ a b c, (∑ e, ∑ f, M f e • (P a f * D e (P b c))) +
    (∑ e, ∑ f, M f e • (P b f * D e (P c a))) +
    ∑ e, ∑ f, M f e • (P c f * D e (P a b)) = 0)

include hA hAP hPA hdA in
/-- The wedge raises the codifferential back to the derivative. -/
theorem quadWedge_mul_codiff :
    quadWedge A * codiff D P M = codiff D P M * quadWedge A + derivOp D M := by
  have hLd := (commute_quadWedge_derivOp D hdA).eq
  have hH := quadWedge_mul_quadContract hA hAP hPA
  have hd := degreeOp_mul_derivOp D M
  have hc := Algebra.commutes ((Fintype.card σ : ℝ) / 2) (derivOp D M)
  simp only [codiff] at *
  generalize quadWedge A = L at *
  generalize quadContract P = Λ at *
  generalize derivOp D M = d at *
  generalize algebraMap ℝ (End ℝ (Finset σ → R)) ((Fintype.card σ : ℝ) / 2) = c at *
  rw [← sub_eq_iff_eq_add']
  calc L * (Λ * d - d * Λ) - (Λ * d - d * Λ) * L
      = (L * Λ - Λ * L) * d - d * (L * Λ - Λ * L) + (Λ * (L * d - d * L) + (d * L - L * d) * Λ)
        := by simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = d := by
      rw [hH, hLd, sub_self, sub_mul, mul_sub, hc, sub_sub_sub_cancel_right, hd]
      simp

include hA hP hAP hPA hdA hJ in
/-- The reflection carries `[Λ, d_M]` to `d_M`. -/
theorem reflection_mul_codiff : reflection A P * codiff D P M = derivOp D M * reflection A P :=
  reflection_mul_lower (isNilpotent_quadWedge A) (isNilpotent_quadContract P)
    (commute_quadWedge_derivOp D hdA) (by rw [codiff]; abel)
    (commute_quadContract_codiff D hP hJ) (quadWedge_mul_codiff D hA hAP hPA hdA)

end Doublet

omit [LinearOrder σ] in
/-- The inverse of a matrix closed along `M` satisfies the Jacobi identity along `M`. -/
theorem jacobi_of_closed {M : σ → σ → ℝ} (hP : ∀ a b, P b a = -P a b)
    [DecidableEq σ]
    (hAP : ∀ a b, ∑ c, A a c * P c b = if a = b then algebraMap ℝ R (1 / 4) else 0)
    (hPA : ∀ a b, ∑ c, P a c * A c b = if a = b then algebraMap ℝ R (1 / 4) else 0)
    (hdA : ∀ a b c, (∑ e, M a e • D e (A b c)) + (∑ e, M b e • D e (A c a)) +
      ∑ e, M c e • D e (A a b) = 0) (a b c : σ) :
    (∑ e, ∑ f, M f e • (P a f * D e (P b c))) + (∑ e, ∑ f, M f e • (P b f * D e (P c a))) +
      ∑ e, ∑ f, M f e • (P c f * D e (P a b)) = 0 := by
  have h4 : (4 : R) * algebraMap ℝ R (1 / 4) = 1 := by
    rw [← map_ofNat (algebraMap ℝ R) 4, ← map_mul]
    norm_num
  have hDP : ∀ e b c, D e (P b c) = 4 * ∑ p, ∑ q, P b p * (P c q * D e (A p q)) := by
    intro e b c
    have hrow : ∀ q, ∑ p, D e (P b p) * A p q = -∑ p, P b p * D e (A p q) := fun q => by
      have h := congrArg (D e) (hPA b q)
      rw [map_sum, apply_ite (D e), Derivation.map_algebraMap, map_zero, ite_self] at h
      simp only [Derivation.leibniz, smul_eq_mul, sum_add_distrib] at h
      rw [← eq_neg_iff_add_eq_zero.2 (by rw [← h, add_comm])]
      simp only [mul_comm (D e (P b _))]
    calc D e (P b c) = 4 * ∑ p, D e (P b p) * ∑ q, A p q * P q c := by
          simp only [hAP, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, ← mul_assoc,
            mul_comm (4 : R) (D e (P b c))]
          rw [mul_assoc, h4, mul_one]
      _ = 4 * ∑ q, (∑ p, D e (P b p) * A p q) * P q c := by
          simp only [mul_sum, sum_mul, mul_assoc]
          rw [sum_comm]
      _ = _ := by
          simp only [hrow, hP c, neg_mul_neg, sum_mul]
          congr 1
          rw [sum_comm]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have hT : ∀ a b c, (∑ e, ∑ f, M f e • (P a f * D e (P b c))) =
      4 * ∑ f, ∑ p, ∑ q, P a f * P b p * P c q * ∑ e, M f e • D e (A p q) := by
    intro a b c
    simp only [hDP, mul_sum, smul_sum, mul_smul_comm]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun e _ => congrArg _ (by ring)
  rw [hT a b c, hT b c a, hT c a b, ← mul_add, ← mul_add]
  conv_lhs =>
    enter [2, 1, 2]
    rw [sum_comm_cycle]
  conv_lhs =>
    enter [2, 2]
    rw [sum_comm_cycle, sum_comm_cycle]
  simp only [← sum_add_distrib]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun f _ => sum_eq_zero fun p _ =>
    sum_eq_zero fun q _ => ?_)
  linear_combination (P a f * P b p * P c q) * hdA f p q

/-- The Laplacians of two anticommuting derivatives, built with the crossed codifferentials, are
opposite. -/
theorem derivOp_mul_codiff (hD : ∀ a b x, D a (D b x) = D b (D a x)) (P : σ → σ → R)
    (M M' : σ → σ → ℝ) :
    derivOp D M * codiff D P M' + codiff D P M' * derivOp D M =
      -(derivOp D M' * codiff D P M + codiff D P M * derivOp D M') :=
  commutator_anticommutator (Λ := quadContract P) (derivOp_mul_derivOp D hD M M')
    (by rw [codiff]; abel) (by rw [codiff]; abel)

end Coord

end HodgeRiemann
