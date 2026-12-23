/-
Contractions of Clifford generators with tensors of curvature type.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Clifford contractions

For elements `γ a` of a real algebra with `γ a * γ b + γ b * γ a = -2 δ a b`:

* `Riemannian.Weitzenbock.two_smul_sum_mul`: a sum `∑ γ a γ b • X a b` splits into the part
  antisymmetric in `X` and minus the trace of `X`.
* `Riemannian.Weitzenbock.lie_quadratic`: the commutator of `∑ R c d γ c γ d` with a generator.
* `Riemannian.Weitzenbock.sum_curvature_contraction`: for a tensor with the symmetries of a
  curvature tensor the full contraction `∑ R a b c d γ a γ b γ c γ d` is `-2 ∑ R a b a b`.
-/

open Finset

namespace Riemannian

namespace Weitzenbock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A]

/-- The relations of Clifford generators with squares `-1`. -/
def IsClifford (γ : ι → A) : Prop :=
  ∀ a b, γ a * γ b + γ b * γ a = (if a = b then (-2 : ℝ) else 0) • (1 : A)

variable {γ : ι → A}

omit [Fintype ι] in
/-- Moving a generator past another. -/
theorem IsClifford.swap (h : IsClifford γ) (a b : ι) :
    γ a * γ b = (if a = b then (-2 : ℝ) else 0) • (1 : A) - γ b * γ a :=
  eq_sub_of_add_eq (h a b)

/-- The double of a contraction of two generators with elements acting on a module. -/
theorem two_smul_sum_mul (h : IsClifford γ) {M : Type*} [AddCommGroup M] [Module A M]
    [Module ℝ M] [IsScalarTower ℝ A M] (X : ι → ι → M) :
    (2 : ℝ) • ∑ a, ∑ b, (γ a * γ b) • X a b =
      (∑ a, ∑ b, (γ a * γ b) • (X a b - X b a)) - (2 : ℝ) • ∑ a, X a a := by
  have h1 : ∑ a, ∑ b, (γ a * γ b) • X b a = ∑ a, ∑ b, (γ b * γ a) • X a b := Finset.sum_comm
  have h2 : ∑ a, ∑ b, (γ b * γ a) • X a b =
      (-(2 : ℝ)) • (∑ a, X a a) - ∑ a, ∑ b, (γ a * γ b) • X a b := by
    have hs : ∀ a b, (γ b * γ a) • X a b =
        (if a = b then (-2 : ℝ) • X a b else 0) - (γ a * γ b) • X a b := by
      intro a b
      rw [h.swap b a, sub_smul, smul_assoc, one_smul]
      by_cases hab : a = b <;> simp [hab, Ne.symm]
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  module

omit [Fintype ι] in
/-- The commutator of a product of two generators with a third. -/
theorem IsClifford.commutator (h : IsClifford γ) (c d e : ι) :
    γ c * γ d * γ e - γ e * (γ c * γ d) =
      (if d = e then (-2 : ℝ) else 0) • γ c - (if c = e then (-2 : ℝ) else 0) • γ d := by
  have h1 : γ c * γ d * γ e - γ e * (γ c * γ d) =
      γ c * (γ d * γ e + γ e * γ d) - (γ c * γ e + γ e * γ c) * γ d := by noncomm_ring
  rw [h1, h d e, h c e, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The commutator of a quarter of a skew quadratic expression with a generator. -/
theorem lie_quadratic (h : IsClifford γ) (R : ι → ι → ℝ) (hR : ∀ c d, R c d = -R d c) (e : ι) :
    ((1 / 4 : ℝ) • ∑ c, ∑ d, R c d • (γ c * γ d)) * γ e -
        γ e * ((1 / 4 : ℝ) • ∑ c, ∑ d, R c d • (γ c * γ d)) = ∑ d, R e d • γ d := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, h.commutator]
  simp only [smul_sub, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (γ := ι)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hR d e]
  module

omit [Fintype ι] [DecidableEq ι] in
/-- A tensor with the two skew symmetries and the Bianchi identity is symmetric in its pairs. -/
theorem pair_symm (R : ι → ι → ι → ι → ℝ) (h12 : ∀ a b c d, R a b c d = -R b a c d)
    (h34 : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0) (a b c d : ι) :
    R a b c d = R c d a b := by
  linarith [hB a b c d, hB b c d a, hB c d a b, hB d a b c, h12 a b c d, h12 b c a d,
    h12 c a b d, h34 b c d a, h34 c d b a, h34 d b c a, h12 c d a b, h34 c d a b,
    h34 d a c b, h34 a c d b, h12 d a b c, h34 a b d c, h34 b d a c, h12 a c d b,
    h12 b d c a, h34 c a b d, h12 d b c a, h12 a c b d, h34 a c b d, h12 b d a c]

/-- The contraction of three generators with the first three indices of a tensor satisfying
the Bianchi identity. -/
theorem sum_triple_contraction (h : IsClifford γ) (R : ι → ι → ι → ι → ℝ)
    (h12 : ∀ a b c d, R a b c d = -R b a c d)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0) (d : ι) :
    ∑ a, ∑ b, ∑ c, R a b c d • (γ a * γ b * γ c) = (2 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by
  let δ : ι → ι → ℝ := fun a b => if a = b then (-2 : ℝ) else 0
  have e1 : ∀ a b c, γ b * γ c * γ a = γ a * γ b * γ c + δ c a • γ b - δ a b • γ c := by
    intro a b c
    have h1 : γ b * γ c * γ a = γ a * γ b * γ c + γ b * (γ c * γ a + γ a * γ c)
        - (γ a * γ b + γ b * γ a) * γ c := by noncomm_ring
    rw [h1, h c a, h a b, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have e2 : ∀ a b c, γ c * γ a * γ b = γ a * γ b * γ c + δ c a • γ b - δ b c • γ a := by
    intro a b c
    have h1 : γ c * γ a * γ b = γ a * γ b * γ c + (γ c * γ a + γ a * γ c) * γ b
        - γ a * (γ c * γ b + γ b * γ c) := by noncomm_ring
    rw [h1, h c a, add_comm (γ c * γ b), h b c, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  set T := ∑ a, ∑ b, ∑ c, R a b c d • (γ a * γ b * γ c) with hT
  have hcyc : ∀ F : ι → ι → ι → A,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ b, ∑ c, F b c a := fun F => by
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have r1 : T = ∑ a, ∑ b, ∑ c, R b c a d • (γ b * γ c * γ a) :=
    hcyc fun a b c => R a b c d • (γ a * γ b * γ c)
  have r2 : T = ∑ a, ∑ b, ∑ c, R c a b d • (γ c * γ a * γ b) :=
    r1.trans (hcyc fun a b c => R b c a d • (γ b * γ c * γ a))
  have hsum : (3 : ℝ) • T = ∑ a, ∑ b, ∑ c,
      (R b c a d • (δ c a • γ b) - R b c a d • (δ a b • γ c) +
        (R c a b d • (δ c a • γ b) - R c a b d • (δ b c • γ a))) := by
    have h3 : (3 : ℝ) • T = (∑ a, ∑ b, ∑ c, R a b c d • (γ a * γ b * γ c)) +
        (∑ a, ∑ b, ∑ c, R b c a d • (γ b * γ c * γ a)) +
        ∑ a, ∑ b, ∑ c, R c a b d • (γ c * γ a * γ b) := by
      rw [← r1, ← r2, ← hT]
      module
    rw [h3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [e1 a b c, e2 a b c]
    have hb : R a b c d = -R b c a d - R c a b d := by linarith [hB a b c d]
    rw [hb]
    module
  have hρ : ∀ x y, R x y y d = -R y x y d := fun x y => h12 x y y d
  have hzero : ∀ x y, R x x y d = 0 := fun x y => by linarith [h12 x x y d]
  have s1 : ∑ a, ∑ b, ∑ c, R b c a d • (δ c a • γ b) =
      (2 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [δ, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hρ b, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by module
  have s2 : ∑ a, ∑ b, ∑ c, R b c a d • (δ a b • γ c) =
      (-2 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [δ, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by module
  have s3 : ∑ a, ∑ b, ∑ c, R c a b d • (δ c a • γ b) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [δ, hzero]
  have s4 : ∑ a, ∑ b, ∑ c, R c a b d • (δ b c • γ a) =
      (-2 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [δ, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by module
  have h6 : (3 : ℝ) • T = (6 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by
    rw [hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3, s4]
    module
  calc T = (1 / 3 : ℝ) • ((3 : ℝ) • T) := by module
    _ = (2 : ℝ) • ∑ b, (∑ a, R a b a d) • γ b := by rw [h6]; module

/-- The full contraction of a curvature tensor with four generators is a scalar. -/
theorem sum_curvature_contraction (h : IsClifford γ) (R : ι → ι → ι → ι → ℝ)
    (h12 : ∀ a b c d, R a b c d = -R b a c d)
    (h34 : ∀ a b c d, R a b c d = -R a b d c)
    (hB : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, R a b c d • (γ a * γ b * (γ c * γ d)) =
      (-2 * ∑ a, ∑ b, R a b a b) • (1 : A) := by
  let ρ : ι → ι → ℝ := fun b d => ∑ a, R a b a d
  have hρ : ∀ b d, ρ b d = ρ d b := fun b d =>
    Finset.sum_congr rfl fun a _ => pair_symm R h12 h34 hB a b a d
  have h0 : ∑ a, ∑ b, ∑ c, ∑ d, R a b c d • (γ a * γ b * (γ c * γ d)) =
      ∑ d, (∑ a, ∑ b, ∑ c, R a b c d • (γ a * γ b * γ c)) * γ d := by
    simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [h0]
  simp only [sum_triple_contraction h R h12 hB, smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum]
  have h1 : ∑ d, ∑ b, ρ b d • (γ b * γ d) = ∑ d, ∑ b, ρ b d • (γ d * γ b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hρ]
  have h2 : (2 : ℝ) • ∑ d, ∑ b, ρ b d • (γ b * γ d) = (-2 * ∑ b, ρ b b) • (1 : A) := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    simp only [← Finset.sum_add_distrib, ← smul_add, h _ _, ite_smul, zero_smul]
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [smul_ite, smul_smul, mul_comm]
  rw [h2]
  congr 2
  exact Finset.sum_comm

end Weitzenbock

end Riemannian
