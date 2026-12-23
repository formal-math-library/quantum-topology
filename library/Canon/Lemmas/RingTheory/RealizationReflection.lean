import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The simple reflections of a realization acting on the polynomial functions

Let `P` be a realization of a Coxeter system over `k` on `h`, let `R` be the symmetric algebra of
the dual of `h`, the polynomial functions on `h`, graded with the linear forms in degree two, and
let `s` be a simple reflection. The action of `s` on `R` is an involution of graded algebras; it
sends the root `α_s` to `-α_s`; every `r - s r` is a multiple of `α_s`; and over a domain in which
`2` is not zero `α_s` is not a zero divisor.
-/

open Module

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The simple reflection `s` sends the linear form `γ` to `γ - γ(α_s^∨) α_s`. -/
theorem polynomialAction_simple_ι (s : B) (γ : Dual k h) :
    P.polynomialAction cs (cs.simple s) (SymmetricAlgebra.ι k (Dual k h) γ) =
      SymmetricAlgebra.ι k (Dual k h) γ -
        γ (P.coroot s) • SymmetricAlgebra.ι k (Dual k h) (P.root s) := by
  rw [polynomialAction_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    Representation.dual_apply, CoxeterSystem.inv_simple, representation_simple, ← map_smul,
    ← map_sub]
  congr 1
  refine LinearMap.ext fun v => ?_
  rw [Module.Dual.transpose_apply, LinearMap.comp_apply, preReflection_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The action of a simple reflection on the polynomial functions is an involution. -/
theorem polynomialAction_simple_simple (s : B) (r : SymmetricAlgebra k (Dual k h)) :
    P.polynomialAction cs (cs.simple s) (P.polynomialAction cs (cs.simple s) r) = r := by
  have h1 : P.polynomialAction cs (cs.simple s) * P.polynomialAction cs (cs.simple s) = 1 := by
    rw [← map_mul, cs.simple_mul_simple_self, map_one]
  exact congrArg (fun e : SymmetricAlgebra k (Dual k h) ≃ₐ[k] SymmetricAlgebra k (Dual k h) => e r)
    h1

/-- The simple reflection `s` sends its root `α_s` to `-α_s`. -/
theorem polynomialAction_simple_root (s : B) :
    P.polynomialAction cs (cs.simple s) (SymmetricAlgebra.ι k (Dual k h) (P.root s)) =
      -SymmetricAlgebra.ι k (Dual k h) (P.root s) := by
  rw [polynomialAction_simple_ι, P.root_coroot, two_smul]
  abel

/-- The root `α_s` divides `r - s r` for every polynomial function `r`. -/
theorem root_dvd_sub_polynomialAction_simple (s : B) (r : SymmetricAlgebra k (Dual k h)) :
    SymmetricAlgebra.ι k (Dual k h) (P.root s) ∣ r - P.polynomialAction cs (cs.simple s) r := by
  induction r using SymmetricAlgebra.induction with
  | algebraMap c => rw [AlgEquiv.commutes, sub_self]; exact dvd_zero _
  | ι γ =>
    rw [polynomialAction_simple_ι, sub_sub_cancel, Algebra.smul_def]
    exact Dvd.intro_left _ rfl
  | mul a b ha hb =>
    have e : a * b - P.polynomialAction cs (cs.simple s) (a * b) =
        (a - P.polynomialAction cs (cs.simple s) a) * b +
          P.polynomialAction cs (cs.simple s) a * (b - P.polynomialAction cs (cs.simple s) b) := by
      rw [map_mul]; ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right ha _) (Dvd.dvd.mul_left hb _)
  | add a b ha hb =>
    have e : a + b - P.polynomialAction cs (cs.simple s) (a + b) =
        (a - P.polynomialAction cs (cs.simple s) a) +
          (b - P.polynomialAction cs (cs.simple s) b) := by
      rw [map_add]; ring
    rw [e]
    exact dvd_add ha hb

/-- The action of `W` on the polynomial functions preserves the degrees. -/
theorem polynomialAction_mem_doubledIntGrading (w : W) (i : ℤ)
    (r : SymmetricAlgebra k (Dual k h)) (hr : r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    P.polynomialAction cs w r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i := by
  have key : ∀ n : ℕ, ∀ x ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n,
      P.polynomialAction cs w x ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n := by
    intro n x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      rw [AlgEquiv.commutes, pow_zero]
      exact Submodule.mem_one.2 ⟨c, rfl⟩
    | add x y l hx hy ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | mem_mul m hm l x hx ih =>
      obtain ⟨γ, rfl⟩ := hm
      rw [map_mul, pow_succ']
      refine Submodule.mul_mem_mul ?_ ih
      rw [polynomialAction_apply, SymmetricAlgebra.lift_ι_apply]
      exact LinearMap.mem_range_self _ _
  have hle : SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤
      (SymmetricAlgebra.doubledIntGrading k (Dual k h) i).comap
        (P.polynomialAction cs w).toLinearMap := by
    refine iSup₂_le fun n hn => fun x hx => ?_
    exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn (key n x hx))
  exact hle hr

/-- The root `α_s` is not zero as a polynomial function when `2` is not zero in `k`. -/
theorem ι_root_ne_zero (h2 : (2 : k) ≠ 0) (s : B) :
    SymmetricAlgebra.ι k (Dual k h) (P.root s) ≠ 0 := fun h0 => by
  have h1 := congrArg (SymmetricAlgebra.lift (LinearMap.applyₗ (R := k) (P.coroot s))) h0
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply, P.root_coroot, map_zero] at h1
  exact h2 h1

/-- Over a domain in which `2` is not zero the root `α_s` is not a zero divisor among the
polynomial functions. -/
theorem ι_root_mul_eq_zero [IsDomain k] (h2 : (2 : k) ≠ 0) (s : B)
    (r : SymmetricAlgebra k (Dual k h))
    (hr : SymmetricAlgebra.ι k (Dual k h) (P.root s) * r = 0) : r = 0 :=
  (mul_eq_zero.mp hr).resolve_left (P.ι_root_ne_zero h2 s)

/-- The root `α_s` has degree two. -/
theorem ι_root_mem_doubledIntGrading (s : B) :
    SymmetricAlgebra.ι k (Dual k h) (P.root s) ∈
      SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
  Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by norm_num)
    (by rw [pow_one]; exact LinearMap.mem_range_self _ _))

end CoxeterMatrix.Realization

/-- With its generators in degree two, a symmetric algebra has nothing but zero in the negative
degrees. -/
theorem SymmetricAlgebra.eq_zero_of_mem_doubledIntGrading_of_neg {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] {i : ℤ} (hi : i < 0) {r : SymmetricAlgebra k M}
    (hr : r ∈ SymmetricAlgebra.doubledIntGrading k M i) : r = 0 := by
  have hle : SymmetricAlgebra.doubledIntGrading k M i ≤ ⊥ :=
    iSup₂_le fun n hn => absurd hn (by omega)
  exact (Submodule.mem_bot k).mp (hle hr)
