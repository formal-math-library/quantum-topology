import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Odd chains

A set with an involution generates a real vector space in which the involution is the change of
sign.

## Main definitions

* `Fock.Chain X`: the odd chains, with the generators `Fock.Chain.of` and the coefficients
  `Fock.Chain.coeff`.
-/

open Module

noncomputable section

namespace Fock

variable {X Y Z E : Type*} [InvolutiveNeg X] [InvolutiveNeg Y] [InvolutiveNeg Z] [AddCommGroup E]
  [Module ℝ E]

/-- The relations between the generators of the odd chains. -/
def chainRelations (X : Type*) [InvolutiveNeg X] : Submodule ℝ (X →₀ ℝ) :=
  Submodule.span ℝ (Set.range fun x => Finsupp.single x 1 + Finsupp.single (-x) 1)

/-- The odd chains of a set with an involution: the real vector space with a generator for each
element, in which the involution is the change of sign. -/
abbrev Chain (X : Type*) [InvolutiveNeg X] : Type _ :=
  (X →₀ ℝ) ⧸ chainRelations X

namespace Chain

/-- The generators. -/
def of (x : X) : Chain X :=
  (chainRelations X).mkQ (Finsupp.single x 1)

theorem of_neg (x : X) : of (-x) = -of x := by
  have h : (chainRelations X).mkQ (Finsupp.single x 1 + Finsupp.single (-x) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩)
  rw [map_add] at h
  exact eq_neg_of_add_eq_zero_right h

theorem of_eq_zero {x : X} (h : x = -x) : of x = 0 := by
  have e := of_neg x
  rw [← h, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at e
  exact (smul_eq_zero_iff_right two_ne_zero).1 e

omit [InvolutiveNeg X] in
theorem lift_single (f : X → E) (x : X) : Finsupp.lift E ℝ X f (Finsupp.single x 1) = f x := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by exact zero_smul _ _), one_smul]

/-- The linear map with given values on the generators. -/
def lift (f : X → E) (hf : ∀ x, f (-x) = -f x) : Chain X →ₗ[ℝ] E :=
  (chainRelations X).liftQ (Finsupp.lift E ℝ X f) (Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, lift_single, lift_single, hf,
      add_neg_cancel]))

@[simp]
theorem lift_of (f : X → E) (hf : ∀ x, f (-x) = -f x) (x : X) : lift f hf (of x) = f x :=
  lift_single f x

theorem hom_ext {f g : Chain X →ₗ[ℝ] E} (h : ∀ x, f (of x) = g (of x)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x))

theorem apply_mem (f : Chain X →ₗ[ℝ] E) {N : Submodule ℝ E} (h : ∀ x, f (of x) ∈ N) (c : Chain X) :
    f c ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 (LinearMap.congr_fun (hom_ext fun x =>
    (Submodule.Quotient.mk_eq_zero N).2 (h x) : N.mkQ ∘ₗ f = 0) c)

/-- The push-forward of chains along a map that respects the involutions. -/
def map (f : X → Y) (hf : ∀ x, f (-x) = -f x) : Chain X →ₗ[ℝ] Chain Y :=
  lift (fun x => of (f x)) fun x => by rw [hf, of_neg]

@[simp]
theorem map_of (f : X → Y) (hf : ∀ x, f (-x) = -f x) (x : X) : map f hf (of x) = of (f x) :=
  lift_of _ _ x

open Classical in
/-- The coefficient of a generator. -/
def coeff (x : X) : Dual ℝ (Chain X) :=
  lift (fun y => (if x = y then 1 else 0) - if x = -y then 1 else 0) fun y => by
    rw [neg_neg, neg_sub]

open Classical in
theorem coeff_of (x y : X) : coeff x (of y) = (if x = y then 1 else 0) - if x = -y then 1 else 0 :=
  lift_of _ _ y

theorem coeff_comm (x y : X) : coeff x (of y) = coeff y (of x) := by
  classical
  have h : x = -y ↔ y = -x := eq_comm.trans neg_eq_iff_eq_neg
  simp only [coeff_of, h, eq_comm (a := x) (b := y)]

theorem coeff_neg (x : X) : coeff (-x) = -coeff x := hom_ext fun y => by
  rw [LinearMap.neg_apply, coeff_comm, of_neg, map_neg, coeff_comm]

theorem coeff_of_ne {x y : X} (h : x ≠ y) (h' : x ≠ -y) : coeff x (of y) = 0 := by
  rw [coeff_of, if_neg h, if_neg h', sub_zero]

theorem coeff_of_self {x : X} (h : x ≠ -x) : coeff x (of x) = 1 := by
  rw [coeff_of, if_pos rfl, if_neg h, sub_zero]

theorem coeff_map {f : X → Y} (hf : ∀ x, f (-x) = -f x) (hi : Function.Injective f) (x : X)
    (c : Chain X) : coeff (f x) (map f hf c) = coeff x c := by
  classical
  refine LinearMap.congr_fun (hom_ext fun y => ?_ : coeff (f x) ∘ₗ map f hf = coeff x) c
  rw [LinearMap.comp_apply, map_of, coeff_of, coeff_of, ← hf]
  simp only [hi.eq_iff]

theorem coeff_map_of_notMem {f : X → Y} (hf : ∀ x, f (-x) = -f x) {y : Y} (hy : ∀ x, f x ≠ y)
    (c : Chain X) : coeff y (map f hf c) = 0 := by
  refine LinearMap.congr_fun (hom_ext fun x => ?_ : coeff y ∘ₗ map f hf = 0) c
  rw [LinearMap.comp_apply, map_of]
  exact coeff_of_ne (hy x).symm (hf x ▸ (hy (-x)).symm)

variable [Fintype X]

theorem sum_coeff_smul (c : Chain X) : ∑ x, coeff x c • of x = (2 : ℝ) • c := by
  classical
  refine LinearMap.congr_fun (f := ∑ x, (coeff x).smulRight (of x)) (g := (2 : ℝ) • .id)
    (hom_ext fun y => ?_) c |> fun h => by simpa using h
  simp [coeff_of, sub_smul, Finset.sum_sub_distrib, ite_smul, of_neg, two_smul]

theorem ext_coeff {c c' : Chain X} (h : ∀ x, coeff x c = coeff x c') : c = c' :=
  smul_right_injective _ (two_ne_zero (α := ℝ)) (by
    simp only [← sum_coeff_smul, h])

/-- The chain with given coefficients. -/
theorem exists_coeff_eq (g : X → ℝ) (hg : ∀ x, g (-x) = -g x) : ∃ c : Chain X, ∀ x,
    coeff x c = g x := by
  classical
  refine ⟨(2⁻¹ : ℝ) • ∑ x, g x • of x, fun x => ?_⟩
  have h (y : X) : x = -y ↔ y = -x := by rw [eq_comm, neg_eq_iff_eq_neg]
  simp only [map_smul, map_sum, coeff_of, h, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hg]
  ring

end Chain

end Fock

end
