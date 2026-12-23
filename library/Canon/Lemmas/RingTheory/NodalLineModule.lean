import Canon.Lemmas.RingTheory.BaseChangeMapGlue
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PicardGroup

/-!
# A line bundle on the nodal cubic

Polynomials in one variable with the same value at `0` and `1` form the coordinate ring of the
nodal cubic, and those with opposite values at `0` and `1` a module over it. The product identifies
the tensor square of this module with the ring. The module is trivial over two basic opens covering
the spectrum, with generators `1 - 2X` and `X(X - 1)`, but it is not free of rank one, as a
generator would be an invertible polynomial.

## Main definitions

* `NodalCubic.coordinateRing`, `NodalCubic.lineModule`: the ring and the module.
* `NodalCubic.pairing`: the product of two elements of the module.
* `NodalCubic.square`: the two elements `(1 - 2X) ^ 2` and `(X(X - 1)) ^ 2`.

## Main results

* `NodalCubic.span_square`: the two elements generate the unit ideal.
* `NodalCubic.lineModule_mul_self`: the module is its own inverse.
* `NodalCubic.nonempty_linearEquiv`: the module is trivial where one of them is invertible.
* `NodalCubic.isEmpty_linearEquiv`: the module is not free of rank one.
-/

noncomputable section

universe u

open Polynomial TensorProduct

namespace NodalCubic

variable (K : Type u) [Field K]

/-- The polynomials with the same value at `0` and `1`. -/
def coordinateRing : Subalgebra K K[X] :=
  AlgHom.equalizer (aeval (0 : K)) (aeval 1)

variable {K} in
lemma mem_coordinateRing {p : K[X]} : p ∈ coordinateRing K ↔ p.eval 0 = p.eval 1 := by
  simp [coordinateRing, AlgHom.mem_equalizer, coe_aeval_eq_eval]

/-- The polynomials with opposite values at `0` and `1`. -/
def lineModule : Submodule (coordinateRing K) K[X] where
  carrier := {p | p.eval 0 = -p.eval 1}
  add_mem' {p q} hp hq := by
    rw [Set.mem_ofPred_eq] at *
    rw [eval_add, eval_add, hp, hq, neg_add]
  zero_mem' := by simp
  smul_mem' r p hp := by
    rw [Set.mem_ofPred_eq] at *
    rw [Subalgebra.smul_def, smul_eq_mul, eval_mul, eval_mul, hp, mem_coordinateRing.1 r.2,
      mul_neg]

variable {K} in
lemma mem_lineModule {p : K[X]} : p ∈ lineModule K ↔ p.eval 0 = -p.eval 1 :=
  .rfl

/-- The product of two elements of the module, which lies in the ring. -/
def pairing : lineModule K →ₗ[coordinateRing K] lineModule K →ₗ[coordinateRing K]
    coordinateRing K :=
  LinearMap.mk₂ _ (fun x y ↦ ⟨x * y, mem_coordinateRing.2 (by
      rw [eval_mul, eval_mul, mem_lineModule.1 x.2, mem_lineModule.1 y.2, neg_mul_neg])⟩)
    (fun x x' y ↦ Subtype.ext (add_mul (x : K[X]) x' y))
    (fun r x y ↦ Subtype.ext (smul_mul_assoc r (x : K[X]) y))
    (fun x y y' ↦ Subtype.ext (mul_add (x : K[X]) y y'))
    fun r x y ↦ Subtype.ext (mul_smul_comm r (x : K[X]) y)

variable {K} in
@[simp]
lemma coe_pairing (x y : lineModule K) : (pairing K x y : K[X]) = x * y :=
  rfl

variable {K} in
lemma pairing_smul_self (x y : lineModule K) : pairing K x y • x = pairing K x x • y :=
  Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_smul, Subalgebra.smul_def, Subalgebra.smul_def,
      coe_pairing, coe_pairing, smul_eq_mul, smul_eq_mul, mul_right_comm])

/-- The polynomials `1 - 2X` and `X(X - 1)`. -/
def generator : Fin 2 → lineModule K :=
  ![⟨1 - 2 * X, mem_lineModule.2 (by norm_num)⟩, ⟨X * (X - 1), mem_lineModule.2 (by simp)⟩]

/-- The squares of `1 - 2X` and `X(X - 1)`. -/
def square (i : Fin 2) : coordinateRing K :=
  pairing K (generator K i) (generator K i)

/-- The squares of `1 - 2X` and `X(X - 1)` generate the unit ideal. -/
theorem span_square : Ideal.span (Set.range (square K)) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_range_iff_exists_fun.2
    ⟨![⟨1 - 4 * (X * (X - 1)), mem_coordinateRing.2 (by simp)⟩,
      ⟨16, mem_coordinateRing.2 (by simp)⟩], Subtype.ext ?_⟩)
  simp [Fin.sum_univ_two, square, generator]
  ring

/-- The products of elements of the module generate the ring. -/
theorem surjective_lift_pairing : Function.Surjective (lift (pairing K)) := by
  refine LinearMap.range_eq_top.1 (top_unique (span_square K ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨generator K i ⊗ₜ generator K i, lift.tmul _ _⟩

/-- The module is its own inverse. -/
theorem lineModule_mul_self : lineModule K * lineModule K = 1 := by
  refine le_antisymm (Submodule.mul_le.2 fun x hx y hy ↦ ?_) (Submodule.one_le.2 ?_)
  · exact Submodule.mem_one.2 ⟨pairing K ⟨x, hx⟩ ⟨y, hy⟩, rfl⟩
  · have h (z) : (lift (pairing K) z : K[X]) ∈ lineModule K * lineModule K := by
      induction z with
      | zero => simp
      | tmul x y => exact Submodule.mul_mem_mul x.2 y.2
      | add z w hz hw =>
        rw [map_add, Subalgebra.coe_add]
        exact add_mem hz hw
    obtain ⟨z, hz⟩ := surjective_lift_pairing K 1
    have h1 := h z
    rwa [hz, Subalgebra.coe_one] at h1

instance : Module.Invertible (coordinateRing K) (lineModule K) :=
  .left (Submodule.tensorInvEquiv
    ⟨lineModule K, lineModule K, lineModule_mul_self K, lineModule_mul_self K⟩)

variable {K} in
/-- The module is trivial wherever one of the two squares is invertible. -/
theorem nonempty_linearEquiv {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    {φ : coordinateRing K →+* S} {u : lineModule K →+ N} (hu : φ.IsBaseChangeMap u) {i : Fin 2}
    (hi : IsUnit (φ (square K i))) : Nonempty (N ≃ₗ[S] S) :=
  hu.nonempty_linearEquiv_of_isUnit (pairing K (generator K i)) (generator K i)
    (pairing_smul_self _) hi

/-- The module is not free of rank one, if two is not zero in the field. -/
theorem isEmpty_linearEquiv (h2 : (2 : K) ≠ 0) :
    IsEmpty (lineModule K ≃ₗ[coordinateRing K] coordinateRing K) := by
  refine ⟨fun θ ↦ ?_⟩
  have hdvd (x : lineModule K) : (θ.symm 1 : K[X]) ∣ x := by
    have : x = θ x • θ.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, θ.symm_apply_apply]
    exact ⟨θ x, by
      conv_lhs => rw [this, Submodule.coe_smul, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  have h1 : (θ.symm 1 : K[X]) ∣ 1 := by
    have := ((hdvd (generator K 0)).mul_left (generator K 0)).sub
      ((hdvd (generator K 1)).mul_left 4)
    convert this using 1
    simp [generator]
    ring
  obtain ⟨c, hc, hg⟩ := Polynomial.isUnit_iff.1 (isUnit_of_dvd_one h1)
  have := mem_lineModule.1 (θ.symm 1).2
  rw [← hg, eval_C, eval_C, eq_neg_iff_add_eq_zero, ← two_mul] at this
  exact hc.ne_zero ((mul_eq_zero.1 this).resolve_left h2)

end NodalCubic
