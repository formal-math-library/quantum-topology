/-
Facts about base changes of the integral form of `U̇` in rank one and about the quotient of the
ring of Laurent polynomials by `T - 1`.
-/
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Canon.Lemmas.QuantumGroup.Idempotented

/-!
# Specializations of the integral form of `U̇`

* `QuantumGroup.AUdotOver.rankOne_exists_linearMap_one`: in rank one there is a linear form over
  `ℤ[q, q⁻¹]` on `1_1 (AU̇) 1_1` with the value `1` at the idempotent `1_1`.
* `QuantumGroup.AUdotOver.rankOne_tmul_one_eq_zero_iff`: so `b ⊗ 1_1` is zero in a base change of
  `1_1 (AU̇) 1_1` only for `b = 0`.
* `QuantumGroup.intCast_quotient_T_sub_one_injective`, `QuantumGroup.mk_T_sub_one_qInt`,
  `QuantumGroup.mk_T_sub_one_qFactorial`: the ring `ℤ[T, T⁻¹] / (T - 1)` contains `ℤ`, and the
  classes of the quantum integers and factorials at powers of `T` in it are the integers and the
  factorials.
* `QuantumGroup.one_tmul_eq_zero_iff_of_span_singleton`: the kernel of the base change to a
  quotient by one element; `QuantumGroup.mk_T_add_one_T_ne_one`: `T ≠ 1` modulo `T + 1`.
-/

namespace QuantumGroup

open TensorProduct

namespace AUdotOver

variable (C : CartanDatum (Fin 1))

/-- In rank one, with the weights `ℤ` and the simple root `2`, there is a linear form over
`ℤ[q, q⁻¹]` on `1_1 (AU̇) 1_1` with the value `1` at the idempotent `1_1`: the coefficient of `δ_0`
in `x δ_0` for the two-dimensional module, on which the integral form acts by matrices with
entries in `ℤ[q, q⁻¹]`. -/
theorem rankOne_exists_linearMap_one :
    ∃ ψ : AUdot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1 →ₗ[LaurentPolynomial ℤ]
        LaurentPolynomial ℤ,
      ψ (AUdot.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1) = 1 := by
  set g : UdotOver.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
      Udot.indeterminate 1 1 →ₗ[RatFunc ℚ] RatFunc ℚ :=
    (LinearMap.proj (0 : ℤ)).comp
      ((UdotOver.evalFrom (Ladder.rep (Pi.single 1 1) (Pi.single 0 1)) 1
          (Pi.single 0 1 : ℤ → RatFunc ℚ)
          (fun a ha => UdotOver.twoDim_apply_eq_zero Udot.indeterminate C ha)).comp
        (UdotOver.valₗ C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
          Udot.indeterminate 1 1)) with hg
  have key : ∀ y ∈ homSubmodule C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ)
      Udot.indeterminate 1 1,
      g y ∈ (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate).range := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      refine UdotOver.twoDim_divWordFree_apply_mem Udot.indeterminate C _ w _ (fun n => ?_) 0
      by_cases hn : n = 0
      · subst hn
        rw [Pi.single_eq_same]
        exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hn]
        exact Subring.zero_mem _
    | zero =>
      rw [map_zero]
      exact Subring.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Subring.add_mem _ ha hb
    | smul r a _ ha =>
      rw [UdotOver.laurent_smul_def, map_smul]
      exact Subring.mul_mem _ ⟨r, rfl⟩ ha
  have hinj : Function.Injective (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate) :=
    UdotOver.ratFunc_laurentEval_injective
  choose! f hf using key
  have hf' : ∀ x : AUdot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1,
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate (f x.1) = g x.1 := fun x => hf x.1 x.2
  have hadd : ∀ x y : AUdot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1,
      f (x + y).1 = f x.1 + f y.1 := by
    intro x y
    apply hinj
    rw [map_add, hf', hf', hf']
    exact map_add g x.1 y.1
  have hsmul : ∀ (r : LaurentPolynomial ℤ)
      (x : AUdot.Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 1),
      f (r • x).1 = r * f x.1 := by
    intro r x
    apply hinj
    rw [map_mul, hf', hf']
    exact map_smul g (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate r) x.1
  refine ⟨⟨⟨fun x => f x.1, hadd⟩, hsmul⟩, hinj ?_⟩
  change UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
    (f (AUdot.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1).1) = _
  rw [hf', map_one]
  change (Ladder.rep (Pi.single 1 1) (Pi.single 0 1) 1 (Pi.single 0 1 : ℤ → RatFunc ℚ)) 0 = 1
  rw [map_one, Module.End.one_apply, Pi.single_eq_same]

/-- In rank one, in a base change `B ⊗ 1_1 (AU̇) 1_1` of the integral form over `ℤ[q, q⁻¹]`, the
element `b ⊗ 1_1` is zero only for `b = 0`. -/
theorem rankOne_tmul_one_eq_zero_iff {B : Type*} [AddCommGroup B]
    [Module (LaurentPolynomial ℤ) B] (b : B) :
    b ⊗ₜ[LaurentPolynomial ℤ] AUdot.one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) 1 = 0 ↔
      b = 0 := by
  constructor
  · intro h0
    obtain ⟨ψ, hψ⟩ := rankOne_exists_linearMap_one C
    have h1 := congrArg (fun t => TensorProduct.rid (LaurentPolynomial ℤ) B (ψ.lTensor B t)) h0
    simpa [hψ] using h1
  · rintro rfl
    exact TensorProduct.zero_tmul _ _

end AUdotOver

/-- In the base change of a module `M` over a ring `R` to the quotient of `R` by the ideal of an
element `a`, the element `1 ⊗ x` is zero exactly when `x` is a multiple of `a`. -/
theorem one_tmul_eq_zero_iff_of_span_singleton {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (a : R) (x : M) :
    (1 : R ⧸ Ideal.span {a}) ⊗ₜ[R] x = 0 ↔ ∃ y : M, x = a • y := by
  rw [← (TensorProduct.quotTensorEquivQuotSMul M (Ideal.span {a})).map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

section Quotient

open LaurentPolynomial

/-- The class of the variable `T` in `ℤ[T, T⁻¹] / (T - 1)` is `1`. -/
theorem mk_T_sub_one_T :
    Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) (T 1) = 1 :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span rfl)

/-- The integers embed into `ℤ[T, T⁻¹] / (T - 1)`: evaluation at `T = 1` is a ring homomorphism
to `ℤ` that kills `T - 1`. -/
theorem intCast_quotient_T_sub_one_injective :
    Function.Injective
      (Int.cast : ℤ → LaurentPolynomial ℤ ⧸ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) := by
  have hker : ∀ a ∈ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)},
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, map_one, LaurentPolynomial.eval₂_T]
    simp
  intro m n hmn
  have h1 := congrArg (Ideal.Quotient.lift _ (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
    hker) hmn
  simpa using h1

/-- The class of the variable `T` in `ℤ[T, T⁻¹] / (T + 1)` is not `1`: evaluation at `T = -1` is
a ring homomorphism to `ℤ` that kills `T + 1` and sends `T` to `-1`. -/
theorem mk_T_add_one_T_ne_one :
    Ideal.Quotient.mk (Ideal.span {(T 1 + 1 : LaurentPolynomial ℤ)}) (T 1) ≠ 1 := by
  have hker : ∀ a ∈ Ideal.span {(T 1 + 1 : LaurentPolynomial ℤ)},
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_add, map_one, LaurentPolynomial.eval₂_T]
    simp
  intro h1
  have h2 := congrArg (Ideal.Quotient.lift _
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) hker) h1
  rw [Ideal.Quotient.lift_mk, map_one, LaurentPolynomial.eval₂_T] at h2
  simp at h2

/-- The class in `ℤ[T, T⁻¹] / (T - 1)` of the unit `T ^ d` is `1`. -/
theorem map_mk_T_sub_one_unit_T_pow (d : ℕ) :
    Units.map ((Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) :
          LaurentPolynomial ℤ →+*
            LaurentPolynomial ℤ ⧸ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) :
        LaurentPolynomial ℤ →* LaurentPolynomial ℤ ⧸ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)})
      ((LaurentPolynomial.isUnit_T 1).unit ^ d) = 1 := by
  rw [map_pow]
  have h2 : Units.map ((Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) :
          LaurentPolynomial ℤ →+*
            LaurentPolynomial ℤ ⧸ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)}) :
        LaurentPolynomial ℤ →* LaurentPolynomial ℤ ⧸ Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)})
      (LaurentPolynomial.isUnit_T 1).unit = 1 :=
    Units.ext mk_T_sub_one_T
  rw [h2, one_pow]

/-- The class in `ℤ[T, T⁻¹] / (T - 1)` of the quantum integer `[n]` at `T ^ d` is the integer
`n`. -/
theorem mk_T_sub_one_qInt (d : ℕ) (n : ℤ) :
    Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)})
        (qInt ((LaurentPolynomial.isUnit_T 1).unit ^ d) n) = n := by
  rw [map_qInt, map_mk_T_sub_one_unit_T_pow, qInt_one_unit]

/-- The class in `ℤ[T, T⁻¹] / (T - 1)` of the quantum factorial `[n]!` at `T ^ d` is the
factorial `n!`. -/
theorem mk_T_sub_one_qFactorial (d n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(T 1 - 1 : LaurentPolynomial ℤ)})
        (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ d) n) = (n.factorial : ℤ) := by
  rw [map_qFactorial, map_mk_T_sub_one_unit_T_pow, qFactorial_one_unit]
  norm_cast

end Quotient

end QuantumGroup
