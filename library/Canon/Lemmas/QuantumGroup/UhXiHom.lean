/-
The slices of the clasp element of the h-adic quantum group of `𝔰𝔩₂` by the quantum traces in
its modules `V_n` are central and multiply by the Clebsch–Gordan rule.
-/
import Canon.QuantumGroup.UhHopfLinkPairing
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Canon.Lemmas.QuantumGroup.UhClaspSlice
import Canon.Lemmas.QuantumGroup.UhStdRepFaithful
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.Chebyshev.SMulS
import Canon.Lemmas.WRT.ChebyshevQInt
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The slices of the clasp element of `U_h(𝔰𝔩₂)` by quantum traces

Let `U_h` be the `h`-adic quantum group of `𝔰𝔩₂` at `v = e^{h/2}` and `V_n` its module of rank
`n + 1`.  The slice `c_n = (id ⊗̂ tr_q^{V_n})(J)` of the clasp element `J = (S ⊗̂ id)(R₂₁ R)` by
the quantum trace in `V_n` is central, `c_0 = 1`, and `c_n` acts on `V_m` by the quantum integer
`[n + 1]` at `v^(m + 1)`.  These quantum integers multiply by the Clebsch–Gordan rule, and the
modules `V_m` separate the elements of `U_h`, so that the `c_n` multiply by the same rule:
a linear map out of the representation ring with the values `c_n` on the classes of the `V_n`
is a homomorphism of algebras.

## Main results

* `QuantumGroup.qInt_succ_mul_qInt_succ`: the Clebsch–Gordan rule for quantum integers.
* `QuantumSl2.IsRepresentationRing.constr_subtype_mul`, `constr_subtype_one`: the linear map out
  of a representation ring with values that multiply by the Clebsch–Gordan rule is
  multiplicative and unital.
* `QuantumGroup.UhB.sliceLeft_stdQuantumTrace_claspElement_mem_center`: `c_n` is central.
* `QuantumGroup.UhB.sliceLeft_stdQuantumTrace_zero_claspElement`: `c_0 = 1`.
* `QuantumGroup.UhB.stdRep_sliceLeft_stdQuantumTrace_claspElement`: the action of `c_n` on `V_m`.
* `QuantumGroup.UhB.sliceLeft_stdQuantumTrace_claspElement_mul`: the product `c_m c_n`.
-/

namespace QuantumGroup

/-- The sign `(-1)^(|m - n| + 2 j)` is `(-1)^m (-1)^n`. -/
theorem neg_one_pow_dist_add_two_mul {A : Type*} [Ring A] (m n j : ℕ) :
    (-1 : A) ^ (Nat.dist m n + 2 * j) = (-1) ^ m * (-1) ^ n := by
  have e : m + n = Nat.dist m n + 2 * min m n := by
    unfold Nat.dist
    omega
  rw [← pow_add, e, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]

/-- The Clebsch–Gordan rule for quantum integers:
`[m + 1] [n + 1] = [|m - n| + 1] + [|m - n| + 3] + ⋯ + [m + n + 1]`. -/
theorem qInt_succ_mul_qInt_succ {A : Type*} [CommRing A] (v : Aˣ) (m n : ℕ) :
    qInt v ((m : ℤ) + 1) * qInt v ((n : ℤ) + 1) =
      ∑ j ∈ Finset.range (min m n + 1), qInt v (((Nat.dist m n + 2 * j : ℕ) : ℤ) + 1) := by
  have h := congrArg (Polynomial.eval (-(v : A) - ((v⁻¹ : Aˣ) : A)))
    (Polynomial.Chebyshev.S_mul_S A m n)
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum, WRT.eval_S_neg_qInt_two,
    WRT.eval_S_neg_qInt_two] at h
  have hs : ∀ j ∈ Finset.range (min m n + 1),
      Polynomial.eval (-(v : A) - ((v⁻¹ : Aˣ) : A))
          (Polynomial.Chebyshev.S A ((Nat.dist m n + 2 * j : ℕ) : ℤ)) =
        (-1) ^ m * (-1) ^ n * qInt v (((Nat.dist m n + 2 * j : ℕ) : ℤ) + 1) := fun j _ => by
    rw [WRT.eval_S_neg_qInt_two, neg_one_pow_dist_add_two_mul]
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  have e1 : ∀ a : ℕ, (-1 : A) ^ a * (-1) ^ a = 1 := fun a => by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  linear_combination ((-1 : A) ^ m * (-1) ^ n) * h -
    ((-1 : A) ^ n * (-1) ^ n * (qInt v ((m : ℤ) + 1) * qInt v ((n : ℤ) + 1) -
      ∑ j ∈ Finset.range (min m n + 1), qInt v (((Nat.dist m n + 2 * j : ℕ) : ℤ) + 1))) * e1 m -
    (qInt v ((m : ℤ) + 1) * qInt v ((n : ℤ) + 1) -
      ∑ j ∈ Finset.range (min m n + 1), qInt v (((Nat.dist m n + 2 * j : ℕ) : ℤ) + 1)) * e1 n

end QuantumGroup

namespace QuantumSl2

namespace IsRepresentationRing

variable {A R B : Type*} [CommRing A] [Ring R] [Algebra A R] [Ring B] [Algebra A B] {V : ℕ → R}

/-- A linear map out of a representation ring whose values on the classes `V n` multiply by the
Clebsch–Gordan rule is multiplicative. -/
theorem map_mul_of_map_V_mul (h : IsRepresentationRing A V) (f : R →ₗ[A] B)
    (hf : ∀ m n, f (V m) * f (V n) =
      ∑ j ∈ Finset.range (min m n + 1), f (V (Nat.dist m n + 2 * j)))
    (x y : R) : f (x * y) = f x * f y := by
  have e : (LinearMap.mul A R).compr₂ f = (LinearMap.mul A B).compl₁₂ f f :=
    (Module.Basis.mk h.linearIndependent h.span_range.ge).ext fun m =>
      (Module.Basis.mk h.linearIndependent h.span_range.ge).ext fun n => by
        simp only [Module.Basis.mk_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
          LinearMap.compl₁₂_apply]
        rw [h.mul, map_sum, hf]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

/-- The linear map out of a representation ring with values `b n` on the classes `V n`, taken
in a subalgebra, is multiplicative when the `b n` multiply by the Clebsch–Gordan rule. -/
theorem constr_subtype_mul (h : IsRepresentationRing A V) (S : Subalgebra A B) (b : ℕ → B)
    (hb : ∀ n, b n ∈ S)
    (hmul : ∀ m n, b m * b n = ∑ j ∈ Finset.range (min m n + 1), b (Nat.dist m n + 2 * j))
    (x y : R) :
    (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
        (fun n => (⟨b n, hb n⟩ : S)) (x * y) =
      (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
          (fun n => (⟨b n, hb n⟩ : S)) x *
        (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
          (fun n => (⟨b n, hb n⟩ : S)) y := by
  have hc : ∀ n, (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
      (fun n => (⟨b n, hb n⟩ : S)) (V n) = ⟨b n, hb n⟩ := fun n => by
    have e := (Module.Basis.mk h.linearIndependent h.span_range.ge).constr_basis A
      (fun n => (⟨b n, hb n⟩ : S)) n
    rwa [Module.Basis.mk_apply] at e
  refine h.map_mul_of_map_V_mul _ (fun m n => ?_) x y
  rw [hc, hc]
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, hmul]
  exact Finset.sum_congr rfl fun j _ => by rw [hc]

/-- The linear map out of a representation ring with values `b n` on the classes `V n`, taken
in a subalgebra, sends the unit to the unit when the `b n` multiply by the Clebsch–Gordan rule
and `b 0 = 1`. -/
theorem constr_subtype_one (h : IsRepresentationRing A V) (S : Subalgebra A B) (b : ℕ → B)
    (hb : ∀ n, b n ∈ S)
    (hmul : ∀ m n, b m * b n = ∑ j ∈ Finset.range (min m n + 1), b (Nat.dist m n + 2 * j))
    (h0 : b 0 = 1) :
    (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
        (fun n => (⟨b n, hb n⟩ : S)) 1 = 1 := by
  have hc : (Module.Basis.mk h.linearIndependent h.span_range.ge).constr A
      (fun n => (⟨b n, hb n⟩ : S)) (V 0) = 1 := by
    have e := (Module.Basis.mk h.linearIndependent h.span_range.ge).constr_basis A
      (fun n => (⟨b n, hb n⟩ : S)) 0
    rw [Module.Basis.mk_apply] at e
    rw [e]
    exact Subtype.ext h0
  have e := h.constr_subtype_mul S b hb hmul (V 0) 1
  rw [mul_one, hc, one_mul] at e
  exact e.symm

end IsRepresentationRing

end QuantumSl2

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [Field k] [CharZero k]

/-- The slice of the clasp element of `U_h(𝔰𝔩₂)` by the quantum trace in `V_n` is central. -/
theorem sliceLeft_stdQuantumTrace_claspElement_mem_center (n : ℕ) :
    Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) ∈
      Subalgebra.center k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  Subalgebra.mem_center_iff.2 fun x =>
    (sliceLeft_trace_claspElement_mul_comm (CartanDatum.typeA 1)
      (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _)
      (0 : Fin 1) _ x).symm

/-- The slice of the clasp element of `U_h(𝔰𝔩₂)` by the quantum trace in the trivial module
`V_0` is `1`. -/
theorem sliceLeft_stdQuantumTrace_zero_claspElement :
    Hadic.completedTensorSliceLeft (stdQuantumTrace k 0)
        (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) =
      1 :=
  sliceLeft_trace_stdRep_zero_claspElement (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _) (0 : Fin 1)

/-- The slice of the clasp element of `U_h(𝔰𝔩₂)` by the quantum trace in `V_n` acts on `V_m` by
the quantum integer `[n + 1]` at `v^(m + 1)`. -/
theorem stdRep_sliceLeft_stdQuantumTrace_claspElement (m n : ℕ) :
    stdRep k (CartanDatum.typeA 1) (halfParameter k) m (constantCoeff_halfParameter_ne_zero k)
        (Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
          (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)) =
      qInt (q k (halfParameter k) ^ ((m : ℤ) + 1)) ((n : ℤ) + 1) •
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k⟦X⟧) := by
  have h := stdRep_sliceLeft_trace_claspElement (CartanDatum.typeA 1)
    (constantCoeff_halfParameter_ne_zero k) (CartanDatum.isFiniteType_of_fin_one _) (0 : Fin 1)
    m n
  rw [q_pow_d_typeA_one, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- The slices of the clasp element of `U_h(𝔰𝔩₂)` by the quantum traces in the modules `V_n`
multiply by the Clebsch–Gordan rule, as the classes of the `V_n` do. -/
theorem sliceLeft_stdQuantumTrace_claspElement_mul (m n : ℕ) :
    Hadic.completedTensorSliceLeft (stdQuantumTrace k m)
          (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) *
        Hadic.completedTensorSliceLeft (stdQuantumTrace k n)
          (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) =
      ∑ j ∈ Finset.range (min m n + 1),
        Hadic.completedTensorSliceLeft (stdQuantumTrace k (Nat.dist m n + 2 * j))
          (claspElement k (CartanDatum.typeA 1) (CartanDatum.isFiniteType_of_fin_one _)
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) := by
  refine eq_of_forall_stdRep_eq (CartanDatum.typeA 1) (constantCoeff_halfParameter_ne_zero k)
    (0 : Fin 1) fun a => ?_
  rw [map_mul, map_sum, stdRep_sliceLeft_stdQuantumTrace_claspElement,
    stdRep_sliceLeft_stdQuantumTrace_claspElement, smul_mul_smul_comm, mul_one,
    qInt_succ_mul_qInt_succ, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [stdRep_sliceLeft_stdQuantumTrace_claspElement]

end UhB

end QuantumGroup
