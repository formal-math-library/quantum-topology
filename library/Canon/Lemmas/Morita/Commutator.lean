/-
The pairings of a Morita context modulo commutators.
-/
import Canon.Lemmas.Morita.Context
import Canon.Lemmas.Morita.Ext
import Canon.Lemmas.Morita.Pairing
import Canon.Lemmas.Morita.TensorSum
import Canon.Morita.Commutator

/-!
# The pairings of a Morita context modulo commutators

Let `f = (M, N, ε, η)` be a Morita context between algebras `A` and `B`, with
`ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`. The element `∑ η⁻¹ (mᵢ · a ⊗ nᵢ)` of `B` represents the class in
`B/[B, B]` which the context attaches to the class of `a` in `A/[A, A]`.

* `Morita.Alg2.eq_of_mk_commutator_eq`: a symmetric linear form is constant on the classes
  modulo commutators.
* `Morita.Context.mk_pairB_eq_sum`: the class attached to `ε (n ⊗ m)` is that of
  `η⁻¹ (m ⊗ n)`.
* `Morita.Context.map_sum_pairB_rsmul`: if `l_B (η⁻¹ (m ⊗ n)) = l_A (ε (n ⊗ m))` for all `m`,
  `n`, then `l_B (∑ η⁻¹ (mᵢ · a ⊗ nᵢ)) = l_A a`.
* `Morita.Context.symmetric_of_pairing`: if `l_B (η⁻¹ (m ⊗ n)) = l_A (ε (n ⊗ m))` for all `m`,
  `n`, then `l_B` is symmetric.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- A commutator `x * y - y * x` lies in the commutator subspace. -/
theorem Alg2.mul_sub_mul_mem_commutator (x y : A.carrier) :
    x * y - y * x ∈ Alg2.commutator A :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-- A symmetric linear form takes the same value on two elements with the same class modulo
commutators. -/
theorem Alg2.eq_of_mk_commutator_eq {l : A.carrier →ₗ[k] k} (hl : ∀ x y, l (x * y) = l (y * x))
    {x y : A.carrier}
    (h : Submodule.Quotient.mk (p := Alg2.commutator A) x = Submodule.Quotient.mk y) :
    l x = l y := by
  have h₁ : Alg2.commutator A ≤ LinearMap.ker l := by
    rw [Alg2.commutator, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hl p.1 p.2, sub_self]
  have h₂ := h₁ ((Submodule.Quotient.eq _).1 h)
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₂

namespace Context

open Bimodule

/-- If `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`, then `∑ ε (nᵢ ⊗ mᵢ) = 1`. -/
theorem sum_pairA_eq_one (f : Context A B) {r : ℕ} {n : Fin r → f.N.carrier}
    {m : Fin r → f.M.carrier}
    (hdec : f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i)) :
    ∑ i, f.pairA (n i) (m i) = 1 := by
  have h := congrArg f.counit.hom hdec
  rw [Alg2.inv_hom_apply, map_sum] at h
  exact h.symm

/-- If `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`, then `η⁻¹ (m ⊗ n)` and `∑ η⁻¹ (mᵢ · ε (n ⊗ m) ⊗ nᵢ)` have the
same class modulo commutators: the class which the Morita context attaches to `ε (n ⊗ m)` is
that of `η⁻¹ (m ⊗ n)`. -/
theorem mk_pairB_eq_sum (f : Context A B) {r : ℕ} {n' : Fin r → f.N.carrier}
    {m' : Fin r → f.M.carrier}
    (hdec : f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n' i) (m' i))
    (m : f.M.carrier) (n : f.N.carrier) :
    Submodule.Quotient.mk (p := Alg2.commutator B) (f.pairB m n) =
      Submodule.Quotient.mk (p := Alg2.commutator B)
        (∑ i, f.pairB (f.M.str.rsmul (op (f.pairA n m)) (m' i)) (n' i)) := by
  have h₁ : ∀ i, f.pairB (f.M.str.rsmul (op (f.pairA n m)) (m' i)) (n' i) =
      f.pairB (m' i) n * f.pairB m (n' i) := fun i => by
    rw [f.rsmul_counit (m' i) n m]
    exact f.pairB_lsmul _ m (n' i)
  have h₂ : ∀ i, f.pairB m (n' i) * f.pairB (m' i) n =
      f.pairB m (f.N.str.lsmul (f.pairA (n' i) (m' i)) n) := fun i => by
    rw [f.lsmul_counit (n' i) (m' i) n]
    exact (f.pairB_rsmul _ m (n' i)).symm
  have h₅ : f.pairB m n = ∑ i, f.pairB m (n' i) * f.pairB (m' i) n := by
    rw [Finset.sum_congr rfl fun i _ => h₂ i]
    show _ = ∑ i, f.unit.inv (tmul f.M.str f.N.str m
      (f.N.str.lsmul (f.pairA (n' i) (m' i)) n))
    rw [← map_sum, ← map_sum (tmul f.M.str f.N.str m), ← LinearMap.sum_apply,
      ← map_sum f.N.str.lsmul, f.sum_pairA_eq_one hdec, map_one]
    rfl
  rw [Submodule.Quotient.eq, h₅, Finset.sum_congr rfl fun i _ => h₁ i, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => Alg2.mul_sub_mul_mem_commutator _ _

/-- The element `∑ η⁻¹ (mᵢ · a ⊗ nᵢ)` vanishes for `a = 0`. -/
theorem sum_pairB_rsmul_zero (f : Context A B) {r : ℕ} (n : Fin r → f.N.carrier)
    (m : Fin r → f.M.carrier) : ∑ i, f.pairB (f.M.str.rsmul (op 0) (m i)) (n i) = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [MulOpposite.op_zero, map_zero, LinearMap.zero_apply, pairB, LinearMap.map_zero₂, map_zero]

/-- If the two pairings of a Morita context have the same values under linear forms `l_A` and
`l_B`, and `ε⁻¹ (1) = ∑ nᵢ ⊗ mᵢ`, then `l_B (∑ η⁻¹ (mᵢ · a ⊗ nᵢ)) = l_A a`. -/
theorem map_sum_pairB_rsmul (f : Context A B) {lA : A.carrier →ₗ[k] k} {lB : B.carrier →ₗ[k] k}
    (h : ∀ (m : f.M.carrier) (n : f.N.carrier), lB (f.pairB m n) = lA (f.pairA n m)) {r : ℕ}
    {n : Fin r → f.N.carrier} {m : Fin r → f.M.carrier}
    (hdec : f.counit.inv (1 : A.carrier) = ∑ i, tmul f.N.str f.M.str (n i) (m i))
    (a : A.carrier) :
    lB (∑ i, f.pairB (f.M.str.rsmul (op a) (m i)) (n i)) = lA a := by
  have h₁ : ∀ i, lB (f.pairB (f.M.str.rsmul (op a) (m i)) (n i)) = lA (f.pairA (n i) (m i) * a) :=
    fun i => (h _ _).trans (congrArg lA (f.pairA_rsmul a (n i) (m i)))
  rw [map_sum, Finset.sum_congr rfl fun i _ => h₁ i, ← map_sum, ← Finset.sum_mul,
    f.sum_pairA_eq_one hdec, one_mul]

/-- A form `l_B` whose values on the pairing `η⁻¹` of a Morita context are the values of a
form `l_A` on the pairing `ε` is symmetric. -/
theorem symmetric_of_pairing {f : Context A B} {lA : A.carrier →ₗ[k] k}
    {lB : B.carrier →ₗ[k] k}
    (h : ∀ (m : f.M.carrier) (n : f.N.carrier), lB (f.pairB m n) = lA (f.pairA n m))
    (x y : B.carrier) : lB (x * y) = lB (y * x) := by
  have key : ∀ (m : f.M.carrier) (n : f.N.carrier),
      lB (f.pairB m n * y) = lB (y * f.pairB m n) := fun m n =>
    (congrArg lB (f.pairB_rsmul y m n).symm).trans ((h m _).trans
      ((congrArg (fun w => lA (f.counit.hom w)) (tmul_rsmul y n m)).trans
        ((h _ n).symm.trans (congrArg lB (f.pairB_lsmul y m n)))))
  obtain ⟨r, m, n, hdec⟩ := Tensor.exists_sum_tmul (s := f.M.str) (t := f.N.str)
    (f.unit.hom x)
  have hx : x = ∑ i, f.pairB (m i) (n i) :=
    (Alg2.hom_inv_apply f.unit x).symm.trans
      ((congrArg (fun z => f.unit.inv z) hdec).trans (map_sum f.unit.inv _ _))
  rw [hx, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => key (m i) (n i)

end Context

end Morita
