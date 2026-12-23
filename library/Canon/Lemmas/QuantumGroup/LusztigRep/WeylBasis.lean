/-
The divided powers on the basis of the Weyl modules of rank one, and sums of tensors of operators.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.WeightData
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The basis of the Weyl modules of rank one

Let `G` be the root datum of a connected reductive group of rank one.  On the Weyl module
`QuantumGroup.LusztigRep.weyl G k q lam n hn`, with basis `e_0, …, e_n`:

* `LusztigRep.weyl_E_single`, `LusztigRep.weyl_E_single_eq_zero`:
  `E^(r) e_b = [n - b + r choose r] e_(b - r)`, which is `0` for `b < r`;
* `LusztigRep.weyl_F_single`, `LusztigRep.weyl_F_single_eq_zero`:
  `F^(r) e_b = [b + r choose r] e_(b + r)`, which is `0` for `n < b + r`.

For two families of endomorphisms `a n`, `b n` of modules `V`, `W`, only finitely many of the
`a n` not zero, `LusztigRep.endTensorEnd_finsum_smul_tmul_apply` evaluates the operator
`∑ c n • a n ⊗ b n` on a tensor `v ⊗ w`.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace LusztigRep

section EndTensor

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- For endomorphisms `a n` of `V` and `b n` of `W`, only finitely many of the `a n` not zero,
the element `∑ c n • a n ⊗ b n` of `End V ⊗ End W` acts on `v ⊗ w` as
`∑ c n • a n v ⊗ b n w`. -/
theorem endTensorEnd_finsum_smul_tmul_apply (a : ℕ → Module.End k V) (b : ℕ → Module.End k W)
    (c : ℕ → k) (ha : (Function.support a).Finite) (v : V) (w : W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)
        (∑ᶠ n : ℕ, c n • (a n ⊗ₜ[k] b n)) (v ⊗ₜ[k] w) =
      ∑ᶠ n : ℕ, c n • (a n v ⊗ₜ[k] b n w) := by
  classical
  have hs1 : (Function.support fun n : ℕ => c n • (a n ⊗ₜ[k] b n)) ⊆ ha.toFinset := by
    intro n hn
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hn (by simp [h0])
  have hs2 : (Function.support fun n : ℕ => c n • (a n v ⊗ₜ[k] b n w)) ⊆ ha.toFinset := by
    intro n hn
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hn (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul]

end EndTensor

section Weyl

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) (lam : Λ)
  (n : ℕ) (hn : G.coroot default lam = (n : ℤ))

/-- On the Weyl module of rank one, `E^(r) e_b = [n - a choose r] e_a` for `a + r = b`. -/
theorem weyl_E_single (i : I) (r : ℕ) (a b : Fin (n + 1)) (hab : (a : ℕ) + r = (b : ℕ)) :
    (weyl G k q lam n hn).ρ (RestrictedUq.E G.latticeDatum k q i r) (Pi.single b 1) =
      qBinomial (q ^ G.cartan.d default) (n - (a : ℕ)) r • (Pi.single a 1 : Fin (n + 1) → k) := by
  funext c
  refine (G.weylRep_E_single k q lam n hn i r c b).trans ?_
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hc : c = a
  · subst hc
    rw [if_pos hab, Pi.single_eq_same, mul_one]
  · have hca : (c : ℕ) ≠ (a : ℕ) := fun h => hc (Fin.ext h)
    rw [if_neg (by omega), Pi.single_eq_of_ne hc, mul_zero]

/-- On the Weyl module of rank one, `E^(r) e_b = 0` for `b < r`. -/
theorem weyl_E_single_eq_zero (i : I) (r : ℕ) (b : Fin (n + 1)) (h : (b : ℕ) < r) :
    (weyl G k q lam n hn).ρ (RestrictedUq.E G.latticeDatum k q i r) (Pi.single b 1) = 0 := by
  funext c
  refine (G.weylRep_E_single k q lam n hn i r c b).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- On the Weyl module of rank one, `F^(r) e_b = [a choose r] e_a` for `a = b + r`. -/
theorem weyl_F_single (i : I) (r : ℕ) (a b : Fin (n + 1)) (hab : (a : ℕ) = (b : ℕ) + r) :
    (weyl G k q lam n hn).ρ (RestrictedUq.F G.latticeDatum k q i r) (Pi.single b 1) =
      qBinomial (q ^ G.cartan.d default) (a : ℕ) r • (Pi.single a 1 : Fin (n + 1) → k) := by
  funext c
  refine (G.weylRep_F_single k q lam n hn i r c b).trans ?_
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hc : c = a
  · subst hc
    rw [if_pos hab, Pi.single_eq_same, mul_one]
  · have hca : (c : ℕ) ≠ (a : ℕ) := fun h => hc (Fin.ext h)
    rw [if_neg (by omega), Pi.single_eq_of_ne hc, mul_zero]

/-- On the Weyl module of rank one, `F^(r) e_b = 0` for `n < b + r`. -/
theorem weyl_F_single_eq_zero (i : I) (r : ℕ) (b : Fin (n + 1)) (h : n < (b : ℕ) + r) :
    (weyl G k q lam n hn).ρ (RestrictedUq.F G.latticeDatum k q i r) (Pi.single b 1) = 0 := by
  funext c
  refine (G.weylRep_F_single k q lam n hn i r c b).trans ?_
  rw [if_neg (by omega)]
  rfl

end Weyl

end LusztigRep

end QuantumGroup
