/-
Morita contexts between the ground ring and itself.
-/
import Canon.Lemmas.Morita.Pairing

/-!
# Morita contexts between the ground ring and itself

Let `k` be a commutative ring, regarded as an algebra over itself. On a bimodule over `k` and
`k` both actions are the scalar multiplication. For a Morita context `(M, N, ε, η)` between `k`
and `k` this gives `ε (n ⊗ m) • n' = η⁻¹ (m ⊗ n') • n`, and over a field the two pairings
coincide: `η⁻¹ (m ⊗ n) = ε (n ⊗ m)`.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {X : Type*}
  [AddCommGroup X] [Module k X]

/-- The left action of the ground ring on a bimodule is the scalar multiplication. -/
theorem lsmul_eq_smul (s : Bimodule k k B X) (a : k) (x : X) : s.lsmul a x = a • x := by
  have h := LinearMap.congr_fun (s.lsmul.commutes a) x
  rwa [Algebra.algebraMap_self_apply, Module.algebraMap_end_apply] at h

/-- The right action of the ground ring on a bimodule is the scalar multiplication. -/
theorem rsmul_op_eq_smul (s : Bimodule k B k X) (a : k) (x : X) : s.rsmul (op a) x = a • x := by
  have h := LinearMap.congr_fun (s.rsmul.commutes a) x
  rwa [MulOpposite.algebraMap_apply, Algebra.algebraMap_self_apply,
    Module.algebraMap_end_apply] at h

end Bimodule

namespace Context

open Bimodule

/-- In a Morita context between the ground ring and itself,
`ε (n ⊗ m) • n' = η⁻¹ (m ⊗ n') • n`. -/
theorem pairA_smul_eq {k : Type u} [CommRing k] (f : Context (Alg2.of k k) (Alg2.of k k))
    (n n' : f.N.carrier) (m : f.M.carrier) : f.pairA n m • n' = f.pairB m n' • n := by
  have h := f.lsmul_pairA n m n'
  rwa [lsmul_eq_smul, rsmul_op_eq_smul] at h

/-- In a Morita context between the ground ring and itself,
`ε (n ⊗ m) * ε (n' ⊗ m') = η⁻¹ (m ⊗ n') * ε (n ⊗ m')`. -/
theorem pairA_mul_pairA {k : Type u} [CommRing k] (f : Context (Alg2.of k k) (Alg2.of k k))
    (n n' : f.N.carrier) (m m' : f.M.carrier) :
    f.pairA n m * f.pairA n' m' = f.pairB m n' * f.pairA n m' := by
  have h := congrArg (fun z => f.pairA z m') (f.pairA_smul_eq n n' m)
  simpa only [pairA, map_smul, LinearMap.smul_apply, smul_eq_mul] using h

/-- Over a field, the two pairings of a Morita context between the ground field and itself
coincide: `η⁻¹ (m ⊗ n) = ε (n ⊗ m)`. -/
theorem pairB_eq_pairA {k : Type u} [Field k] (f : Context (Alg2.of k k) (Alg2.of k k))
    (m : f.M.carrier) (n : f.N.carrier) : f.pairB m n = f.pairA n m := by
  by_cases h : ∃ m', f.pairA n m' ≠ 0
  · obtain ⟨m', hm'⟩ := h
    exact (mul_right_cancel₀ hm' (f.pairA_mul_pairA n n m m')).symm
  · have h₀ : ∀ m', f.pairA n m' = 0 := fun m' => not_not.1 fun hm' => h ⟨m', hm'⟩
    obtain ⟨n₀, m₀, h₁⟩ := f.exists_pairA_ne_zero
    have h₂ := f.pairA_mul_pairA n₀ n m m₀
    rw [h₀ m₀, mul_zero] at h₂
    rw [h₀ m]
    exact (mul_eq_zero.1 h₂.symm).resolve_right h₁

end Context

end Morita
