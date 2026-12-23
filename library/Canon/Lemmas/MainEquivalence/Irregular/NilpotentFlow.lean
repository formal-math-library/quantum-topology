import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.MainEquivalence.Chart.Exponential
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The flow of a locally nilpotent derivation

In characteristic zero a locally nilpotent derivation of an algebra comes from an action of the
additive group.

## Main results

* `Derivation.exists_flow`
-/

noncomputable section

open Module.End (locExp truncExp_apply)
open Polynomial TensorProduct

/-- **The flow of a locally nilpotent derivation** `θ`: a flat map of algebras `α` to polynomials
that is the identity at `0` and differentiates to `θ`. -/
theorem Derivation.exists_flow {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {θ : Derivation k A A} (hθ : ∀ a, ∃ n, θ^[n] a = 0) :
    ∃ α : A →ₐ[k] A ⊗[k] k[X], α.toRingHom.Flat ∧
      (∀ a, (derivative' (R := k)).onSecondFactor (α a) = α (θ a)) ∧
        (∀ a, Algebra.TensorProduct.lift (AlgHom.id k A) (aeval 0) (fun _ _ ↦ .all _ _) (α a) = a) ∧
          ∀ a, θ a = 0 → α a = a ⊗ₜ 1 := by
  let D : Derivation k (A ⊗[k] k[X]) (A ⊗[k] k[X]) := (1 ⊗ₜ[k] X : A ⊗[k] k[X]) • θ.onFirstFactor
  have hD (n : ℕ) (a : A) (p : k[X]) :
      ((D : Module.End k (A ⊗[k] k[X])) ^ n) (a ⊗ₜ p) = θ^[n] a ⊗ₜ (X ^ n * p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [one_mul]; rfl)
  have hD0 (z : A ⊗[k] k[X]) : ∃ n, ((D : Module.End k (A ⊗[k] k[X])) ^ n) z = 0 := by
    induction z with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hN,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hM, add_zero]⟩
    | tmul a p =>
      obtain ⟨N, hN⟩ := hθ a
      exact ⟨N, by rw [hD, hN, zero_tmul]⟩
  let E : A ⊗[k] k[X] →ₐ[k] A ⊗[k] k[X] := AlgHom.ofLinearMap (locExp (D : Module.End k _) hD0)
    (by
      have h : ((D : Module.End k (A ⊗[k] k[X])) ^ 1) 1 = 0 := by
        rw [pow_one]
        exact D.map_one_eq_zero
      rw [Module.End.locExp_apply_eq_truncExp hD0 h le_rfl, truncExp_apply]
      simp)
    (SatakeTheory.CoarseFunctor.locExp_mul hD0 fun a b ↦ D.leibniz a b)
  have hE {a : A} {N : ℕ} (hN : θ^[N] a = 0) {I : ℕ} (hI : N ≤ I) : E (a ⊗ₜ 1) =
      ∑ n ∈ Finset.range I, (n.factorial : k)⁻¹ • (θ^[n] a ⊗ₜ (X ^ n)) := by
    refine (Module.End.locExp_apply_eq_truncExp (N := N) hD0 (by rw [hD, hN, zero_tmul]) hI).trans
      ?_
    rw [truncExp_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hD, mul_one]
  refine ⟨E.comp Algebra.TensorProduct.includeLeft, ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · exact RingHom.Flat.comp (f := algebraMap A (A ⊗[k] k[X])) (g := E.toRingHom)
      (RingHom.flat_algebraMap_iff.2 inferInstance)
        (RingHom.Flat.of_bijective (Module.End.locExpEquiv _ hD0).bijective)
  · obtain ⟨N, hN⟩ := hθ a
    have hN' : θ^[N] (θ a) = 0 := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hN, map_zero]
    refine (congrArg _ (hE hN (Nat.le_succ N))).trans (Eq.trans ?_ (hE hN' le_rfl).symm)
    rw [map_sum, Finset.sum_range_succ']
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ ?_) ?_).trans (add_zero _)
    · rw [map_smul]
      refine (congrArg _ (LinearMap.lTensor_tmul _ _ _ _)).trans ?_
      have h1 : ((n + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have h : derivative (X ^ (n + 1) : k[X]) = ((n + 1 : ℕ) : k) • X ^ n := by
        rw [derivative_X_pow_succ, smul_eq_C_mul, Nat.cast_succ]
      refine (congrArg (fun p ↦ _ • (θ^[n + 1] a ⊗ₜ[k] p)) h).trans ?_
      rw [tmul_smul, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ h1, one_mul, Function.iterate_succ_apply]
    · rw [map_smul]
      refine (congrArg _ ((LinearMap.lTensor_tmul _ _ _ _).trans ?_)).trans (smul_zero _)
      exact (congrArg (_ ⊗ₜ[k] ·) derivative_one).trans (tmul_zero _ _)
  · obtain ⟨N, hN⟩ := hθ a
    refine (congrArg _ (hE hN (Nat.le_succ N))).trans ?_
    rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ ↦ ?_]
    · simp
    · simp
  · refine (hE (N := 1) ha le_rfl).trans ?_
    simp
