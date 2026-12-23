import Canon.Other.Proofs.Lemmas.Algebra.StructureConstantsPBW
import Canon.Other.Proofs.Lemmas.FiniteType.Weil.Basic

/-!
# Symmetrisation into the enveloping algebra is injective

The operators of left multiplication on polynomials give a representation of the enveloping
algebra in which a symmetrised monomial acts on `1` as that monomial up to lower degree.

## Main results

* `Canon.FiniteType.Weil.MetrisedConstants.sym_injective`
-/

noncomputable section

namespace Canon.FiniteType.Weil.MetrisedConstants

open MvPolynomial StructureConstantsPBW

variable {R β : Type*} [CommRing R] [Algebra ℚ R] [Fintype β] (g : MetrisedConstants R β)

/-- The representation of the enveloping algebra on polynomials by left multiplication. -/
def polyRep [LinearOrder β] : g.Env →ₐ[R] Module.End R (MvPolynomial β R) :=
  g.envLift (leftMul g.f) fun a b ↦ LinearMap.ext fun p ↦ by
    simpa [CommutatorAt] using
      leftMul_commutator g.f g.swap_left g.f_self g.jacobi a b p

variable [LinearOrder β]

/-- A symmetrised monomial acts on `1` as that monomial up to lower degree. -/
theorem polyRep_symLevel_sub_mem : ∀ (n : ℕ) (M : β →₀ ℕ), M.degree = n →
    g.polyRep (g.symLevel n (monomial M 1)) 1 - monomial M 1 ∈ degreeBelow R β n
  | 0, M, h => by
    obtain rfl : M = 0 := (Finsupp.degree_eq_zero_iff M).1 h
    simp [symLevel]
  | n + 1, M, h => by
    classical
    set q : R := algebraMap ℚ R (1 / (n + 1))
    have hq : q * (n + 1 : ℕ) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_one (algebraMap ℚ R)]
      congr 1
      push_cast
      field_simp
    have hsum : ∑ a, (M a : R) = ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_sum, ← h, Finsupp.degree_eq_sum]
    have hterm : ∀ a, leftMul g.f a
        (g.polyRep (g.symLevel n (pderiv a (monomial M 1))) 1) - (M a : R) • monomial M 1 ∈
          degreeBelow R β (n + 1) := fun a ↦ by
      rw [pderiv_monomial, one_mul, ← mul_one (M a : R), ← smul_eq_mul, ← smul_monomial,
        smul_eq_mul, mul_one, map_smul, map_smul, LinearMap.smul_apply, map_smul, ← smul_sub]
      rcases Nat.eq_zero_or_pos (M a) with h0 | hpos
      · simp [h0]
      obtain ⟨hadd, hdeg⟩ := degree_tsub_single (β := β) (M := M) (b := a)
        (Finsupp.mem_support_iff.2 hpos.ne')
      refine Submodule.smul_mem _ _ ?_
      have hd : (M - Finsupp.single a 1).degree = n := by omega
      have h1 := leftMul_mem_degreeBelow g.f a (polyRep_symLevel_sub_mem n _ hd)
      have h2 := leftMul_sub_mem g.f a (M - Finsupp.single a 1)
      rw [hd, hadd] at h2
      rw [map_sub] at h1
      have h3 := add_mem h1 h2
      rwa [sub_add_sub_cancel] at h3
    have key : g.polyRep (g.symLevel (n + 1) (monomial M 1)) 1 - monomial M 1 =
        q • ∑ a, (leftMul g.f a (g.polyRep (g.symLevel n (pderiv a (monomial M 1))) 1) -
          (M a : R) • monomial M 1) := by
      rw [Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul, hsum, smul_smul, hq, one_smul]
      simp only [symLevel, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, map_smul, map_sum, map_mul, Module.End.mul_apply]
      simp only [polyRep, envLift_gen, q]
      rfl
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ hterm a)

omit [LinearOrder β] in
/-- The Poincaré–Birkhoff–Witt theorem: symmetrisation is injective. -/
theorem sym_injective [DecidableEq β] : Function.Injective g.sym := by
  let _ := LinearOrder.lift' (Fintype.equivFin β) (Equiv.injective _)
  refine injective_of_leading g.sym ((LinearMap.applyₗ (1 : MvPolynomial β R)) ∘ₗ
    g.polyRep.toLinearMap) fun M ↦ ?_
  have e : g.sym (monomial M 1) = g.symLevel M.degree (monomial M 1) := by
    rw [sym]
    simpa using (basisMonomials β R).constr_basis R
      (fun m ↦ g.symLevel m.degree (monomial m 1)) M
  rw [e]
  convert g.polyRep_symLevel_sub_mem M.degree M rfl using 2
  simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply]

end Canon.FiniteType.Weil.MetrisedConstants
