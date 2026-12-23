/-
Complexes whose homology is not that of a tower.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Homology

/-!
# Complexes that give no tower

On a tower the variable is onto, and its kernel has rank one.  So a complex without differential does
not give a tower if the variable does not reach one of its generators, or takes two of them to zero.

## Main results

* `MonopoleFloer.not_nonempty_linearEquiv_of_column`: a generator that is not reached.
* `MonopoleFloer.not_nonempty_linearEquiv_of_rows`: two generators that go to zero.
-/

open scoped Polynomial

namespace MonopoleFloer

variable {R : Type*} [CommRing R] [Nontrivial R] {G : Type*} {k v : G → G → R}
  (hk : ∀ x y, k x y = 0)
include hk

/-- On a tower the variable is onto. -/
theorem not_nonempty_linearEquiv_of_column {t : G} (hv : ∀ x, v x t = 0) :
    ¬ Nonempty (matrixModuleHomology k v ≃ₗ[R[X]] Module.AEval' (lower R)) := by
  rw [matrixModuleHomology, matrixEndomorphism_eq_zero hk]
  rintro ⟨f⟩
  obtain ⟨g⟩ := nonempty_polynomialHomology_zero_equiv (matrixEndomorphism v)
  let f' := g.symm.trans f
  have h1 : Finsupp.lapply t ∘ₗ matrixEndomorphism v = 0 := Finsupp.lhom_ext fun x r => by
    have h2 : (∑ᶠ y, Finsupp.single y (v x y)) t = 0 :=
      finsum_induction (fun w : G →₀ R => w t = 0) rfl (fun a b ha hb => by simp [ha, hb])
        fun y => by
          obtain rfl | hy := eq_or_ne y t
          · simp [hv]
          · simp [hy]
    simp [matrixEndomorphism, h2]
  obtain ⟨w, hw⟩ := (Module.AEval'.of (lower R)).surjective (f' (.of _ (.single t 1)))
  have h2 : (Polynomial.X : R[X]) • Module.AEval'.of (lower R) (w.mapDomain Nat.succ) =
      f' (.of _ (.single t 1)) := by
    rw [Module.AEval'.X_smul_of, ← hw, lower, Finsupp.lcomapDomain_apply,
      Finsupp.comapDomain_mapDomain _ Nat.succ_injective]
  obtain ⟨z, hz⟩ := (Module.AEval'.of (matrixEndomorphism v)).surjective
    (f'.symm (.of _ (w.mapDomain Nat.succ)))
  have h3 := congrArg f'.symm h2
  rw [map_smul, ← hz, Module.AEval'.X_smul_of, f'.symm_apply_apply] at h3
  have h4 := LinearMap.congr_fun h1 z
  rw [LinearMap.comp_apply, (Module.AEval'.of _).injective h3] at h4
  simp at h4

/-- On a tower the kernel of the variable has rank one. -/
theorem not_nonempty_linearEquiv_of_rows {x y : G} (hxy : x ≠ y) (hx : ∀ z, v x z = 0)
    (hy : ∀ z, v y z = 0) :
    ¬ Nonempty (matrixModuleHomology k v ≃ₗ[R[X]] Module.AEval' (lower R)) := by
  rw [matrixModuleHomology, matrixEndomorphism_eq_zero hk]
  rintro ⟨e⟩
  obtain ⟨g⟩ := nonempty_polynomialHomology_zero_equiv (matrixEndomorphism v)
  let f : (G →₀ R) ≃ₗ[R] (ℕ →₀ R) := (Module.AEval'.of (matrixEndomorphism v)).trans
    (((g.symm.trans e).restrictScalars R).trans (Module.AEval'.of (lower R)).symm)
  have hf (w : G →₀ R) : lower R (f w) = f (matrixEndomorphism v w) := by
    apply (Module.AEval'.of (lower R)).injective
    simp [f, ← Module.AEval'.X_smul_of]
  have h0 {t : G} (ht : ∀ z, v t z = 0) : f (.single t 1) = Finsupp.single 0 (f (.single t 1) 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simpa [lower, matrixEndomorphism, ht] using DFunLike.congr_fun (hf (.single t 1)) n
  have h1 : f (.single x (f (.single y 1) 0)) = f (.single y (f (.single x 1) 0)) := by
    rw [← mul_one (f (.single y 1) 0), ← mul_one (f (.single x 1) 0), ← smul_eq_mul, ← smul_eq_mul,
      ← Finsupp.smul_single, ← Finsupp.smul_single, map_smul, map_smul, h0 hx, h0 hy]
    simp [mul_comm]
  have h2 : f (.single y 1) 0 = 0 := by
    simpa [hxy.symm] using DFunLike.congr_fun (f.injective h1) x
  have h3 : f (.single y 1) = 0 := by rw [h0 hy, h2, Finsupp.single_zero]
  simpa using f.map_eq_zero_iff.1 h3

end MonopoleFloer
