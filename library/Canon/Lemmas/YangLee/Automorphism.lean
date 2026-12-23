/-
Automorphisms of the complex numbers that move the square root of five.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# A field automorphism of `ℂ` with `√5 ↦ -√5`

* `YangLee.exists_ringEquiv_sqrt_five`: the conjugation of `ℤ[√5]` extends to `ℂ`.
-/

noncomputable section

namespace YangLee

/-- Five is not the square of an integer. -/
theorem five_ne_mul_self (n : ℤ) : (5 : ℤ) ≠ n * n := by
  intro h
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- **Some field automorphism of `ℂ` sends `√5` to `-√5`.** -/
theorem exists_ringEquiv_sqrt_five :
    ∃ σ : ℂ ≃+* ℂ, σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ) := by
  let r : {r : ℂ // r * r = ((5 : ℤ) : ℂ)} :=
    ⟨((√5 : ℝ) : ℂ), by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp⟩
  have : Fact (∀ n : ℕ, (5 : ℤ) ≠ (n * n : ℕ)) := ⟨fun n => by
    simpa using five_ne_mul_self n⟩
  let _ : Algebra (ℤ√(5 : ℤ)) ℂ := (Zsqrtd.lift r).toAlgebra
  have : FaithfulSMul (ℤ√(5 : ℤ)) ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Zsqrtd.lift_injective r five_ne_mul_self)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ℤ√(5 : ℤ)) ℂ
  let τ : ℤ√(5 : ℤ) ≃+* ℤ√(5 : ℤ) := starRingAut
  let e : Algebra.adjoin (ℤ√(5 : ℤ)) (Set.range ((↑) : s → ℂ)) ≃+*
      Algebra.adjoin (ℤ√(5 : ℤ)) (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ).trans hs.1.aevalEquiv.toRingEquiv)
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  have hroot : ∀ z : ℤ√(5 : ℤ), IsAlgClosure.equivOfEquiv ℂ ℂ e (algebraMap _ ℂ z) =
      algebraMap _ ℂ (τ z) := by
    intro z
    have h1 : e (algebraMap _ _ z) = algebraMap _ _ (τ z) := by
      simp [e]
      exact hs.1.aevalEquiv.commutes (τ z)
    have h2 := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e
      (algebraMap (ℤ√(5 : ℤ)) (Algebra.adjoin (ℤ√(5 : ℤ)) (Set.range ((↑) : s → ℂ))) z)
    rw [h1] at h2
    rwa [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
  have hz : algebraMap (ℤ√(5 : ℤ)) ℂ ⟨0, 1⟩ = ((√5 : ℝ) : ℂ) := by
    simp [RingHom.algebraMap_toAlgebra, r]
  have h := hroot ⟨0, 1⟩
  rw [hz] at h
  rw [h]
  change Zsqrtd.lift r (star (⟨0, 1⟩ : ℤ√(5 : ℤ))) = _
  simp [r, Zsqrtd.star_mk]

end YangLee

end
