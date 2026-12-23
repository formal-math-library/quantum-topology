import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Setting the variable of a power series ring to zero in a module

For a module `K` over the power series ring `k⟦X⟧`, the base change of `K` along the constant
coefficient map `k⟦X⟧ → k` is the quotient `K / X K`: we prove the part of this used in the
library, that `1 ⊗ x` vanishes in `k ⊗ K` exactly when `x` is a multiple of `X`
(`PowerSeries.one_tmul_eq_zero_iff`).
-/

open TensorProduct

namespace PowerSeries

variable {k : Type*} [CommRing k] {K : Type*} [AddCommGroup K] [Module (PowerSeries k) K]

/-- A power series differs from its constant term by a multiple of `X`. -/
theorem exists_eq_C_add_X_mul (r : PowerSeries k) :
    ∃ s : PowerSeries k, r = C (constantCoeff r) + X * s := by
  have h : (X : PowerSeries k) ∣ r - C (constantCoeff r) := by
    rw [X_dvd_iff]
    simp
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [← hs]; ring⟩

/-- Setting the variable to zero: for a module `K` over `k⟦X⟧`, with `k` regarded as a
`k⟦X⟧`-algebra through the constant coefficient, the element `1 ⊗ x` of `k ⊗ K` vanishes exactly
when `x` is a multiple of `X`. -/
theorem one_tmul_eq_zero_iff (x : K) :
    letI : Algebra (PowerSeries k) k := (constantCoeff : PowerSeries k →+* k).toAlgebra
    (1 : k) ⊗ₜ[PowerSeries k] x = 0 ↔ ∃ y : K, x = (X : PowerSeries k) • y := by
  let : Algebra (PowerSeries k) k := (constantCoeff : PowerSeries k →+* k).toAlgebra
  have hsmul : ∀ (r : PowerSeries k) (c : k), r • c = constantCoeff r * c := fun r c => rfl
  constructor
  · intro h
    -- the submodule of multiples of `X`
    let N : Submodule (PowerSeries k) K := LinearMap.range (LinearMap.lsmul (PowerSeries k) K X)
    have hN : ∀ z : K, z ∈ N ↔ ∃ y, z = (X : PowerSeries k) • y := by
      intro z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
    have key : ∀ (r : PowerSeries k) (c : k) (z : K),
        C (constantCoeff r * c) • z - r • C c • z ∈ N := by
      intro r c z
      obtain ⟨s, hs⟩ := exists_eq_C_add_X_mul r
      rw [hN]
      refine ⟨-(s • C c • z), ?_⟩
      have h3 : r • C c • z =
          C (constantCoeff r) • C c • z + (X : PowerSeries k) • s • C c • z := by
        conv_lhs => rw [hs]
        rw [add_smul, mul_smul]
      rw [h3, map_mul, mul_smul, smul_neg]
      abel
    let f : k →ₗ[PowerSeries k] K →ₗ[PowerSeries k] K ⧸ N :=
      { toFun := fun c => N.mkQ ∘ₗ LinearMap.lsmul (PowerSeries k) K (C c)
        map_add' := fun c d => by
          ext z
          simp
        map_smul' := fun r c => by
          ext z
          simp only [hsmul, LinearMap.coe_comp, Function.comp_apply, LinearMap.lsmul_apply,
            Submodule.mkQ_apply, RingHom.id_apply, LinearMap.smul_apply]
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          exact key r c z }
    have h1 := congrArg (TensorProduct.lift f) h
    simp only [TensorProduct.lift.tmul, map_zero] at h1
    have h2 : f 1 x = Submodule.Quotient.mk x := by
      simp [f]
    rw [h2, Submodule.Quotient.mk_eq_zero, hN] at h1
    exact h1
  · rintro ⟨y, rfl⟩
    rw [← TensorProduct.smul_tmul, hsmul]
    simp

end PowerSeries
