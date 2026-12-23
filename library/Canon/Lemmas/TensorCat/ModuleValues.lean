/-
Modules of finite length and semisimple modules: the values used as examples and
non-examples of the categorical notions.
-/
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Some modules that have, or fail to have, finite length or semisimplicity

Facts about concrete modules, stated with Mathlib's `IsFiniteLength` and
`IsSemisimpleModule` only:

* the integers, as a module over themselves, neither have finite length nor are semisimple;
* the cyclic group of order four has finite length over the integers and is not semisimple;
* the endomorphisms of a vector space of countably infinite dimension are not finite
  dimensional.
-/

namespace TensorCat

/-- The integers are not a module of finite length over themselves. -/
theorem not_isFiniteLength_int : ¬ IsFiniteLength ℤ ℤ := by
  intro h
  have : IsArtinianRing ℤ := (isFiniteLength_iff_isNoetherian_isArtinian.1 h).2
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- The integers are not a semisimple module over themselves. -/
theorem not_isSemisimpleModule_int : ¬ IsSemisimpleModule ℤ ℤ := by
  intro h
  have : IsArtinianRing ℤ := (inferInstance : IsArtinian ℤ ℤ)
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-- The cyclic group of order four has finite length as a module over the integers. -/
theorem isFiniteLength_zmod_four : IsFiniteLength ℤ (ZMod 4) :=
  isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩

/-- The cyclic group of order four is not a semisimple module over the integers: the
subgroup `{0, 2}` has no complement. -/
theorem not_isSemisimpleModule_zmod_four : ¬ IsSemisimpleModule ℤ (ZMod 4) := by
  intro h
  obtain ⟨N', hN'⟩ := exists_isCompl (Submodule.span ℤ {(2 : ZMod 4)})
  have h2 : (2 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} := Submodule.subset_span rfl
  -- the complement contains a generator, hence everything
  have htop : (1 : ZMod 4) ∈ N' := by
    have h1 : (1 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} ⊔ N' := by
      rw [hN'.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    -- `c • 2` is `0` or `2`
    have hc : c • (2 : ZMod 4) = 0 ∨ c • (2 : ZMod 4) = 2 := by
      have htwo : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
      rcases Int.emod_two_eq_zero_or_one c with h0 | h0
      · left
        obtain ⟨d, rfl⟩ := Int.dvd_of_emod_eq_zero h0
        rw [mul_smul, smul_comm, htwo, smul_zero]
      · right
        have hc' : c = 2 * (c / 2) + 1 := by omega
        rw [hc', add_smul, one_smul, mul_smul, smul_comm, htwo, smul_zero, zero_add]
    rcases hc with hc | hc
    · rw [hc, zero_add] at hab
      exact hab ▸ hb
    · rw [hc] at hab
      have hb' : b = -1 := by
        have : b = 1 - 2 := by rw [← hab]; ring
        rw [this]; decide
      have : (1 : ZMod 4) = -b := by rw [hb']; simp
      rw [this]
      exact N'.neg_mem hb
  have h2' : (2 : ZMod 4) ∈ N' := by
    have : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
    rw [this]
    exact N'.smul_mem _ htop
  have : (2 : ZMod 4) ∈ Submodule.span ℤ {(2 : ZMod 4)} ⊓ N' := ⟨h2, h2'⟩
  rw [hN'.inf_eq_bot] at this
  exact absurd ((Submodule.mem_bot ℤ).1 this) (by decide)

/-- The endomorphisms of the vector space with basis the natural numbers are not finite
dimensional: evaluation at a basis vector maps them onto the space itself. -/
theorem not_finite_end_finsupp_nat (k : Type*) [Field k] :
    ¬ Module.Finite k ((ℕ →₀ k) →ₗ[k] (ℕ →₀ k)) := by
  intro h2
  let ev : ((ℕ →₀ k) →ₗ[k] (ℕ →₀ k)) →ₗ[k] (ℕ →₀ k) :=
    LinearMap.applyₗ (Finsupp.single 0 1)
  have hev : Function.Surjective ev := fun v =>
    ⟨LinearMap.smulRight (Finsupp.lapply 0) v, by simp [ev]⟩
  have h3 : Module.Finite k (ℕ →₀ k) := Module.Finite.of_surjective ev hev
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

end TensorCat
