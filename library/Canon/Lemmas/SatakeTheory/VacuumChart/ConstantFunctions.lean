import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Canon.Lemmas.RingTheory.SmoothReduced
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Functions with differential zero

Let `k` be an algebraically closed field of characteristic zero. A function on a smooth variety
over `k` with differential zero is locally constant, so functions of this kind form an algebra of
finite dimension.

## Main result

* `Algebra.finiteDimensional_range_of_derivation_eq_zero`
-/

/-- Functions with differential zero on a smooth variety are locally constant. -/
theorem Algebra.finiteDimensional_range_of_derivation_eq_zero {k A B : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] (f : A →ₐ[k] B) (hf : ∀ a, KaehlerDifferential.D k B (f a) = 0) :
    FiniteDimensional k f.range := by
  have : IsReduced B := Algebra.Smooth.isReduced_of_field k
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Finite (minimalPrimes B) := minimalPrimes.finite_of_isNoetherianRing B
  have hp (p : minimalPrimes B) : p.1.IsPrime := p.2.1.1
  have h (p : minimalPrimes B) (x : f.range) :
      algebraMap B p.1.ResidueField x ∈ (⊥ : Subalgebra k p.1.ResidueField) := by
    obtain ⟨a, ha⟩ := f.mem_range.1 x.2
    refine Algebra.mem_bot.2 (KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero ?_)
    rw [← KaehlerDifferential.map_D k k B, ← ha, hf a, map_zero]
  let φ : f.range →ₗ[k] ∀ p : minimalPrimes B, (⊥ : Subalgebra k p.1.ResidueField) :=
    LinearMap.pi fun p ↦ LinearMap.codRestrict (Subalgebra.toSubmodule ⊥)
      ((IsScalarTower.toAlgHom k B p.1.ResidueField).comp f.range.val).toLinearMap (h p)
  refine FiniteDimensional.of_injective φ ((injective_iff_map_eq_zero φ).2 fun x hx ↦ ?_)
  have hx' : (x : B) ∈ nilradical B := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    exact fun {p} h ↦ have := hp ⟨p, h⟩
      Ideal.algebraMap_residueField_eq_zero.1 (congrArg Subtype.val (congrFun hx ⟨p, h⟩))
  rw [nilradical_eq_zero] at hx'
  exact Subtype.ext hx'
