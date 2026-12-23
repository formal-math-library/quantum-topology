import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Points of a reduced affine algebra

Over an algebraically closed field a nonzero element of a reduced affine algebra is nonzero at
some point.
-/

namespace Canon

/-- A nonzero element of a reduced affine algebra over an algebraically closed field has a nonzero
value at some point. -/
theorem exists_algHom_ne_zero {k Z : Type*} [Field k] [IsAlgClosed k] [CommRing Z] [Algebra k Z]
    [IsReduced Z] [Algebra.FiniteType k Z] {z : Z} (hz : z ≠ 0) :
    ∃ τ : Z →ₐ[k] k, τ z ≠ 0 := by
  have : IsJacobsonRing Z := isJacobsonRing_of_finiteType (A := k)
  have hj : (⊥ : Ideal Z).jacobson = ⊥ :=
    (Ideal.radical_eq_jacobson ⊥).symm.trans Ideal.radical_bot_of_isReduced
  obtain ⟨m, ⟨_, hm⟩, hzm⟩ : ∃ m ∈ {J : Ideal Z | ⊥ ≤ J ∧ J.IsMaximal}, z ∉ m := by
    by_contra! h
    exact hz (by rw [← Ideal.mem_bot, ← hj]; exact (Submodule.mem_sInf).2 h)
  let : Field (Z ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (Z ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (Z ⧸ m)
  let e : k ≃ₐ[k] Z ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (Z ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  simpa [Ideal.Quotient.eq_zero_iff_mem] using hzm

end Canon
