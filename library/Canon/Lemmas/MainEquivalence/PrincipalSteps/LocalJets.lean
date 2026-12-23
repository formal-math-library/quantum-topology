import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.MainEquivalence.Jets
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Functions near a zero of the coordinate

If the coordinate on the second chart of a curve has one zero, then the functions near this zero are
a local ring with the ground field as residue field.

## Main results

* `MainEquivalence.isLocalRing_jets`
* `MainEquivalence.isNilpotent_ker_jets`
-/

noncomputable section

universe u

open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- Functions near a point are a local ring. -/
theorem isLocalRing_jets [IsAlgClosed k] [IsLocalRing (C.Jets 1)] {e : ℕ} (he : e ≠ 0) :
    IsLocalRing (C.Jets e) ∧ Nonempty (C.Jets e →ₐ[k] k) := by
  have hle : Ideal.span {C.s ^ e} ≤ Ideal.span {C.s ^ 1} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ (Nat.one_le_iff_ne_zero.2 he)
  let π : C.Jets e →ₐ[k] C.Jets 1 := Ideal.Quotient.factorₐ k hle
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective hle
  have hnil (y) (hy : π y = 0) : IsNilpotent y := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    refine ⟨e, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow, pow_one]
    exact dvd_mul_right _ _
  have : IsLocalHom π.toRingHom := ⟨fun a ha ↦ by
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    obtain ⟨b, rfl⟩ := hπ b
    have h := (hnil (a * b - 1)
      (by rw [map_sub, map_mul, map_one]; exact sub_eq_zero.2 hb)).isUnit_one_add
    rw [add_sub_cancel] at h
    exact isUnit_of_mul_isUnit_left h⟩
  have := C.finiteType₁
  have : Algebra.FiniteType k (IsLocalRing.ResidueField (C.Jets 1)) :=
    .of_surjective ((Ideal.Quotient.mkₐ k _).comp (Ideal.Quotient.mkₐ k _))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  have := finite_of_finite_type_of_isJacobsonRing k (IsLocalRing.ResidueField (C.Jets 1))
  exact ⟨RingHom.domain_isLocalRing π.toRingHom, ⟨(AlgEquiv.ofBijective (Algebra.ofId k _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := IsLocalRing.ResidueField (C.Jets 1)))).symm.toAlgHom.comp
        ((IsScalarTower.toAlgHom k (C.Jets 1) _).comp π)⟩⟩

/-- Functions that vanish at the point are nilpotent. -/
theorem isNilpotent_ker_jets {e : ℕ} [IsLocalRing (C.Jets e)] (ε : C.Jets e →ₐ[k] k) :
    IsNilpotent (RingHom.ker ε.toRingHom) := by
  have := C.finiteType₁
  have : Algebra.FiniteType k (C.Jets e) := .of_surjective (Ideal.Quotient.mkₐ k _)
    Ideal.Quotient.mk_surjective
  have := isJacobsonRing_of_finiteType (A := k) (B := C.Jets e)
  have h : RingHom.ker ε.toRingHom = nilradical (C.Jets e) := by
    have : (RingHom.ker ε.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _
      fun a ↦ ⟨algebraMap k _ a, ε.commutes a⟩
    rw [IsLocalRing.eq_maximalIdeal this, ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (Ideal.radical_eq_jacobson ⊥).symm
  rw [h]
  exact IsNoetherianRing.isNilpotent_nilradical _

end MainEquivalence

end
