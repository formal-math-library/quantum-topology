import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Reflections as conjugations

The reflections of the characters of a torus come from points of the group that normalise the torus.

## Main results

* `MainEquivalence.exists_comp_pointConjugationHom_eq`: the reflection of a root is the conjugation
  by a point.
-/

universe u

open HopfAlgebra

noncomputable section

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ}

/-- **Reflections are conjugations**: the reflection of a root on the characters of a torus is given
by a point of the group that normalises the torus. -/
theorem exists_comp_pointConjugationHom_eq [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {J Y : Type*} [AddCommGroup Y] {R : RootDatum J Λ Y}
    (F : RootDecomposition φ R) (i : J) : ∃ g : H →ₐ[k] k, φ.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (R.reflection i).toAddMonoidHom).comp φ := by
  let w : Points k H k := rootPoint (F.rootCurve i) (1 : k) *
    rootPoint (F.rootCurve (R.reflectionPerm i i)) (-1 : k) * rootPoint (F.rootCurve i) (1 : k)
  have := finiteType_addMonoidAlgebra k Λ
  have : UniqueSums Λ :=
    (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k Λ) := NoZeroDivisors.to_isDomain _
  refine ⟨(w⁻¹).val.ofConv, BialgHom.ext fun a => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun χ => ?_)⟩
  rw [map_sub, sub_eq_zero]
  let t := (AddMonoidAlgebra.lift k k Λ).symm χ
  have ht : AddMonoidAlgebra.lift k k Λ t = χ := Equiv.apply_symm_apply _ χ
  have h₁ : w⁻¹ * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) t * w =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ)
        (t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom)) := by
    rw [mul_assoc, F.reflection_torusPoint i t, inv_mul_cancel_left]
  have h₂ := apply_conj (w⁻¹).val (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) t).val a
  rw [show ((w⁻¹).val)⁻¹ = w.val from inv_eq_of_mul_eq_one_right w.inv_mul, ← Units.val_mul,
    ← Units.val_mul, h₁] at h₂
  have h₃ : AddMonoidAlgebra.lift k k Λ
      (t.comp (AddMonoidHom.toMultiplicative (R.reflection i).toAddMonoidHom)) =
        χ.comp (AddMonoidAlgebra.mapDomainBialgHom k (R.reflection i).toAddMonoidHom : _ →ₐ[k] _) :=
    algHom_ext_single fun y => by simp [t]
  exact (DFunLike.congr_fun ht (φ (pointConjugation (w⁻¹).val.ofConv a))).symm.trans
    (h₂.symm.trans (DFunLike.congr_fun h₃ (φ a)))

end MainEquivalence
