import Canon.Lemmas.MainEquivalence.Scaling.InverseImageElements

/-!
# Torsion elements and inverse images

Let functions act locally nilpotently on a module over the differential operators. Then its inverse
images vanish where they generate the unit ideal. The converse holds for basic open subsets.

## Main results

* `DerivedGeometry.SmoothCrystals.IsInverseImage.isZero_of_forall_exists_pow`
* `DerivedGeometry.SmoothCrystals.IsInverseImage.exists_pow_smul_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra.Smooth k R] {φ : R →ₐ[k] S} {M : ModuleCat.{u} (differentialOperators k R)}
  {N : ModuleCat.{u} (differentialOperators k S)} (h : IsInverseImage φ M N)

include h

/-- **Inverse images of torsion modules** vanish where the functions generate the unit ideal. -/
theorem IsInverseImage.isZero_of_forall_exists_pow {ι : Sort*} {x : ι → R}
    (hx : (Ideal.span (Set.range x)).map φ = ⊤)
    (hM : ∀ j (m : M), ∃ c : ℕ, (mulOperator (x j) : differentialOperators k R) ^ c • m = 0) :
    IsZero N := by
  obtain ⟨u, hu, hspan, -⟩ := h.exists_elements
  let _ : Module S N := Module.compHom N (mulOperator (k := k) (A := S)).toRingHom
  have hu₀ (m : M) : u m = 0 := by
    have h₁ : (Ideal.torsionOf S N (u m)).radical = ⊤ := by
      refine eq_top_iff.2 (hx ▸ Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_))
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hM j m
      refine ⟨c, (hu (mulOperator (φ (x j) ^ c)) (mulOperator (x j) ^ c) (fun r => ?_) m).trans
        (hc ▸ map_zero u)⟩
      rw [← map_pow, ← map_pow]
      exact (map_mul φ _ r).symm
    have h₂ : (1 : S) ∈ Ideal.torsionOf S N (u m) :=
      (Ideal.eq_top_iff_one _).1 (Ideal.radical_eq_top.1 h₁)
    exact (one_smul S (u m)).symm.trans h₂
  have hN (y : N) : y = 0 := (AddSubgroup.closure_le ⊥).2 (by
    rintro _ ⟨s, m, rfl⟩
    rw [hu₀, smul_zero]
    exact zero_mem _) (hspan y)
  have : Subsingleton N := ⟨fun a b => (hN a).trans (hN b).symm⟩
  exact ModuleCat.isZero_of_subsingleton N

/-- Functions that are invertible on no part of the support act locally nilpotently. -/
theorem IsInverseImage.exists_pow_smul_eq_zero {x : R}
    (hx : letI := φ.toRingHom.toAlgebra; IsLocalization.Away x S) (hN : IsZero N) (m : M) :
    ∃ c : ℕ, (mulOperator x : differentialOperators k R) ^ c • m = 0 := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (φ.commutes c).symm
  obtain ⟨i⟩ := h
  have : IsLocalizedModule (.powers x) (TensorProduct.mk R S M 1) := 
    (isLocalizedModule_iff_isBaseChange (.powers x) S _).2 (TensorProduct.isBaseChange R M S)
  have h₀ : TensorProduct.mk R S M 1 m = 0 := by
    have := ModuleCat.subsingleton_of_isZero (hN.of_iso i)
    exact this.elim _ _
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := (IsLocalizedModule.eq_zero_iff (.powers x) _).1 h₀
  refine ⟨c, Eq.trans ?_ hc⟩
  rw [← map_pow]
  rfl

end DerivedGeometry.SmoothCrystals

end
