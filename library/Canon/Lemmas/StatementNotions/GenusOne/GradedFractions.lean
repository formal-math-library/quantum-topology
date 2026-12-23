/-
Algebras whose strongly graded extensions are étale.
-/
import Canon.Lemmas.StatementNotions.GenusOne.StronglyGraded
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Fractions of degree zero

Let `A` be a commutative ring over the complex numbers that is graded by a finite group, with units
of every degree. If the elements of degree zero are the fractions of the elements of a subring `O`
with some denominators, then `A` is étale over `O`.

## Main result

* `StatementNotions.GenusOne.formallyEtale_of_graded`
-/

open DirectSum

namespace StatementNotions.GenusOne

/-- **A graded ring is étale over a ring whose fractions are the elements of degree zero.** -/
theorem formallyEtale_of_graded {O A Γ : Type*} [CommRing O] [Algebra ℂ O] [CommRing A]
    [Algebra ℂ A] [Algebra O A] [IsScalarTower ℂ O A] [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ]
    (𝒜 : Γ → Submodule ℂ A) [GradedAlgebra 𝒜] (hO : Function.Injective (algebraMap O A))
    (h1 : ∀ γ, ∃ u ∈ 𝒜 γ, ∃ v ∈ 𝒜 (-γ), u * v = 1) (T : Submonoid O)
    (hT : ∀ t ∈ T, IsUnit (algebraMap O A t)) (h0 : ∀ a, algebraMap O A a ∈ 𝒜 0)
    (h : ∀ z ∈ 𝒜 0, ∃ t ∈ T, ∃ a, algebraMap O A a = algebraMap O A t * z) :
    Algebra.FormallyEtale O A ∧ Algebra.EssFiniteType O A := by
  let R := Localization T
  let f : R →ₐ[O] A := IsLocalization.liftAlgHom (M := T) (f := Algebra.ofId O A) fun t => hT t t.2
  let _ : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower O R A := .of_algebraMap_eq fun a => (f.commutes a).symm
  -- the localisation has degree zero
  have hR0 (r : R) : f r ∈ 𝒜 0 := by
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq T r
    have h := congrArg f (IsLocalization.mk'_spec R a t)
    rw [map_mul, f.commutes, f.commutes] at h
    have h2 := coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) (a := f (IsLocalization.mk' R a t))
      (h0 t)
    rw [add_zero, h, decompose_of_mem_same 𝒜 (h0 a), ← h] at h2
    rw [(hT t t.2).mul_right_cancel h2]
    exact SetLike.coe_mem _
  let ℬ : Γ → Submodule R A := fun γ =>
    { (𝒜 γ).toAddSubmonoid with
      smul_mem' := fun r a ha => by
        have := SetLike.mul_mem_graded (hR0 r) ha
        rw [zero_add] at this
        exact this }
  let _ : GradedAlgebra ℬ :=
    { one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := 𝒜) ha hb
      decompose' := fun a => decompose 𝒜 a
      left_inv := Decomposition.left_inv (ℳ := 𝒜)
      right_inv := Decomposition.right_inv (ℳ := 𝒜) }
  have : Algebra.Etale R A := by
    refine etale_of_forall_one_mem_mul ℬ ((IsLocalization.lift_injective_iff _).mpr fun x y =>
      ⟨fun hxy => ?_, fun hxy => congrArg _ (hO hxy)⟩) (fun z hz => ?_) fun γ => ?_
    · exact (f.commutes x).symm.trans ((congrArg f hxy).trans (f.commutes y))
    · obtain ⟨t, ht, a, hta⟩ := h z hz
      refine ⟨IsLocalization.mk' R a ⟨t, ht⟩, (hT t ht).mul_right_cancel ?_⟩
      change f _ * _ = _
      rw [← f.commutes, ← map_mul, IsLocalization.mk'_spec R a ⟨t, ht⟩, f.commutes, f.commutes, hta,
        mul_comm]
    · obtain ⟨u, hu, v, hv, huv⟩ := h1 γ
      exact huv ▸ Submodule.mul_mem_mul hu hv
  have : Algebra.FormallyEtale O R := .of_isLocalization T
  have : Algebra.EssFiniteType O R := .of_isLocalization _ T
  exact ⟨.comp O R A, .comp O R A⟩

end StatementNotions.GenusOne
