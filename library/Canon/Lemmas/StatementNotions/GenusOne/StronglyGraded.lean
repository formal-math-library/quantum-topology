/-
Strongly graded rings are étale over their part of degree zero.
-/
import Canon.Lemmas.RingTheory.EtaleQuotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Strongly graded rings

A commutative ring over the complex numbers that is graded by a finite group, with units of every
degree locally, is étale over its part of degree zero.
-/

namespace StatementNotions.GenusOne

/-- **Strongly graded rings are étale**: a ring that is graded by a finite group, with units of
every degree locally, is étale over its part of degree zero. -/
theorem etale_of_forall_one_mem_mul {R A Γ : Type*} [CommRing R] [CommRing A] [Algebra ℂ R]
    [Algebra R A] [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ] (𝒜 : Γ → Submodule R A)
    [GradedAlgebra 𝒜] (hR : Function.Injective (algebraMap R A))
    (h0 : ∀ a ∈ 𝒜 0, a ∈ Set.range (algebraMap R A)) (h1 : ∀ γ, 1 ∈ 𝒜 γ * 𝒜 (-γ)) :
    Algebra.Etale R A := by
  have := Fintype.ofFinite Γ
  obtain ⟨r, hr⟩ : ∃ r : A →ₗ[R] R, ∀ a, algebraMap R A (r a) = GradedAlgebra.proj 𝒜 0 a :=
    ⟨(LinearEquiv.ofInjective (Algebra.linearMap R A) hR).symm.toLinearMap ∘ₗ
      (GradedAlgebra.proj 𝒜 0).codRestrict _ fun a => h0 _ (SetLike.coe_mem _), fun a =>
      congrArg Subtype.val (LinearEquiv.apply_symm_apply
        (LinearEquiv.ofInjective (Algebra.linearMap R A) hR) _)⟩
  have h2 (γ : Γ) : ∃ S : Finset (𝒜 γ × 𝒜 (-γ)), ∑ i ∈ S, (i.1 : A) * i.2 = 1 := by
    obtain ⟨x, hx⟩ := (Submodule.mulMap_range (𝒜 γ) (𝒜 (-γ))).ge (h1 γ)
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
    exact ⟨S, by simpa using hx⟩
  choose S hS using h2
  have hsum (a : A) : ∑ γ, GradedAlgebra.proj 𝒜 γ a = a := by
    classical
    refine Eq.trans ?_ (DirectSum.sum_support_decompose 𝒜 a)
    refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ => ?_).symm
    have h : DirectSum.decompose 𝒜 a γ = 0 := by simpa using hγ
    exact congrArg Subtype.val h
  have hl (γ : Γ) (i : 𝒜 γ × 𝒜 (-γ)) (a : A) :
      algebraMap R A (r (i.2 * a)) = i.2 * GradedAlgebra.proj 𝒜 γ a := by
    rw [hr]
    have h := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (j := γ) (b := a) i.2.2
    rwa [neg_add_cancel] at h
  have hS' (γ : Γ) : ∑ i : S γ, (i.1.1 : A) * i.1.2 = 1 :=
    (Finset.sum_coe_sort (S γ) fun i => (i.1 : A) * i.2).trans (hS γ)
  refine (Algebra.finite_and_etale_of_dualBases (ι := Σ γ, S γ) r (fun i => i.2.1.1)
    (fun i => i.2.1.2) (fun a => ?_) ?_).2
  · refine (Fintype.sum_sigma _).trans (Eq.trans (Finset.sum_congr rfl fun γ _ => ?_) (hsum a))
    rw [← one_mul (GradedAlgebra.proj 𝒜 γ a), ← hS' γ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hl]
    ring
  · rw [Fintype.sum_sigma]
    simp only [hS', Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [← map_natCast (algebraMap R A), ← map_natCast (algebraMap ℂ R)]
    exact ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).map _).map _

end StatementNotions.GenusOne
