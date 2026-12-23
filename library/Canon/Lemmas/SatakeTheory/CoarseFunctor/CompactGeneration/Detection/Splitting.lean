import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Nakayama

/-!
# Independent elements of a finite projective module

Elements of a finite projective module that are independent modulo every maximal ideal are part of
a splitting.

* `Module.exists_apply_eq_single`: a linear map sends them to the standard basis.
-/

universe u v

namespace Module

variable {R : Type u} [CommRing R] {Q : Type v} [AddCommGroup Q] [Module R Q]

/-- An element of a finite projective module whose values under all functionals lie in an ideal
lies in the multiple of the module by the ideal. -/
theorem mem_smul_top_of_forall_dual [Module.Finite R Q] [Module.Projective R Q] {I : Ideal R}
    {x : Q} (h : ∀ φ : Q →ₗ[R] R, φ x ∈ I) : x ∈ I • (⊤ : Submodule R Q) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R Q
  rw [← LinearMap.id_apply (R := R) x, ← hfg, LinearMap.comp_apply, pi_eq_sum_univ' (g x), map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem_smul (h (LinearMap.proj i ∘ₗ g)) trivial

/-- Elements of a finite projective module that are independent modulo every maximal ideal have
prescribed images under a linear map. -/
theorem exists_apply_eq_single [Module.Finite R Q] [Module.Projective R Q] {a : ℕ} {q : Fin a → Q}
    (h : ∀ (m : Ideal R) [m.IsMaximal] (r : Fin a → R),
      ∑ j, r j • q j ∈ m • (⊤ : Submodule R Q) → ∀ j, r j ∈ m) :
    ∃ φ : Q →ₗ[R] Fin a → R, ∀ j, φ (q j) = Pi.single j 1 := by
  classical
  let F : (Q →ₗ[R] R) →ₗ[R] Fin a → R := LinearMap.pi fun j ↦ LinearMap.applyₗ (q j)
  let N := (Fin a → R) ⧸ LinearMap.range F
  suffices hN : ∀ x : Fin a → R, x ∈ LinearMap.range F by
    choose φ hφ using fun i ↦ hN (Pi.single i 1)
    refine ⟨LinearMap.pi φ, fun j ↦ funext fun i ↦ (congrFun (hφ i) j).trans ?_⟩
    simp [Pi.single_apply, eq_comm]
  have key : ∀ (m : Ideal R) [m.IsMaximal], ∃ r ∉ m, ∀ x : N, r • x = 0 := fun m _ ↦ by
    let := Ideal.Quotient.field m
    have htop : (⊤ : Submodule R N) ≤ m • ⊤ := by
      intro x _
      rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (R ⧸ m)]
      intro ℓ
      let ℓ' : (Fin a → R) →ₗ[R] R ⧸ m := ℓ.restrictScalars R ∘ₗ Submodule.mkQ _ ∘ₗ Submodule.mkQ _
      choose r hr using fun j ↦ Ideal.Quotient.mk_surjective (ℓ' (Pi.single j 1))
      have hℓ : ∀ y, ℓ' y = Ideal.Quotient.mk m (∑ j, y j * r j) := fun y ↦ by
        conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, ← hr, map_mul, Algebra.smul_def]
        rfl
      have hr0 : ∀ j, r j ∈ m := h m r <| mem_smul_top_of_forall_dual fun φ ↦ by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        have h0 : ℓ' (F φ) = 0 := by
          have : Submodule.mkQ (LinearMap.range F) (F φ) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).2 ⟨φ, rfl⟩
          simp only [ℓ', LinearMap.comp_apply, this, map_zero]
        rw [← h0, hℓ]
        refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      refine (hℓ y).trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
      exact Ideal.sum_mem _ fun j _ ↦ m.mul_mem_left _ (hr0 j)
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      Module.Finite.fg_top htop
    refine ⟨r, fun h ↦ Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one m).2 ?_), fun x ↦ hr' x trivial⟩
    simpa using sub_mem h hr
  have hann : Module.annihilator R N = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r, hr, h0⟩ := key m
    exact hr (hle (Module.mem_annihilator.2 h0))
  intro x
  rw [← Submodule.Quotient.mk_eq_zero, ← one_smul R (Submodule.Quotient.mk x)]
  exact Module.mem_annihilator.1 (hann ▸ Submodule.mem_top) _

end Module
