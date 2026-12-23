/-
Endomorphisms that commute with vector fields and vanish at the general point of a slice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.SliceEndomorphisms
import Mathlib.RingTheory.Support

/-!
# Horizontal endomorphisms at the general point of a slice

An endomorphism of a finite module that commutes with vector fields across a slice, and vanishes at
the general point of the slice, is killed by functions that do not vanish on the slice.

## Main results

* `StatementNotions.GenusOne.exists_smul_eq_zero_of_slice`
-/

open Module

namespace StatementNotions.GenusOne

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ} {y : Fin n → O}

/-- **Horizontal endomorphisms that vanish at the general point of a slice** vanish there to every
order, so that they are killed by functions that do not vanish on the slice. -/
theorem exists_smul_eq_zero_of_slice [IsNoetherianRing O] [Algebra ℚ O] [Module.Finite O M]
    (hI : (Ideal.span (Set.range y)).IsPrime) (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
    (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {T : M →ₗ[O] M}
    (hT : ∀ i m, D i (T m) = T (D i m))
    (h : ∀ m, ∃ s ∉ Ideal.span (Set.range y),
      s • T m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M)) (m : M) :
    ∃ s ∉ Ideal.span (Set.range y), s • T m = 0 := by
  set I := Ideal.span (Set.range y)
  have key (k : ℕ) : ∀ m, ∃ s ∉ I, s • T m ∈ I ^ (k + 1) • (⊤ : Submodule O M) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro m
      obtain ⟨s, hs, h0⟩ := ih m
      choose t ht h1 using fun i => ih (D i m)
      have hu : ∏ i, t i ∉ I := I.primeCompl.prod_mem fun i _ => ht i
      have h2 := Submodule.smul_mem _ (s * ∏ i, t i)
        (sum_smul_sub_mem_pow_smul_top ξ hξ D hD h0)
      have h3 : (s * ∏ i, t i) • ∑ j, y j • D j (s • T m) ∈
          I ^ (k + 1 + 1) • (⊤ : Submodule O M) := by
        rw [Finset.smul_sum]
        refine sum_mem fun j _ => ?_
        obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ j)
        have h4 : (s * ∏ i, t i) • y j • D j (s • T m) =
            y j • ((ξ j s * ∏ i, t i) • s • T m + (s * s * r) • t j • T (D j m)) := by
          rw [hD, hT, hr]
          module
        rw [h4, pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩)
          (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ (h1 j)))
      rw [smul_sub] at h2
      have h5 := Submodule.smul_mem _ (algebraMap ℚ O ((k + 1 : ℕ) : ℚ)⁻¹)
        ((Submodule.sub_mem_iff_right _ h3).1 h2)
      refine ⟨s * (∏ i, t i) * s, hI.mul_notMem (hI.mul_notMem hs hu) hs, ?_⟩
      rwa [smul_comm _ ((k + 1 : ℕ) : O), smul_smul, ← map_natCast (algebraMap ℚ O), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), map_one, one_smul, smul_smul] at h5
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range T)
  have h1 : (⟨I, hI⟩ : PrimeSpectrum O) ∉ support O (LinearMap.range T) := fun h2 => by
    have h3 : (⟨I, hI⟩ : PrimeSpectrum O) ∈
        support O (LinearMap.range T ⧸ (I • ⊤ : Submodule O (LinearMap.range T))) :=
      support_quotient (M := LinearMap.range T) I ▸ ⟨h2, le_refl (I : Set O)⟩
    refine notMem_support_iff'.2 (fun x => ?_) h3
    obtain ⟨⟨_, m, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨s, hs, h4⟩ := key k m
    refine ⟨s, hs, (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_smul_top_iff _ _ _).2 ?_)⟩
    have h5 : s • T m ∈ I ^ (k + 1) • ⊤ ⊓ LinearMap.range T :=
      ⟨h4, Submodule.smul_mem _ _ ⟨m, rfl⟩⟩
    rw [hk (k + 1) k.le_succ, Nat.add_sub_cancel_left, pow_one] at h5
    exact Submodule.smul_mono le_rfl inf_le_right h5
  obtain ⟨s, hs, h2⟩ := notMem_support_iff'.1 h1 ⟨T m, m, rfl⟩
  exact ⟨s, hs, congrArg Subtype.val h2⟩

end StatementNotions.GenusOne
