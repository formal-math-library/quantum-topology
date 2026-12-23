/-
Endomorphisms of an indecomposable module of finite length that fix a vector.
-/
import Mathlib.RingTheory.Artinian.Module

/-!
# Endomorphisms of an indecomposable module of finite length that fix a vector
-/

namespace Tilting

section Fitting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
  [IsArtinian R M]

/-- Let `M` be a module of finite length whose only idempotent endomorphisms are `0` and the
identity.  An endomorphism of `M` that fixes a nonzero vector is bijective: `M` is the direct
sum of the kernel and the range of a high power of it, and the range contains the vector. -/
theorem bijective_of_apply_eq_of_indecomposable
    (hind : ∀ e : M →ₗ[R] M, e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id) (h : M →ₗ[R] M) {v : M}
    (hv : v ≠ 0) (hhv : h v = v) : Function.Bijective h := by
  obtain ⟨n, hn1, hc⟩ := ((Filter.eventually_ge_atTop 1).and
    (LinearMap.eventually_isCompl_ker_pow_range_pow h)).exists
  have hpow : ∀ m : ℕ, (h ^ m) v = v := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Module.End.mul_apply, hhv, ih]
  have hee : (LinearMap.range (h ^ n)).projection (LinearMap.ker (h ^ n)) hc.symm ∘ₗ
      (LinearMap.range (h ^ n)).projection (LinearMap.ker (h ^ n)) hc.symm =
      (LinearMap.range (h ^ n)).projection (LinearMap.ker (h ^ n)) hc.symm :=
    LinearMap.ext fun w => Submodule.projection_apply_of_mem_left hc.symm
      (Submodule.projection_apply_mem hc.symm w)
  have hev : (LinearMap.range (h ^ n)).projection (LinearMap.ker (h ^ n)) hc.symm v = v :=
    Submodule.projection_apply_of_mem_left hc.symm ⟨v, hpow n⟩
  have he : (LinearMap.range (h ^ n)).projection (LinearMap.ker (h ^ n)) hc.symm =
      LinearMap.id :=
    (hind _ hee).resolve_left fun h0 => hv (by rw [← hev, h0, LinearMap.zero_apply])
  have hker : LinearMap.ker (h ^ n) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have h1 := Submodule.projection_apply_of_mem_right hc.symm hw
    rw [he, LinearMap.id_apply] at h1
    exact h1
  have hrange : LinearMap.range (h ^ n) = ⊤ := by
    have h1 := hc.sup_eq_top
    rw [hker, bot_sup_eq] at h1
    exact h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · refine (injective_iff_map_eq_zero h).2 fun w hw => ?_
    have h1 : (h ^ (m + 1)) w = 0 := by rw [pow_succ, Module.End.mul_apply, hw, map_zero]
    exact (Submodule.eq_bot_iff _).1 hker w (LinearMap.mem_ker.2 h1)
  · intro w
    obtain ⟨u, hu⟩ : w ∈ LinearMap.range (h ^ (m + 1)) := by
      rw [hrange]
      exact Submodule.mem_top
    exact ⟨(h ^ m) u, by rw [← hu, pow_succ', Module.End.mul_apply]⟩

end Fitting

end Tilting
