/-
A permutation of the rational projective line that no linear map induces.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Linarith

/-!
# A permutation of the projective line that is no projective transformation

The exchange of two points of the rational projective line that fixes all other points is induced
by no linear map. Hence it is no projective action, whatever linear maps are admitted as lifts.

## Main results

* `QuantisationTheory.ProjectiveIso.forall_not_induces_swap`: no linear map of the plane induces
  the exchange of the two coordinate points.
-/

open scoped LinearAlgebra.Projectivization

namespace QuantisationTheory.ProjectiveIso

open Classical in
/-- No linear map of the rational plane induces the permutation of the projective line that
exchanges the two coordinate points and fixes all other points. -/
theorem forall_not_induces_swap (T : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) :
    ¬ ∀ (v : ℚ × ℚ) (hv : v ≠ 0), ∃ hw : T v ≠ 0,
      Equiv.swap (Projectivization.mk ℚ ((1 : ℚ), (0 : ℚ)) (by simp))
          (Projectivization.mk ℚ ((0 : ℚ), (1 : ℚ)) (by simp))
          (Projectivization.mk ℚ v hv) =
        Projectivization.mk ℚ (T v) hw := by
  intro h
  -- the images of the two coordinate vectors
  have axis1 : (T (1, 0)).1 = 0 := by
    obtain ⟨hw, he⟩ := h (1, 0) (by simp)
    rw [Equiv.swap_apply_left] at he
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ hw _).1 he.symm
    simpa using (congrArg Prod.fst hc).symm
  have axis2 : (T (0, 1)).2 = 0 := by
    obtain ⟨hw, he⟩ := h (0, 1) (by simp)
    rw [Equiv.swap_apply_right] at he
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ hw _).1 he.symm
    simpa using (congrArg Prod.snd hc).symm
  -- a point off the axes is fixed
  have fixed : ∀ y : ℚ, y ≠ 0 → (T (1, y)).2 = y * (T (1, y)).1 := by
    intro y hy
    obtain ⟨hw, he⟩ := h (1, y) (by simp)
    rw [Equiv.swap_apply_of_ne_of_ne] at he
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ hw _).1 he.symm
      rw [← congrArg Prod.fst hc, ← congrArg Prod.snd hc]
      simp [mul_comm]
    · intro e
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1 e
      exact hy (by simpa using (congrArg Prod.snd hc).symm)
    · intro e
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1 e
      simpa using congrArg Prod.fst hc
  have split : ∀ y : ℚ, T (1, y) = T (1, 0) + y • T (0, 1) := by
    intro y
    rw [← map_smul, ← map_add]
    simp
  have h1 := fixed 1 one_ne_zero
  have h2 := fixed 2 two_ne_zero
  rw [split] at h1 h2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, axis1,
    axis2] at h1 h2
  have h10 : T (1, 0) = 0 := Prod.ext axis1 (by simp only [Prod.snd_zero]; linarith)
  obtain ⟨hw, -⟩ := h (1, 0) (by simp)
  exact hw h10

end QuantisationTheory.ProjectiveIso
