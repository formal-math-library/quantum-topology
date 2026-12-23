/-
Families of roots and coroots that make a realization of a Coxeter system.
-/
import Canon.RepresentationTheory.Coxeter.Realization

/-!
# Realizations of a Coxeter system

Coroots `α_s^∨` and roots `α_s` make a realization exactly when they pair to `2`, the Coxeter group
acts by the reflections `v ↦ v - ⟨v, α_s⟩ α_s^∨`, and the two-coloured quantum numbers of the finite
orders vanish at the pairings themselves.  The last condition is the same at their negatives.

## Main results

* `CoxeterMatrix.Realization.exists_iff`: the roots and coroots of a realization.
-/

open Module

namespace CoxeterMatrix.Realization

/-- The two-coloured quantum numbers at the negatives of two values. -/
theorem twoColorQuantum_neg_eq_smul {k : Type*} [CommRing k] (x y : k) (n : ℕ) :
    twoColorQuantum (-x) (-y) n = (-1 : k) ^ (n + 1) • twoColorQuantum x y n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [twoColorQuantum]
  | one => simp [twoColorQuantum]
  | more n h h' =>
    rw [twoColorQuantum, twoColorQuantum, h, h']
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_succ] <;> ring

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {W : Type*} [Group W]

/-- **The roots and coroots of a realization**: they pair to `2`, the Coxeter group acts by their
reflections, and the two-coloured quantum numbers of the finite orders vanish at their pairings. -/
theorem exists_iff (cs : CoxeterSystem M W) (c : B → h) (r : B → Dual k h) :
    (∃ P : M.Realization k h, P.coroot = c ∧ P.root = r) ↔
      (∀ s, r s (c s) = 2) ∧
        (∃ ρ : Representation k W h, ∀ s v, ρ (cs.simple s) v = v - r s v • c s) ∧
          ∀ s t, s ≠ t → M s t ≠ 0 → twoColorQuantum (r t (c s)) (r s (c t)) (M s t) = (0, 0) := by
  have key (x y : k) (n : ℕ) :
      twoColorQuantum (-x) (-y) n = (0, 0) ↔ twoColorQuantum x y n = (0, 0) := by
    rw [twoColorQuantum_neg_eq_smul]
    exact ((isUnit_one.neg.pow _).smul_eq_zero (x := twoColorQuantum x y n))
  constructor
  · rintro ⟨P, rfl, rfl⟩
    exact ⟨P.root_coroot, ⟨P.representation cs, fun s v => by
      rw [representation_simple, preReflection_apply]⟩,
      fun s t hst hm => (key _ _ _).1 (P.twoColorQuantum_eq_zero s t hst hm)⟩
  · rintro ⟨h1, ⟨ρ, hρ⟩, h3⟩
    have e (s) : preReflection (c s) (r s) = ρ (cs.simple s) :=
      LinearMap.ext fun v => by rw [preReflection_apply, hρ]
    have hL : M.IsLiftable fun s => preReflection (c s) (r s) := fun s t => by
      simp only [e]
      rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
    exact ⟨⟨c, r, h1, hL, fun s t hst hm => (key _ _ _).2 (h3 s t hst hm)⟩, rfl, rfl⟩

end CoxeterMatrix.Realization
