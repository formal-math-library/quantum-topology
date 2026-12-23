/-
Two differentiable paths run one after the other.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-!
# Joined paths

Two paths on the unit interval run one after the other at double speed, slowed to rest where they
meet, form a differentiable path.

## Main definitions

* `QuantisationTheory.BVBFV.joinedPath`: two paths run one after the other.
* `QuantisationTheory.BVBFV.joinedSpeed`: the speed at which they are run.

## Main results

* `QuantisationTheory.BVBFV.hasDerivWithinAt_joinedPath`: the derivative of the joined path.

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The reparametrisation of the unit interval that is at rest at both ends. -/
def restingTime (t : ℝ) : ℝ :=
  t ^ 2 * (3 - 2 * t)

/-- The speed of `restingTime`. -/
def restingSpeed (t : ℝ) : ℝ :=
  6 * t * (1 - t)

theorem restingTime_mapsTo : MapsTo restingTime (Icc 0 1) (Icc 0 1) := fun t ht => by
  refine ⟨mul_nonneg (sq_nonneg t) (by linarith [ht.2]), ?_⟩
  unfold restingTime
  nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : (0 : ℝ) ≤ 1 + 2 * t)]

theorem hasDerivAt_restingTime (t : ℝ) : HasDerivAt restingTime (restingSpeed t) t := by
  have h : HasDerivAt restingTime
      (((2 : ℕ) * t ^ (2 - 1)) * (3 - 2 * t) + t ^ 2 * (-(2 * 1))) t :=
    (hasDerivAt_pow 2 t).mul (((hasDerivAt_id' t).const_mul 2).const_sub 3)
  convert h using 1
  simp [restingSpeed]
  ring

/-- Two paths run one after the other, each slowed to rest at its ends. -/
def joinedPath {α : Type*} (f f' : ℝ → α) (t : ℝ) : α :=
  if t ≤ 1 / 2 then f (restingTime (2 * t)) else f' (restingTime (2 * (t - 1 / 2)))

/-- The speed at which the paths are run. -/
def joinedSpeed (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * restingSpeed (2 * t) else 2 * restingSpeed (2 * (t - 1 / 2))

section Values

variable {α β : Type*} {f f' : ℝ → α}

theorem joinedPath_zero : joinedPath f f' 0 = f 0 := by
  norm_num [joinedPath, restingTime]

theorem joinedPath_one : joinedPath f f' 1 = f' 1 := by
  norm_num [joinedPath, restingTime]

/-- A map of a joined path is the joined path of the maps. -/
theorem apply_joinedPath (F : α → β) (t : ℝ) :
    F (joinedPath f f' t) = joinedPath (fun s => F (f s)) (fun s => F (f' s)) t :=
  apply_ite F _ _ _

end Values

/-- At each time the joined paths are at one time of the first paths or at one of the second. -/
theorem exists_joinedPath_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, (∀ {α : Type} (f f' : ℝ → α), joinedPath f f' t = f s) ∨
      ∀ {α : Type} (f f' : ℝ → α), joinedPath f f' t = f' s := by
  by_cases h : t ≤ 1 / 2
  · exact ⟨_, restingTime_mapsTo ⟨by linarith [ht.1], by linarith⟩, Or.inl fun f f' => if_pos h⟩
  · exact ⟨_, restingTime_mapsTo ⟨by linarith, by linarith [ht.2]⟩, Or.inr fun f f' => if_neg h⟩

/-- **Two differentiable paths that meet join to one.** -/
theorem hasDerivWithinAt_joinedPath {f f' g g' : ℝ → ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (g' t) (Icc 0 1) t) (hmeet : f 1 = f' 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (joinedPath f f') (joinedSpeed t • joinedPath g g' t) (Icc 0 1) t := by
  have hhalf : ∀ {f g : ℝ → ℂ}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t) →
      ∀ (a : ℝ) {t : ℝ}, t ∈ Icc a (a + 1 / 2) →
        HasDerivWithinAt (fun s => f (restingTime (2 * (s - a))))
          ((2 * restingSpeed (2 * (t - a))) • g (restingTime (2 * (t - a)))) (Icc a (a + 1 / 2))
          t := by
    intro f g hf a t ht
    have hin : MapsTo (fun s => restingTime (2 * (s - a))) (Icc a (a + 1 / 2)) (Icc 0 1) :=
      fun s hs => restingTime_mapsTo ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu : HasDerivWithinAt (fun s => restingTime (2 * (s - a)))
        (restingSpeed (2 * (t - a)) * (2 * 1)) (Icc a (a + 1 / 2)) t :=
      ((hasDerivAt_restingTime _).comp t
        (((hasDerivAt_id' t).sub_const a).const_mul 2)).hasDerivWithinAt
    have := (hf _ (hin ht)).scomp t hu hin
    rwa [mul_one, mul_comm] at this
  have hsecond : ∀ t, 1 / 2 ≤ t → joinedPath f f' t = f' (restingTime (2 * (t - 1 / 2))) :=
    fun t ht => by
      unfold joinedPath
      split_ifs with h
      · obtain rfl : t = 1 / 2 := le_antisymm h ht
        norm_num [restingTime, hmeet]
      · rfl
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases h : t ≤ 1 / 2
    · have := hhalf hf 0 (t := t) ⟨ht.1, by linarith⟩
      simp only [zero_add, sub_zero] at this
      simp only [joinedPath, joinedSpeed, if_pos h]
      exact this.congr (fun s hs => by
        unfold joinedPath
        rw [if_pos (show s ≤ 1 / 2 by linarith [hs.2])]) (by unfold joinedPath; rw [if_pos h])
    · refine HasFDerivWithinAt.of_notMem_closure ?_
      rw [closure_Icc]
      exact fun hm => h hm.2
  · by_cases h : 1 / 2 ≤ t
    · have := hhalf hf' (1 / 2) (t := t) ⟨h, by linarith [ht.2]⟩
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at this
      refine (this.congr (fun s hs => hsecond s hs.1) (hsecond t h)).congr_deriv ?_
      simp only [joinedPath, joinedSpeed]
      split_ifs with h'
      · obtain rfl : t = 1 / 2 := le_antisymm h' h
        norm_num [restingSpeed]
      · rfl
    · refine HasFDerivWithinAt.of_notMem_closure ?_
      rw [closure_Icc]
      exact fun hm => h hm.1

end QuantisationTheory.BVBFV

end
