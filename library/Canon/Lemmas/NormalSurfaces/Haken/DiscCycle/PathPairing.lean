/-
The two ends of the paths of two involutions.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Pairing the ends of paths

Let `μ` be an involution without fixed points and `σ` an involution of a finite set.  The steps
along `μ` and `σ` form closed walks and paths, and the ends of the paths are the fixed points of
`σ`: from one of them half a period of `σ ∘ μ` leads to the other end of its path.

## Main definitions

* `NormalSurfaces.Haken.pathEnd`: half a period along the path.

## Main results

* `NormalSurfaces.Haken.apply_pathEnd`, `pathEnd_ne`: the other end is another end.
* `NormalSurfaces.Haken.eq_or_eq_pathEnd`: a path has no other end.
* `NormalSurfaces.Haken.apply_eq_apply_pathEnd`: invariant functions agree at the two ends.
* `NormalSurfaces.Haken.apply_pathEnd_eq_add_one`: colours that change along every step differ.
-/

open Function

namespace NormalSurfaces.Haken

variable {V : Type*} {μ σ : V → V} {v : V}

/-- Half a period of `σ ∘ μ` from `v`: when `σ` fixes `v`, the other end of its path. -/
noncomputable def pathEnd (μ σ : V → V) (v : V) : V :=
  (σ ∘ μ)^[minimalPeriod (σ ∘ μ) v / 2] v

variable (hμ : Involutive μ) (hσ : Involutive σ)
include hμ hσ

/-- Going along the path and turning by `σ` goes back. -/
theorem iterate_comp_apply_iterate (hv : σ v = v) (n : ℕ) :
    (σ ∘ μ)^[n] (σ ((σ ∘ μ)^[n] v)) = v := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [iterate_succ_apply' (σ ∘ μ) n v, iterate_succ_apply]
    simp only [comp_apply]
    rwa [hσ, hμ]

/-- A step of the path is fixed by `σ` exactly when twice its number is a period. -/
theorem apply_iterate_eq_iff (hv : σ v = v) (n : ℕ) :
    σ ((σ ∘ μ)^[n] v) = (σ ∘ μ)^[n] v ↔ IsPeriodicPt (σ ∘ μ) (2 * n) v := by
  rw [IsPeriodicPt, IsFixedPt, two_mul, iterate_add_apply]
  constructor
  · intro h
    have := iterate_comp_apply_iterate hμ hσ hv n
    rwa [h] at this
  · exact fun h => ((hσ.injective.comp hμ.injective).iterate n)
      ((iterate_comp_apply_iterate hμ hσ hv n).trans h.symm)

variable (hμ' : ∀ w, μ w ≠ w)
include hμ'

/-- No odd number is a period. -/
theorem even_minimalPeriod (hv : σ v = v) : Even (minimalPeriod (σ ∘ μ) v) := by
  refine Nat.not_odd_iff_even.1 fun hodd => ?_
  obtain ⟨n, hn⟩ := hodd
  have hper : (σ ∘ μ)^[2 * n + 1] v = v := hn ▸ iterate_minimalPeriod
  have hback : (σ ∘ μ)^[n + 1] (μ ((σ ∘ μ)^[n] v)) = v := by
    rw [iterate_succ_apply, comp_apply, hμ, iterate_comp_apply_iterate hμ hσ hv n]
  rw [show 2 * n + 1 = (n + 1) + n by omega, iterate_add_apply] at hper
  exact hμ' _ (((hσ.injective.comp hμ.injective).iterate (n + 1)) (hback.trans hper.symm))

variable [Finite V]

omit hμ' in
/-- Every point returns. -/
theorem minimalPeriod_comp_pos (v : V) : 0 < minimalPeriod (σ ∘ μ) v :=
  minimalPeriod_pos_of_mem_periodicPts ((hσ.injective.comp hμ.injective).mem_periodicPts v)

omit [Finite V] in
/-- The other end is an end. -/
theorem apply_pathEnd (hv : σ v = v) : σ (pathEnd μ σ v) = pathEnd μ σ v := by
  refine (apply_iterate_eq_iff hμ hσ hv _).2 ?_
  rw [Nat.two_mul_div_two_of_even (even_minimalPeriod hμ hσ hμ' hv)]
  exact isPeriodicPt_minimalPeriod _ _

/-- The other end is another point. -/
theorem pathEnd_ne (hv : σ v = v) : pathEnd μ σ v ≠ v := fun h => by
  have hpos := minimalPeriod_comp_pos hμ hσ v
  obtain ⟨m, hm⟩ := even_minimalPeriod hμ hσ hμ' hv
  have hdvd := (show IsPeriodicPt (σ ∘ μ) (minimalPeriod (σ ∘ μ) v / 2) v from h).minimalPeriod_dvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **A path has no other end.** -/
theorem eq_or_eq_pathEnd (hv : σ v = v) {n : ℕ}
    (hn : σ ((σ ∘ μ)^[n] v) = (σ ∘ μ)^[n] v) :
    (σ ∘ μ)^[n] v = v ∨ (σ ∘ μ)^[n] v = pathEnd μ σ v := by
  have hpos := minimalPeriod_comp_pos hμ hσ v
  obtain ⟨m, hm⟩ := even_minimalPeriod hμ hσ hμ' hv
  have hdvd := ((apply_iterate_eq_iff hμ hσ hv n).1 hn).minimalPeriod_dvd
  obtain ⟨q, hq⟩ := hdvd
  rw [hm] at hq
  have hnq : n = m * q := by
    rw [Nat.add_mul] at hq
    omega
  rw [← iterate_mod_minimalPeriod_eq (f := σ ∘ μ) (n := n), pathEnd, hm, hnq,
    show (m + m) / 2 = m by omega, show m + m = m * 2 by omega, Nat.mul_mod_mul_left]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]

/-- **Colours that change along every step of a path differ at its two ends.** -/
theorem apply_pathEnd_eq_add_one {f : V → ZMod 2} (h₁ : ∀ w, f (μ w) = f w + 1)
    (h₂ : ∀ w, σ w ≠ w → f (σ w) = f w + 1) (hv : σ v = v) :
    f (pathEnd μ σ v) = f v + 1 := by
  have hpos := minimalPeriod_comp_pos hμ hσ v
  obtain ⟨m, hm⟩ := even_minimalPeriod hμ hσ hμ' hv
  have hstep : ∀ i < m, f ((σ ∘ μ)^[i] v) = f v := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', comp_apply, h₂ _ fun h => ?_, h₁, ih (by omega), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
      have hfix : σ ((σ ∘ μ)^[i + 1] v) = (σ ∘ μ)^[i + 1] v := by
        rw [iterate_succ_apply', comp_apply, h, h]
      have := Nat.le_of_dvd (by omega)
        ((apply_iterate_eq_iff hμ hσ hv (i + 1)).1 hfix).minimalPeriod_dvd
      omega
  have hend := apply_pathEnd hμ hσ hμ' hv
  unfold pathEnd at hend ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [hm, show (k + 1 + (k + 1)) / 2 = k + 1 by omega, iterate_succ_apply', comp_apply, hσ] at hend
  rw [hm, show (k + 1 + (k + 1)) / 2 = k + 1 by omega, iterate_succ_apply', comp_apply, ← hend, h₁,
    hstep k (by omega)]

omit hμ hσ hμ' [Finite V]

/-- **A function that does not see the involutions agrees at the two ends.** -/
theorem apply_eq_apply_pathEnd {α : Type*} {f : V → α} (h₁ : ∀ w, f (μ w) = f w)
    (h₂ : ∀ w, f (σ w) = f w) (v : V) : f (pathEnd μ σ v) = f v := by
  unfold pathEnd
  induction minimalPeriod (σ ∘ μ) v / 2 with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', comp_apply, h₂, h₁, ih]

end NormalSurfaces.Haken
