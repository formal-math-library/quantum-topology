/-
The sign of a permutation of a finite type from base points of its cycles.
-/
import Canon.Lemmas.Perm.CycleSign

/-!
# The sign of a permutation of a finite type and the number of its cycles

A permutation of a finite type with `m` points and `l` cycles, fixed points counted as cycles,
has the sign `(-1) ^ (m + l)`.  Here the cycles are given by base points, one in each cycle:
every point is reached from one of them by iterating the permutation, and two base points from
which a common point is reached are equal.  This is the form in which the cycles of the
permutation that sends each piece of a necklace of pieces to the next one are given, one for
each band of the necklace.

* `Equiv.Perm.sign_eq_neg_one_pow_of_iterate`: the sign is `(-1) ^ (m + l)`.
-/

open Function

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sign of a permutation of a finite type with `l` cycles, fixed points counted as cycles,
is `(-1) ^ (m + l)`, `m` being the number of points.  The cycles are given by a family `f` of
`l` base points, one in each cycle: every point is reached from one of them by iterating the
permutation, and two of them from which a common point is reached are equal. -/
theorem sign_eq_neg_one_pow_of_iterate {l : ℕ} (σ : Perm α) (f : Fin l → α)
    (h1 : ∀ x, ∃ j k, σ^[k] (f j) = x)
    (h2 : ∀ j j' k k', σ^[k] (f j) = σ^[k'] (f j') → j = j') :
    Perm.sign σ = (-1) ^ (Fintype.card α + l) := by
  set e := Fintype.equivFin α
  have hpow : ∀ (i : ℤ) (x : α), ((e.permCongr σ) ^ i) (e x) = e ((σ ^ i) x) := by
    intro i x
    have h3 : (e.permCongr σ) ^ i = e.permCongr (σ ^ i) :=
      (map_zpow (e.permCongrHom) σ i).symm
    rw [h3, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hsame : ∀ x y : α, (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, e.injective (by rw [← hpow, hi])⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by rw [hpow, hi]⟩
  have h := sign_eq_neg_one_pow_of_existsUnique_sameCycle (e.permCongr σ) (fun j => e (f j)) ?_
  · rw [← h, sign_permCongr]
  · intro y
    obtain ⟨j, k, hjk⟩ := h1 (e.symm y)
    refine ⟨j, ?_, fun j' hj' => ?_⟩
    · show (e.permCongr σ).SameCycle (e (f j)) y
      rw [← e.apply_symm_apply y, hsame]
      exact ⟨k, by rw [zpow_natCast, ← iterate_eq_pow, hjk]⟩
    · have h3 : (e.permCongr σ).SameCycle (e (f j')) y := hj'
      rw [← e.apply_symm_apply y, hsame] at h3
      obtain ⟨k', hk'⟩ := h3.exists_nat_pow_eq
      rw [← iterate_eq_pow] at hk'
      exact h2 j' j k' k (by rw [hk', hjk])

end Equiv.Perm
