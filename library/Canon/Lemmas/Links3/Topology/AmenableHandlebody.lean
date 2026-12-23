/-
The handlebodies with amenable fundamental group.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Links2.InvariantMean.Groups

/-!
# Handlebodies with amenable fundamental group

The fundamental group of the model 1-handlebody with `k` handles is free of rank `k`. So it is
amenable exactly for `k ≤ 1`.

* `Published3.isAmenable_handlebody_iff`.
-/

namespace Published3

open Published2

/-- A free group of rank `k` is amenable exactly for `k ≤ 1`. -/
theorem isAmenable_freeGroup_iff (k : ℕ) : IsAmenable (FreeGroup (Fin k)) ↔ k ≤ 1 := by
  constructor
  · intro h
    by_contra hk
    have := Fin.nontrivial_iff_two_le.2 (show 2 ≤ k by omega)
    exact not_isAmenable_freeGroup h
  · intro h
    interval_cases k
    · exact isAmenable_of_finite
    · exact (isAmenable_congr FreeGroup.mulEquivIntOfUnique).2 isAmenable_of_commGroup

/-- The fundamental group of the model 1-handlebody with `k` handles is amenable exactly for
`k ≤ 1`. -/
theorem isAmenable_handlebody_iff (k : ℕ) (x : Trisection.model k) :
    IsAmenable (FundamentalGroup (Trisection.model k) x) ↔ k ≤ 1 := by
  obtain ⟨e⟩ := HandleCalculus.OneHandlebody.nonempty_mulEquiv_freeGroup k x
  rw [isAmenable_congr e, isAmenable_freeGroup_iff]

end Published3
