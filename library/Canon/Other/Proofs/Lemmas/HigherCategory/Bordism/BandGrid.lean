import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalGrid

/-!
# Grids of bands

The grid on which one step of an extension along a path takes place: the shrunk standard intervals
in all directions but one, and the interval `[1/16, 15/16]` in that one.
-/

open Set

namespace Canon.Bordism

variable {n l : ℕ} {k₀ : Fin n → ℕ}

/-- The interval `[1/16, 15/16]`, repeated. -/
noncomputable def IntervalFamily.band (k l : ℕ) : IntervalFamily k l where
  lo _ _ := 1 / 16
  hi _ _ := 15 / 16
  continuous_lo _ := continuous_const
  continuous_hi _ := continuous_const
  lo_lt_hi _ _ := by norm_num
  monotone_lo _ _ _ _ := le_rfl
  monotone_hi _ _ _ _ := le_rfl

/-- The shrunk standard intervals in the directions other than `i` and `[1/16, 15/16]` in the
direction `i`. -/
noncomputable def IntervalGrid.band (k₀ : Fin n → ℕ) (l : ℕ) (i : Fin n) : IntervalGrid k₀ l :=
  fun j ↦ if j = i then IntervalFamily.band (k₀ j) l
    else (IntervalFamily.standard (k₀ j) l).shrink (.const _ 1)

theorem IntervalGrid.band_self (k₀ : Fin n → ℕ) (l : ℕ) (i : Fin n) :
    IntervalGrid.band k₀ l i i = IntervalFamily.band (k₀ i) l :=
  if_pos rfl

theorem IntervalGrid.band_of_ne {i j : Fin n} (h : j ≠ i) :
    IntervalGrid.band k₀ l i j = (IntervalFamily.standard (k₀ j) l).shrink (.const _ 1) :=
  if_neg h

/-- The band grid refines every grid normal at its only interval in that direction. -/
theorem IntervalGrid.refines_band {l' : ℕ} {I : IntervalGrid k₀ l'} {i : Fin n}
    (hi : k₀ i = 0) (hI : I.IsNormal i 0)
    (c : C(TopologicalSimplex l, TopologicalSimplex l')) :
    (IntervalGrid.band k₀ l i).Refines I c := fun j t s ↦ by
  rcases eq_or_ne j i with rfl | hj
  · have ht : t = 0 := Fin.ext (by have := t.2; simp only [Fin.val_zero]; omega)
    subst ht
    refine ⟨0, ?_⟩
    rw [IntervalGrid.band_self, (hI.2 (c s)).1, (hI.2 (c s)).2]
    simp only [IntervalFamily.band]
    norm_num
  · refine ⟨t, ?_⟩
    rw [IntervalGrid.band_of_ne hj, hI.1 j hj]
    exact (IntervalFamily.standard (k₀ j) l).lo_le_shrink _ t s

end Canon.Bordism
