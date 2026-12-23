/-
The plane diagrams picturing a grid diagram of a knot.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.PictureCrossings
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.RoundedDiagram
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Shift

/-!
# Pictured grid diagrams

A grid diagram of a knot is pictured by the rounded pictures over the centres of its columns and
rows in which every vertical part passes over the horizontal ones.  These exist, are plane
isotopic to one another, and have at most `(n - 1) ^ 2 / 2` crossings.

## Main definitions and results

* `LowDimensionalTopology.GridPicture.gridLevel`, `LowDimensionalTopology.GridPicture.IsPictured`
* `LowDimensionalTopology.GridPicture.exists_isPictured`
* `LowDimensionalTopology.GridPicture.IsPictured.isPicture`: the picture may start at any column.
* `LowDimensionalTopology.GridPicture.IsPictured.planeIsotopic`
* `LowDimensionalTopology.GridPicture.IsPictured.two_mul_crossingNumber_le`
-/

open Real Grid Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {G : Grid.Diagram n} {D D' : Diagram.PlaneDiagram 1} {i j : Fin n}

/-- The levels of a grid picture: `1` on the vertical parts and `0` on the horizontal ones. -/
noncomputable def gridLevel (m : ℤ) : ℝ := if Even m then 1 else 0

/-- The plane diagram `D` pictures the grid diagram `G` of a knot: from some column it is a
picture of the centres of the columns and rows, each vertical part over the horizontal ones. -/
def IsPictured (G : Grid.Diagram n) (D : Diagram.PlaneDiagram 1) : Prop :=
  ∃ i : Fin n, Function.minimalPeriod G.next i = n ∧
    IsPicture n (gridColumns G i) (gridRows G i) gridLevel D

theorem gridLevel_two_mul (q : ℤ) : gridLevel (2 * q) = 1 := if_pos ⟨q, two_mul q⟩

theorem gridLevel_two_mul_add_one (p : ℤ) : gridLevel (2 * p + 1) = 0 :=
  if_neg fun ⟨k, hk⟩ => by omega

theorem gridLevel_add_two_mul (m k : ℤ) : gridLevel (m + 2 * k) = gridLevel m := by
  simp [gridLevel, Int.even_add, parity_simps]

/-- The levels of a grid picture are levels for any corner data. -/
theorem isLevels_gridLevel (n : ℕ) (a b : ℤ → ℝ) : IsLevels n a b gridLevel :=
  ⟨fun m => gridLevel_add_two_mul m n,
    fun q p _ => by simp [gridLevel_two_mul, gridLevel_two_mul_add_one]⟩

/-- A knot has a picture. -/
theorem exists_isPictured (hper : Function.minimalPeriod G.next i = n) :
    ∃ D, IsPictured G D := by
  obtain ⟨D, hD⟩ := exists_isPicture (isLoose_of_isCorners (isCorners_grid hper))
    (isLevels_gridLevel n _ _) i.pos
  exact ⟨D, i, hper, hD⟩

/-- Different columns of a grid diagram of a knot are met at different steps. -/
theorem exists_zpow_eq (hper : Function.minimalPeriod G.next i = n) (j : Fin n) :
    ∃ k : ℤ, (G.next ^ k) i = j := by
  have hinj : Function.Injective fun q : Fin n => (G.next ^ (q.val : ℤ)) i := by
    intro q q' h
    have h' := (Grid.Diagram.zpow_apply_eq_iff G.next i q q').1 h
    rw [hper] at h'
    have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1 hinj) j
  exact ⟨q, hq⟩

/-- All columns of a grid diagram of a knot have the full period. -/
theorem minimalPeriod_eq_of_eq (hper : Function.minimalPeriod G.next i = n) (j : Fin n) :
    Function.minimalPeriod G.next j = n := by
  obtain ⟨k, rfl⟩ := exists_zpow_eq hper j
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [← Int.natCast_dvd_natCast]
  · have h := (Grid.Diagram.zpow_apply_eq_iff G.next i ((n : ℤ) + k) k).2
      (by rw [hper]; exact ⟨1, by ring⟩)
    rw [zpow_add, Equiv.Perm.mul_apply] at h
    simpa using (Grid.Diagram.zpow_apply_eq_iff G.next ((G.next ^ k) i) n 0).1 (by simpa using h)
  · set p := Function.minimalPeriod G.next ((G.next ^ k) i)
    have h := (Grid.Diagram.zpow_apply_eq_iff G.next ((G.next ^ k) i) p 0).2 (by simp [p])
    rw [← Equiv.Perm.mul_apply, ← zpow_add] at h
    have h' := (Grid.Diagram.zpow_apply_eq_iff G.next i ((p : ℤ) + k) k).1 (by simpa using h)
    rw [hper] at h'
    simpa using h'

/-- The centres met from a later column are those met that many steps later. -/
theorem gridColumns_zpow (G : Grid.Diagram n) (i : Fin n) (k : ℤ) :
    gridColumns G ((G.next ^ k) i) = (fun q => gridColumns G i (q + k)) ∧
      gridRows G ((G.next ^ k) i) = fun q => gridRows G i (q + k) := by
  constructor <;> funext q <;>
    simp [gridColumns, gridRows, Grid.Diagram.cornerX, Grid.Diagram.cornerY, zpow_add,
      Equiv.Perm.mul_apply]

/-- The grid picture may start at any column. -/
theorem IsPictured.isPicture (h : IsPictured G D) (j : Fin n) :
    Function.minimalPeriod G.next j = n ∧ ∃ E,
      IsPicture n (gridColumns G j) (gridRows G j) gridLevel E ∧ D.PlaneIsotopic E := by
  obtain ⟨i, hper, hD⟩ := h
  refine ⟨minimalPeriod_eq_of_eq hper j, ?_⟩
  obtain ⟨k, rfl⟩ := exists_zpow_eq hper j
  obtain ⟨E, hE⟩ := exists_isPicture
    (isLoose_of_isCorners (isCorners_grid (minimalPeriod_eq_of_eq hper ((G.next ^ k) i))))
    (isLevels_gridLevel n _ _) i.pos
  refine ⟨E, hE, hD.planeIsotopic_shift k ?_⟩
  rw [(gridColumns_zpow G i k).1, (gridColumns_zpow G i k).2] at hE
  simpa only [gridLevel_add_two_mul] using hE

/-- **Pictures of one grid diagram are plane isotopic.** -/
theorem IsPictured.planeIsotopic (h : IsPictured G D) (h' : IsPictured G D') :
    D.PlaneIsotopic D' := by
  obtain ⟨i, -, hD'⟩ := h'
  obtain ⟨-, E, hE, hiso⟩ := h.isPicture i
  exact hiso.trans (hE.planeIsotopic hD')

/-- **The crossing bound for pictured grid diagrams.** -/
theorem IsPictured.two_mul_crossingNumber_le (h : IsPictured G D) :
    2 * D.crossingNumber ≤ (n - 1) ^ 2 := by
  obtain ⟨i, hper, hD⟩ := h
  exact hD.two_mul_crossingNumber_le fun q q' he =>
    (isCorners_grid hper).sep_fst q q' (by simp [he])

end LowDimensionalTopology.GridPicture
