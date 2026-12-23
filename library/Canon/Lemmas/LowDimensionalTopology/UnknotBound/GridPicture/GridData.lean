/-
The corner data of a grid diagram under an exchange of columns and under the half turn.
-/
import Canon.Grid.Moves
import Canon.Lemmas.Grid.HalfTurn
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Exchange
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.PictureTransposed

/-!
# Corner data of changed grid diagrams

The centres of a diagram with two neighbouring columns exchanged are the exchanged centres, those
of the diagram after the half turn are the transposed centres, and, the segments of a picture
being given, only the order of the two levels at each crossing matters.

## Main results

* `LowDimensionalTopology.GridPicture.gridColumns_swap`: the centres after an exchange of columns.
* `LowDimensionalTopology.GridPicture.IsPicture.exists_relevel`: levels in the same order at all crossings.
* `LowDimensionalTopology.GridPicture.IsPictured.exists_transposed`: the transposed picture is a picture of
  the diagram after the half turn.
-/

open Grid Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {G G' : Grid.Diagram n} {i j : Fin n} {D : Diagram.PlaneDiagram 1}

/-- The centre of the row at the end of a vertical part. -/
theorem gridRows_add_one (G : Grid.Diagram n) (i : Fin n) (q : ℤ) :
    gridRows G i (q + 1) = 1 / 2 + ((G.O ((G.next ^ q) i) : ℕ) : ℝ) := by
  simp [gridRows, Grid.Diagram.cornerY, Grid.Diagram.next_zpow_add_one, Grid.Diagram.X_next]

/-- Equal columns are met exactly at steps differing by a multiple of the period. -/
theorem zpow_eq_iff (hper : Function.minimalPeriod G.next i = n) (q q' : ℤ) :
    (G.next ^ q) i = (G.next ^ q') i ↔ (n : ℤ) ∣ q - q' := by
  rw [Grid.Diagram.zpow_apply_eq_iff, hper]

/-- A diagram with the columns exchanged runs through the exchanged columns. -/
theorem next_zpow_swap (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j)
    (q : ℤ) (c : Fin n) :
    (G'.next ^ q) (Equiv.swap i j c) = Equiv.swap i j ((G.next ^ q) c) := by
  have h : G'.next = Equiv.swap i j * G.next * (Equiv.swap i j)⁻¹ := by
    simp [Grid.Diagram.next, hO, hX, mul_assoc, Equiv.swap_inv]
  rw [h, conj_zpow]
  simp [Equiv.swap_inv]

/-- The diagram with the columns exchanged is one of a knot. -/
theorem minimalPeriod_swap (hper : Function.minimalPeriod G.next i = n)
    (hO : G'.O = G.O * Equiv.swap i j) (hX : G'.X = G.X * Equiv.swap i j) :
    Function.minimalPeriod G'.next j = n := by
  refine Eq.trans ?_ hper
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro q
  have h := next_zpow_swap hO hX (q : ℤ) i
  rw [Equiv.swap_apply_left, zpow_natCast, zpow_natCast] at h
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, h,
    Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_right]

/-- **The centres after an exchange of neighbouring columns.** -/
theorem gridColumns_swap (hper : Function.minimalPeriod G.next i = n) (hij : (j : ℕ) = i + 1)
    {k : ℤ} (hk : (G.next ^ k) i = j) (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) :
    gridColumns G' j = exchange n (gridColumns G i) 0 k ∧ gridRows G' j = gridRows G i := by
  have hz : ∀ q : ℤ, (G'.next ^ q) j = Equiv.swap i j ((G.next ^ q) i) := fun q => by
    simpa using next_zpow_swap hO hX q i
  constructor <;> funext q
  · have hne : j ≠ i := fun e => by simp [e] at hij
    have hij' : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast hij
    simp only [exchange, gridColumns, Grid.Diagram.cornerX, hz, classBump]
    have d₀ : (n : ℤ) ∣ q - 0 ↔ (G.next ^ q) i = i := by simpa using (zpow_eq_iff hper q 0).symm
    have d₁ : (n : ℤ) ∣ q - k ↔ (G.next ^ q) i = j := by rw [← hk, zpow_eq_iff hper]
    simp only [d₀, d₁]
    rcases eq_or_ne ((G.next ^ q) i) i with e | e
    · rw [e, Equiv.swap_apply_left, if_pos rfl, if_neg hne.symm, hij']
      ring
    rcases eq_or_ne ((G.next ^ q) i) j with e' | e'
    · rw [e', Equiv.swap_apply_right, if_neg hne, if_pos rfl, hij']
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne e e', if_neg e, if_neg e']
      ring
  · simp [gridRows, Grid.Diagram.cornerY, hz, hX]

/-- Pictures of the same segments with levels in the same order at all crossings are plane
isotopic. -/
theorem IsPicture.exists_relevel {K : ℝ} {a b lev lev' : ℤ → ℝ} (h : IsCorners n K a b)
    (hD : IsPicture n a b lev D) (hl : IsLevels n a b lev')
    (hsame : ∀ q p, 0 < (lev (2 * q) - lev (2 * p + 1)) * (lev' (2 * q) - lev' (2 * p + 1))) :
    ∃ D', IsPicture n a b lev' D' ∧ D.PlaneIsotopic D' := by
  obtain ⟨D', hD'⟩ := exists_isPicture (isLoose_of_isCorners h) hl
    hD.choose_spec.choose_spec.choose_spec.1
  exact ⟨D', hD', planeIsotopic_of_isDeformable hD hD'
    (isDeformable_of_sameOrder h h (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun q p _ _ =>
      hsame q p⟩

/-- The centres after the half turn are the transposed centres. -/
theorem gridColumns_halfTurn (G : Grid.Diagram n) (i : Fin n) :
    gridColumns G.halfTurn (G.X i) = gridRows G i ∧
      gridRows G.halfTurn (G.X i) = fun q => gridColumns G i (q - 1) := by
  have hi : G.X i = G.O ((G.next ^ (-1 : ℤ)) i) := by
    rw [← Grid.Diagram.X_next, ← Grid.Diagram.next_zpow_add_one]
    simp
  have hz : ∀ q : ℤ, (G.halfTurn.next ^ q) (G.X i) = G.O ((G.next ^ (q - 1)) i) := fun q => by
    rw [hi, Grid.Diagram.halfTurn_next_zpow_apply]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_add_neg]
  constructor <;> funext q
  · have h := gridRows_add_one G i (q - 1)
    rw [sub_add_cancel] at h
    rw [h]
    simp [gridColumns, Grid.Diagram.cornerX, hz]
  · simp [gridRows, gridColumns, Grid.Diagram.cornerY, Grid.Diagram.cornerX, hz,
      Grid.Diagram.halfTurn_X_apply]

/-- **The transposed picture** is a picture of the diagram after the half turn. -/
theorem IsPictured.exists_transposed (h : IsPictured G D) :
    ∃ E, IsPictured G.halfTurn E ∧ (transposed D).PlaneIsotopic E := by
  obtain ⟨i, hper, hD⟩ := h
  obtain ⟨E, hE, hiso⟩ := hD.exists_transposed
  have hper' : Function.minimalPeriod G.halfTurn.next (G.X i) = n := by
    have hi : G.X i = G.O (G.next.symm i) := by
      rw [← Grid.Diagram.X_next, Equiv.apply_symm_apply]
    rw [hi, Grid.Diagram.minimalPeriod_halfTurn_next]
    exact minimalPeriod_eq_of_eq hper _
  rw [← (gridColumns_halfTurn G i).1, ← (gridColumns_halfTurn G i).2] at hE
  obtain ⟨E', hE', hiso'⟩ := hE.exists_relevel (isCorners_grid hper')
    (isLevels_gridLevel n _ _) (lev' := gridLevel) fun q p => by
      simp only [transposedLevels, gridLevel_two_mul, gridLevel_two_mul_add_one]
      rw [show 2 * q - 1 = 2 * (q - 1) + 1 by ring, gridLevel_two_mul_add_one,
        add_sub_cancel_right, gridLevel_two_mul]
      norm_num
  exact ⟨E', ⟨G.X i, hper', hE'⟩, hiso.trans hiso'⟩

end LowDimensionalTopology.GridPicture
