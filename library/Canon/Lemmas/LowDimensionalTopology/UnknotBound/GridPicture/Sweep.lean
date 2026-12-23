/-
The positions and levels met while the first column of a grid diagram moves beneath the others.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Exchange
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Pictured

/-!
# The sweep of the first column

The first column of a grid diagram of a knot is moved to the right, one column at a time, with its
level `-2` and those of its two arms `-1`, below all other parts.

* `LowDimensionalTopology.GridPicture.sweepColumns`: the places of the vertical parts after `k` columns.
* `LowDimensionalTopology.GridPicture.sweepLevel`, `raisedLevel`: the levels, with the passed part raised.
* `LowDimensionalTopology.GridPicture.exists_raised`: raising the passed part does not change the picture.
-/

open Real Set Grid Grid.RoundStair

noncomputable section

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {G : Grid.Diagram n} {i : Fin n}

/-- The place of the column `v` when the column `0` has moved to the place `k`. -/
def sweepPlace (k v : ℕ) : ℕ :=
  if v = 0 then k else if v ≤ k then v - 1 else v

/-- The columns met from column `i` when the first one has moved to the place `k`. -/
def sweepColumns (G : Grid.Diagram n) (i : Fin n) (k : ℕ) (q : ℤ) : ℝ :=
  1 / 2 + sweepPlace k ((G.next ^ q) i : ℕ)

/-- The levels of the sweep, met from the moving column. -/
def sweepLevel (n : ℕ) (m : ℤ) : ℝ :=
  if Even m then if (2 * n : ℤ) ∣ m then -2 else 1
  else if (2 * n : ℤ) ∣ m - 1 ∨ (2 * n : ℤ) ∣ m + 1 then -1 else 0

/-- The levels of the sweep, the part `q₁` raised. -/
def raisedLevel (n : ℕ) (q₁ m : ℤ) : ℝ :=
  if (2 * n : ℤ) ∣ m - 2 * q₁ then 2 else sweepLevel n m

/-- The sweep starts at the grid diagram. -/
theorem sweepColumns_zero (G : Grid.Diagram n) (i : Fin n) :
    sweepColumns G i 0 = gridColumns G i := by
  funext q
  simp only [sweepColumns, gridColumns, Grid.Diagram.cornerX, sweepPlace]
  split_ifs with h₁ h₂
  · simp [h₁]
  · omega
  · rfl

/-- Two places agree only for two columns that agree. -/
theorem sweepPlace_inj {k u v : ℕ} (h : sweepPlace k u = sweepPlace k v) : u = v := by
  unfold sweepPlace at h
  split_ifs at h <;> omega

/-- The places are those of the grid. -/
theorem sweepPlace_lt {k v : ℕ} (hk : k < n) (hv : v < n) : sweepPlace k v < n := by
  unfold sweepPlace
  split_ifs <;> omega

/-- The sweep meets different places at different steps. -/
theorem isCorners_sweep (hper : Function.minimalPeriod G.next i = n) {k : ℕ} (hk : k < n) :
    IsCorners n n (sweepColumns G i k) (gridRows G i) := by
  have h := isCorners_grid hper
  have hne : ∀ u v : ℕ, sweepPlace k u ≠ sweepPlace k v →
      1 ≤ |(1 / 2 + sweepPlace k u : ℝ) - (1 / 2 + sweepPlace k v)| := by
    intro u v huv
    rw [add_sub_add_left_eq_sub]
    rcases lt_or_gt_of_ne huv with g | g
    · have : (sweepPlace k u : ℝ) + 1 ≤ sweepPlace k v := by exact_mod_cast g
      exact le_abs.2 (Or.inr (by linarith))
    · have : (sweepPlace k v : ℝ) + 1 ≤ sweepPlace k u := by exact_mod_cast g
      exact le_abs.2 (Or.inl (by linarith))
  refine ⟨fun q => ?_, h.periodic_snd, fun q => ⟨?_, ?_⟩, h.step_snd, fun u v huv => ?_, h.sep_snd⟩
  · simp only [sweepColumns]
    rw [(Grid.Diagram.zpow_apply_eq_iff G.next i (q + n) q).2 (by simp [hper])]
  · exact hne _ _ fun e => Grid.Diagram.zpow_add_one_ne G q i (Fin.ext (sweepPlace_inj e))
  · have hu := sweepPlace_lt hk ((G.next ^ (q + 1)) i).isLt
    have hv := sweepPlace_lt hk ((G.next ^ q) i).isLt
    have hu' : (sweepPlace k ((G.next ^ (q + 1)) i : ℕ) : ℝ) ≤ n := by exact_mod_cast hu.le
    have hv' : (sweepPlace k ((G.next ^ q) i : ℕ) : ℝ) ≤ n := by exact_mod_cast hv.le
    rw [sweepColumns, sweepColumns, add_sub_add_left_eq_sub, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (sweepPlace k ((G.next ^ (q + 1)) i : ℕ)),
      Nat.cast_nonneg (α := ℝ) (sweepPlace k ((G.next ^ q) i : ℕ))]
  · by_contra hd
    refine absurd huv (not_lt.2 (hne _ _ fun e => hd ?_))
    simpa only [hper] using
      (Grid.Diagram.zpow_apply_eq_iff G.next i u v).1 (Fin.ext (sweepPlace_inj e))

/-- One step of the sweep exchanges the moving column with the next one. -/
theorem exchange_sweepColumns (hper : Function.minimalPeriod G.next i = n) (hi : (i : ℕ) = 0)
    {k : ℕ} {q₁ : ℤ} (hq₁ : ((G.next ^ q₁) i : ℕ) = k + 1) :
    exchange n (sweepColumns G i k) 0 q₁ = sweepColumns G i (k + 1) := by
  funext q
  have e : ∀ r : ℤ, (n : ℤ) ∣ q - r ↔ ((G.next ^ q) i : ℕ) = ((G.next ^ r) i : ℕ) := fun r => by
    have h := Grid.Diagram.zpow_apply_eq_iff G.next i q r
    rw [hper] at h
    rw [← h, Fin.ext_iff]
  have h₀ : (n : ℤ) ∣ q - 0 ↔ ((G.next ^ q) i : ℕ) = 0 := by simpa [hi] using e 0
  have h₁ : (n : ℤ) ∣ q - q₁ ↔ ((G.next ^ q) i : ℕ) = k + 1 := hq₁ ▸ e q₁
  simp only [exchange, sweepColumns, classBump, h₀, h₁]
  generalize ((G.next ^ q) i : ℕ) = w
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [sweepPlace]; ring
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rcases lt_trichotomy w k with g | rfl | g
  · simp [sweepPlace, show w + 1 ≤ k by omega, show w + 1 ≤ k + 1 by omega, g.ne]
  · simp [sweepPlace]; ring
  · simp [sweepPlace, show ¬ w + 1 ≤ k by omega, show ¬ w + 1 ≤ k + 1 by omega, g.ne']

/-- The levels have the period of the diagram. -/
theorem sweepLevel_add (n : ℕ) (m : ℤ) : sweepLevel n (m + 2 * n) = sweepLevel n m := by
  have e : ∀ r : ℤ, (2 * n : ℤ) ∣ m + 2 * n + r ↔ (2 * n : ℤ) ∣ m + r := fun r => by
    rw [add_right_comm, dvd_add_self_right]
  have e₁ : (2 * n : ℤ) ∣ m + 2 * n - 1 ↔ (2 * n : ℤ) ∣ m - 1 := by
    simpa [sub_eq_add_neg] using e (-1)
  simp only [sweepLevel, Int.even_add, even_two_mul, iff_true, dvd_add_self_right, e₁, e 1]

/-- The levels of the vertical parts. -/
theorem sweepLevel_two_mul (n : ℕ) (q : ℤ) :
    sweepLevel n (2 * q) = if (n : ℤ) ∣ q then -2 else 1 := by
  simp only [sweepLevel, even_two_mul, if_true, mul_dvd_mul_iff_left (two_ne_zero' ℤ)]

/-- The levels of the horizontal parts. -/
theorem sweepLevel_two_mul_add_one (n : ℕ) (p : ℤ) :
    sweepLevel n (2 * p + 1) = if (n : ℤ) ∣ p ∨ (n : ℤ) ∣ p + 1 then -1 else 0 := by
  rw [sweepLevel, if_neg (by simp [parity_simps]), add_sub_cancel_right,
    show (2 * p + 1 + 1 : ℤ) = 2 * (p + 1) by ring]
  simp only [mul_dvd_mul_iff_left (two_ne_zero' ℤ)]

/-- The raised levels of the vertical parts. -/
theorem raisedLevel_two_mul (n : ℕ) (q₁ q : ℤ) :
    raisedLevel n q₁ (2 * q) = if (n : ℤ) ∣ q - q₁ then 2 else sweepLevel n (2 * q) := by
  simp only [raisedLevel, ← mul_sub, mul_dvd_mul_iff_left (two_ne_zero' ℤ)]

/-- The raised levels of the horizontal parts. -/
theorem raisedLevel_two_mul_add_one (n : ℕ) (q₁ p : ℤ) :
    raisedLevel n q₁ (2 * p + 1) = sweepLevel n (2 * p + 1) := by
  rw [raisedLevel, if_neg]
  intro h
  have := (dvd_mul_right 2 (n : ℤ)).trans h
  omega

/-- The levels lie between `-2` and `1`, and only the moving part has `-2`. -/
theorem sweepLevel_bounds (n : ℕ) (m : ℤ) :
    sweepLevel n m ≤ 1 ∧ (¬ (2 * n : ℤ) ∣ m → -1 ≤ sweepLevel n m) ∧ -2 ≤ sweepLevel n m := by
  unfold sweepLevel
  split_ifs <;> (norm_num; try assumption)

/-- The raised levels have the period of the diagram. -/
theorem raisedLevel_add (n : ℕ) (q₁ m : ℤ) : raisedLevel n q₁ (m + 2 * n) = raisedLevel n q₁ m := by
  simp only [raisedLevel, show m + 2 * (n : ℤ) - 2 * q₁ = m - 2 * q₁ + 2 * n by ring,
    dvd_add_self_right, sweepLevel_add]

/-- Every raised vertical level differs from every horizontal one. -/
theorem raisedLevel_ne (n : ℕ) (q₁ q p : ℤ) :
    raisedLevel n q₁ (2 * q) ≠ raisedLevel n q₁ (2 * p + 1) := by
  rw [raisedLevel_two_mul, raisedLevel_two_mul_add_one, sweepLevel_two_mul,
    sweepLevel_two_mul_add_one]
  split_ifs <;> norm_num

/-- Only the passed part has the highest of the raised levels. -/
theorem raisedLevel_lt_two (n : ℕ) {q₁ m : ℤ} (hm : ¬ (2 * n : ℤ) ∣ m - 2 * q₁) :
    raisedLevel n q₁ m < 2 := by
  rw [raisedLevel, if_neg hm]
  linarith [(sweepLevel_bounds n m).1]

/-- Only the moving part has the lowest of the raised levels. -/
theorem neg_two_lt_raisedLevel (n : ℕ) (q₁ : ℤ) {m : ℤ} (hm : ¬ (2 * n : ℤ) ∣ m) :
    -2 < raisedLevel n q₁ m := by
  rw [raisedLevel]
  split_ifs
  · norm_num
  · linarith [(sweepLevel_bounds n m).2.1 hm]

/-- **Raising the passed part.**  A picture at the levels of the sweep is plane isotopic to one at
the raised levels. -/
theorem exists_raised {K : ℝ} {a b : ℤ → ℝ} {q₁ : ℤ} {E : Diagram.PlaneDiagram 1}
    (h : IsCorners n K a b) (hn : 0 < n) (h₀ : ¬ (n : ℤ) ∣ q₁)
    (hE : IsPicture n a b (sweepLevel n) E) :
    ∃ F, IsPicture n a b (raisedLevel n q₁) F ∧ E.PlaneIsotopic F := by
  obtain ⟨F, hF⟩ := exists_isPicture (isLoose_of_isCorners h) (lev := raisedLevel n q₁)
    ⟨raisedLevel_add n q₁, fun q p _ => raisedLevel_ne n q₁ q p⟩ hn
  refine ⟨F, hF, planeIsotopic_of_isDeformable hE hF
    (isDeformable_of_sameOrder h h (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun q p _ _ => ?_⟩
  rw [raisedLevel_two_mul, raisedLevel_two_mul_add_one, sweepLevel_two_mul,
    sweepLevel_two_mul_add_one]
  split_ifs <;> norm_num
  all_goals exact h₀ (by simpa using dvd_sub ‹(n : ℤ) ∣ q› ‹(n : ℤ) ∣ q - q₁›)

end LowDimensionalTopology.GridPicture
