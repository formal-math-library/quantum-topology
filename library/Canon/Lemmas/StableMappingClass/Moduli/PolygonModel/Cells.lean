/-
The cells that compare the polygon model of a closed surface with the disc with bands.
-/
import Canon.Lemmas.Surface.LoneBandModel
import Canon.Lemmas.Surface.PolygonAngle
import Canon.Skein.Surfaces

/-!
# The polygon cut into bands, sectors and a cap

The `4 g`-gon is cut by the circle of radius `1 / 2` into a cap and an annulus, and the annulus
into `4 g` band cells and `4 g` sector cells, one pair at each side.  A band cell goes onto half of
a band of the disc with crossed bands, the side going to the core of the band; a sector cell goes
onto the sector of the disc between the middles of two arcs of attachment, the side going to the
two radii.  Angles on both circles are counted in units of `Surface.BandModel.step g`, so a full
turn is `8 g`.

## Main definitions

* `polar`: a point of the plane by its angle in steps and its radius.
* `bandTurn`, `sectorTurn`: the angles of the cells in the polygon.
* `bandCell`, `sectorCell`: the cells in the disc with bands.

## Main results

* `polar_eq_polar_iff`: polar coordinates.
* `bandCell_zero`, `bandCell_one`: band cells end on the sector cells next to them.
-/

open Set Metric Topology
open Surface.BandModel

noncomputable section

namespace StableMappingClass.Moduli.PolygonModel

variable {g : ℕ}

/-- A side of the polygon: its handle and its place in the handle. -/
abbrev Side (g : ℕ) : Type := Fin g × Fin 4

/-- The number of a side. -/
def sideIndex (d : Side g) : ℕ := 4 * (d.1 : ℕ) + d.2

/-- There are `4 g` sides. -/
theorem sideIndex_lt (d : Side g) : sideIndex d < 4 * g := by
  have := d.1.isLt
  have := d.2.isLt
  unfold sideIndex
  omega

/-- A side is known by its number. -/
theorem sideIndex_injective : Function.Injective (sideIndex (g := g)) := fun d e h => by
  have := d.2.isLt
  have := e.2.isLt
  unfold sideIndex at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every number below `4 g` is the number of a side. -/
theorem exists_sideIndex_eq {k : ℕ} (hk : k < 4 * g) : ∃ d : Side g, sideIndex d = k :=
  ⟨(⟨k / 4, by omega⟩, ⟨k % 4, by omega⟩), Nat.div_add_mod k 4⟩

/-- The point at an angle counted in steps and a radius. -/
def polar (g : ℕ) (θ ρ : ℝ) : ℂ := (ρ : ℂ) * (Circle.exp (step g * θ) : ℂ)

/-- The modulus is the radius. -/
theorem norm_polar (θ ρ : ℝ) : ‖polar g θ ρ‖ = |ρ| := by
  rw [polar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A full turn changes nothing. -/
theorem polar_add_turn (hg : 0 < g) (θ ρ : ℝ) (n : ℤ) :
    polar g (θ + n * (8 * g)) ρ = polar g θ ρ := by
  have h : Circle.exp (step g * (θ + n * (8 * g))) = Circle.exp (step g * θ) :=
    Circle.exp_eq_exp.2 ⟨n, by rw [mul_add, mul_left_comm, step_mul hg]⟩
  rw [polar, polar, h]

/-- Points with positive radii are equal only when the radii are and the angles differ by whole
turns. -/
theorem polar_eq_polar_iff (hg : 0 < g) {θ θ' ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    polar g θ ρ = polar g θ' ρ' ↔ ρ = ρ' ∧ ∃ n : ℤ, θ = θ' + n * (8 * g) := by
  refine ⟨fun h => ?_, fun ⟨h, n, hn⟩ => by rw [hn, polar_add_turn hg, h]⟩
  have e : ρ = ρ' := by
    have := congrArg (fun w : ℂ => ‖w‖) h
    simpa [norm_polar, abs_of_pos hρ, abs_of_pos hρ'] using this
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext (mul_left_cancel₀ (by simpa using hρ.ne') h))
  exact ⟨n, mul_left_cancel₀ (step_pos hg).ne' (by linear_combination hn - n * step_mul hg)⟩

/-- Every point has polar coordinates with an angle in a given turn. -/
theorem exists_polar_eq (hg : 0 < g) (z : ℂ) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 8 * g), polar g θ ‖z‖ = z := by
  obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico (Real.two_pi_pos) z.arg (step g * a)
  have hs := step_pos hg
  refine ⟨θ / step g, ⟨(le_div_iff₀ hs).2 (by linarith [hθ.1]), (div_lt_iff₀ hs).2 ?_⟩, ?_⟩
  · calc θ < step g * a + 2 * Real.pi := hθ.2
      _ = (a + 8 * g) * step g := by rw [← step_mul hg]; ring
  · rw [polar, mul_div_cancel₀ _ hs.ne', ← hθe, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- The middle of an interval of angles shorter than a turn is met once. -/
theorem eq_of_eq_add_turn {θ θ' : ℝ} {n : ℤ} (h : θ = θ' + n * (8 * g))
    (h₁ : θ - θ' < 8 * g) (h₂ : θ' - θ < 8 * g) : θ = θ' := by
  have hg : (0 : ℝ) < 8 * g := by linarith
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have hn2 : (-1 : ℝ) < n := by nlinarith
  have hn : n = 0 := by
    have a : n < 1 := by exact_mod_cast hn1
    have b : -1 < n := by exact_mod_cast hn2
    omega
  simpa [hn] using h

/-- The angle of a band cell in the polygon. -/
def bandTurn (d : Side g) (t : ℝ) : ℝ := 2 * sideIndex d + 1 / 2 + t

/-- The angle of a sector cell in the polygon. -/
def sectorTurn (d : Side g) (a : ℝ) : ℝ := 2 * sideIndex d + 2 + a / 2

/-- The band at a side. -/
def sideBand (d : Side g) : Fin g ⊕ Fin g :=
  ![Sum.inr d.1, Sum.inl d.1, Sum.inr d.1, Sum.inl d.1] d.2

/-- A band of the disc with `2 g` crossed bands. -/
def bandMap (x : Fin g ⊕ Fin g) : C(unitInterval × unitInterval, ℂ × ℝ) :=
  loneBand g 0 (Sum.inl x)

/-- Half of a point of the unit interval. -/
def half (l : unitInterval) : unitInterval :=
  ⟨(l : ℝ) / 2, by linarith [l.2.1], by linarith [l.2.2]⟩

/-- The square of a band cell: the half of the band at the side of the chain, read forwards. -/
def sideSquare (r : Fin 4) (t l : unitInterval) : unitInterval × unitInterval :=
  ![(unitInterval.symm (half l), t), (half l, unitInterval.symm t),
    (half l, unitInterval.symm t), (unitInterval.symm (half l), t)] r

/-- The band cell of a side. -/
def bandCell (d : Side g) (t l : unitInterval) : ℂ × ℝ :=
  bandMap (sideBand d) (sideSquare d.2 t l)

/-- The place among the free arcs of the one that follows a side. -/
def arcPlace (r : Fin 4) : Fin 4 := ![2, 1, 0, 3] r

/-- The places of the free arcs differ. -/
theorem arcPlace_injective : Function.Injective arcPlace := by decide

/-- The middle angle of the sector of a side. -/
def sectorAngle (d : Side g) : ℝ := 2 * sideIndex (d.1, arcPlace d.2) + 3 / 2

/-- The radius of a point of a sector cell. -/
def sectorRadius (a l : ℝ) : ℝ := 1 - l + l * |a|

/-- The angle of a point of a sector cell, from the middle of the sector. -/
def sectorShift (a l : ℝ) : ℝ := a * (1 + l) / (2 * sectorRadius a l)

/-- The sector cell of a side. -/
def sectorCell (d : Side g) (a l : ℝ) : ℂ :=
  polar g (sectorAngle d + sectorShift a l) (sectorRadius a l)

/-- The side before a side. -/
def prevSide (d : Side g) : Side g :=
  if h : (d.2 : ℕ) = 0 then
    (⟨if (d.1 : ℕ) = 0 then g - 1 else d.1 - 1, by have := d.1.isLt; split <;> omega⟩, 3)
  else (d.1, ⟨d.2 - 1, by omega⟩)

/-- The number of the side before. -/
theorem sideIndex_prevSide (d : Side g) :
    ∃ n : ℤ, (sideIndex d : ℤ) = sideIndex (prevSide d) + 1 + n * (4 * g) := by
  obtain ⟨i, r⟩ := d
  have := i.isLt
  have := r.isLt
  unfold prevSide sideIndex
  by_cases hr : (r : ℕ) = 0
  · by_cases hi : (i : ℕ) = 0
    · exact ⟨-1, by simp [hr, hi]; omega⟩
    · exact ⟨0, by simp [hr, hi]; omega⟩
  · exact ⟨0, by simp [hr]; omega⟩

/-- The angle at which a band leaves the disc. -/
def bandFoot (x : Fin g ⊕ Fin g) (e : Bool) : ℝ :=
  Sum.elim (fun i : Fin g => 8 * (i : ℝ) + if e then 6 else 3)
    (fun i : Fin g => 8 * (i : ℝ) + if e then 4 else 1) x

/-- The bottom side of a band. -/
theorem bandMap_zero (x : Fin g ⊕ Fin g) (s : unitInterval) :
    bandMap x (s, 0) = (polar g (bandFoot x false - s) 1, 0) := by
  rcases x with i | i
  · change ((Circle.exp (bandAngle g (step g * (8 * (i : ℝ) + 9 / 2)) (s, 0)) : ℂ),
      bandHeight g (s, 0)) = _
    rw [bandHeight_zero, bandAngle_zero, polar, Complex.ofReal_one, one_mul]
    congr 3
    simp [bandFoot]
    ring
  · change ((((1 + bandHeight g (s, 0) : ℝ) : ℂ) *
      Circle.exp (bandAngle g (step g * (8 * (i : ℝ) + 5 / 2)) (s, 0)), (0 : ℝ))) = _
    rw [bandHeight_zero, bandAngle_zero, add_zero, polar]
    congr 4
    simp [bandFoot]
    ring

/-- The top side of a band. -/
theorem bandMap_one (x : Fin g ⊕ Fin g) (s : unitInterval) :
    bandMap x (s, 1) = (polar g (bandFoot x true + s) 1, 0) := by
  rcases x with i | i
  · change ((Circle.exp (bandAngle g (step g * (8 * (i : ℝ) + 9 / 2)) (s, 1)) : ℂ),
      bandHeight g (s, 1)) = _
    rw [bandHeight_one, bandAngle_one, polar, Complex.ofReal_one, one_mul]
    congr 3
    simp [bandFoot]
    ring
  · change ((((1 + bandHeight g (s, 1) : ℝ) : ℂ) *
      Circle.exp (bandAngle g (step g * (8 * (i : ℝ) + 5 / 2)) (s, 1)), (0 : ℝ))) = _
    rw [bandHeight_one, bandAngle_one, add_zero, polar]
    congr 4
    simp [bandFoot]
    ring

/-- The band cell of a side ends on its sector cell. -/
theorem bandCell_one (d : Side g) (l : unitInterval) :
    bandCell d 1 l = (sectorCell d (-1) l, 0) := by
  have hρ : sectorRadius (-1) l = 1 := by simp [sectorRadius]
  obtain ⟨i, r⟩ := d
  simp only [bandCell, sectorCell, hρ, sectorShift]
  fin_cases r <;>
    simp [sideBand, sideSquare, bandMap_zero, bandMap_one, unitInterval.coe_symm_eq] <;>
    congr 1 <;> simp [bandFoot, sectorAngle, sideIndex, arcPlace, half] <;> ring

/-- The band cell of a side begins on the sector cell of the side before. -/
theorem bandCell_zero (hg : 0 < g) (d : Side g) (l : unitInterval) :
    bandCell d 0 l = (sectorCell (prevSide d) 1 l, 0) := by
  have hρ : sectorRadius 1 l = 1 := by simp [sectorRadius]
  simp only [bandCell, sectorCell, hρ, sectorShift]
  obtain ⟨i, r⟩ := d
  fin_cases r
  · rw [← polar_add_turn hg _ 1 (if (i : ℕ) = 0 then -1 else 0)]
    rcases i with ⟨_ | j, hj⟩ <;>
      simp [sideBand, sideSquare, bandMap_zero, unitInterval.coe_symm_eq] <;>
      congr 1 <;>
      simp [bandFoot, prevSide, sectorAngle, sideIndex, arcPlace, half,
        Nat.cast_sub (by omega : 1 ≤ g)] <;>
      ring
  all_goals
    simp [sideBand, sideSquare, bandMap_zero, bandMap_one, unitInterval.coe_symm_eq]
    congr 1
    simp [bandFoot, prevSide, sectorAngle, sideIndex, arcPlace, half]
    ring

end StableMappingClass.Moduli.PolygonModel
