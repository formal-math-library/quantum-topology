import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.CircleBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterSupported

/-!
# The strip of quarters next to a circle of a necklace

On one side of a circle of a necklace the quarters follow one another along the circle, separated
by the arcs which go out of its two vertices. A frame gives coordinates for this: the band of the
circle with this side at positive height and the bands of the two neighbours with the arcs at
positive turns.

## Main definitions

* `Canon.Necklace.Frame`: coordinates along one side of a circle.
* `Canon.Necklace.Frame.piece`: the quarter over a half turn.

## Main results

* `Canon.Necklace.exists_frame`: frames with a prescribed first quarter and first neighbour.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- The sides of the two functions, given for the function `b` and for the other one. -/
def sides (b u v : Bool) : Bool × Bool := bif b then (v, u) else (u, v)

/-- In its band a circle has the side of the height. -/
theorem side_band (i : ZMod n) (s t : ℝ) :
    N.side (N.plane i) (N.band i (s, t)) = decide (0 < t) :=
  decide_eq_decide.2 (by rw [← sign_eq_one_iff, N.sign_height, sign_eq_one_iff])

/-- In its band the other function has the side of the sine of the turn. -/
theorem side_not_band (i : ZMod n) (s t : ℝ) :
    N.side (!N.plane i) (N.band i (s, t)) = decide (0 < Real.sin (2 * π * s)) :=
  decide_eq_decide.2 (by rw [← sign_eq_one_iff, N.sign_height_not, sign_eq_one_iff])

/-- A point off the graph with given sides is in that quarter. -/
theorem mem_quarter_sides {x : F} (hx : x ∉ N.graph) {b u v : Bool}
    (hu : N.side b x = u) (hv : N.side (!b) x = v) : x ∈ N.quarter (sides b u v) := by
  subst hu hv
  cases b <;> exact N.mem_quarter_side hx

/-- Coordinates along one side of the circle `i`: its band with this side at positive height, and
bands of the neighbours through its two vertices with this side at turns in the first half. -/
structure Frame (i : ZMod n) where
  /-- The band of the circle. -/
  band : ℝ × ℝ → F
  /-- The neighbours at the turns zero and one half. -/
  nbr : Bool → ZMod n
  /-- Their bands. -/
  arc : Bool → ℝ × ℝ → F
  /-- The side of positive heights. -/
  above : Bool
  /-- The side of the other function at the turns of negative sine. -/
  other : Bool
  /-- It is a band of the circle. -/
  isCircleBand : N.IsCircleBand band i
  /-- The arcs are bands of the neighbours. -/
  isCircleBand_arc : ∀ b, N.IsCircleBand (arc b) (nbr b)
  /-- They are the two neighbours. -/
  nbr_eq : (nbr false = i - 1 ∧ nbr true = i + 1) ∨ (nbr false = i + 1 ∧ nbr true = i - 1)
  /-- Each starts at its vertex. -/
  arc_zero : ∀ b : Bool, arc b (0, 0) = band (bif b then 1 / 2 else 0, 0)
  /-- Positive heights are on the chosen side. -/
  side_band : ∀ x y : ℝ, 0 < y → N.side (N.plane i) (band (x, y)) = above
  /-- So are the arcs in their first half. -/
  side_arc : ∀ b, ∀ s ∈ Ioo (0 : ℝ) (1 / 2), N.side (N.plane i) (arc b (s, 0)) = above
  /-- The side of the other function follows the sine. -/
  side_other : ∀ x y : ℝ, Real.sin (2 * π * x) ≠ 0 →
    N.side (!N.plane i) (band (x, y)) = bif decide (Real.sin (2 * π * x) < 0) then other else !other

variable {N}

namespace Frame

variable {i : ZMod n} (Φ : N.Frame i)

/-- The quarter over the half turn which ends at `k / 2`. -/
def piece (k : ℕ) : Bool × Bool :=
  sides (N.plane i) Φ.above (bif decide (Even k) then Φ.other else !Φ.other)

/-- Both neighbours have the other function. -/
theorem plane_nbr (b : Bool) : N.plane (Φ.nbr b) = !N.plane i := by
  rcases Φ.nbr_eq with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> cases b <;>
    simp [h₀, h₁, N.plane_add_one, N.plane_sub_one]

/-- The sine in the half turn ending at `k / 2`. -/
theorem sin_neg_iff {k : ℕ} {x : ℝ} (hx : x ∈ Ioo (((k : ℝ) - 1) / 2) (k / 2)) :
    Real.sin (2 * π * x) ≠ 0 ∧ (Real.sin (2 * π * x) < 0 ↔ Even k) := by
  have hπ := Real.pi_pos
  have h1 : 2 * π * x - k * π ∈ Ioo (-π) 0 := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hs : Real.sin (2 * π * x) = (-1) ^ k * Real.sin (2 * π * x - k * π) := by
    rw [← Real.sin_add_nat_mul_pi, sub_add_cancel]
  have hn := Real.sin_neg_of_neg_of_neg_pi_lt h1.2 h1.1
  rcases Nat.even_or_odd k with h | h <;>
    simp only [h.neg_one_pow, one_mul, neg_one_mul] at hs
  · exact ⟨hs ▸ hn.ne, by simp [hs, hn, h]⟩
  · exact ⟨by linarith, by simp [hs, hn.not_gt, Nat.not_even_iff_odd.2 h]⟩

/-- Over a half turn the band above the circle lies in its quarter. -/
theorem band_mem_piece [T2Space F] {k : ℕ} {x y : ℝ}
    (hx : x ∈ Ioo (((k : ℝ) - 1) / 2) (k / 2)) (hy : 0 < y) :
    Φ.band (x, y) ∈ N.quarter (Φ.piece k) := by
  obtain ⟨h0, h1⟩ := sin_neg_iff hx
  refine N.mem_quarter_sides ?_ (Φ.side_band x y hy) ?_
  · rw [Φ.isCircleBand.mem_graph_iff]
    simp [hy.ne', h0]
  · rw [Φ.side_other x y h0]
    simp [h1]

end Frame

/-- There is a frame with a given side, a given quarter before the origin and a given neighbour at
the origin. -/
theorem exists_frame (i : ZMod n) (u v : Bool) {j : ZMod n} (hj : j = i - 1 ∨ j = i + 1) :
    ∃ Φ : N.Frame i, Φ.above = u ∧ Φ.other = v ∧ Φ.nbr false = j := by
  set η : ℝ := bif u then 1 else -1 with hηdef
  set w : ℝ := bif v then 1 else -1 with hwdef
  have hη : η = 1 ∨ η = -1 := by cases u <;> simp [hηdef]
  have hw : w = 1 ∨ w = -1 := by cases v <;> simp [hwdef]
  set lo : ℝ × ℝ → F := fun q => N.band (i - 1) (-η * q.1 + ((1 : ℤ) : ℝ) / 2, 1 * q.2)
  set hi : ℝ × ℝ → F := fun q => N.band (i + 1) (η * q.1 + ((0 : ℤ) : ℝ) / 2, 1 * q.2)
  have hlo : N.IsCircleBand lo (i - 1) :=
    ⟨-η, 1, 1, by rcases hη with h | h <;> simp [h], .inl rfl, fun _ => rfl⟩
  have hhi : N.IsCircleBand hi (i + 1) := ⟨η, 1, 0, hη, .inl rfl, fun _ => rfl⟩
  have hlo0 : lo (0, 0) = N.band i (0, 0) := by
    rw [N.band_zero]; simp [lo, vertex]
  have hhi0 : hi (0, 0) = N.band i (1 / 2, 0) := by rw [N.band_half]; simp [hi]
  have hside : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      N.side (N.plane i) (lo (s, 0)) = u ∧ N.side (N.plane i) (hi (s, 0)) = u := by
    intro s hs
    have hπ := Real.pi_pos
    have h : 0 < Real.sin (2 * π * s) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
    have e₁ : 2 * π * (-η * s + ((1 : ℤ) : ℝ) / 2) = π - η * (2 * π * s) := by push_cast; ring
    have e₂ : 2 * π * (η * s + ((0 : ℤ) : ℝ) / 2) = η * (2 * π * s) := by push_cast; ring
    have hp₁ : N.plane i = !N.plane (i - 1) := by rw [N.plane_sub_one, Bool.not_not]
    have hp₂ : N.plane i = !N.plane (i + 1) := by rw [N.plane_add_one, Bool.not_not]
    constructor
    · show N.side (N.plane i) (N.band (i - 1) _) = u
      rw [hp₁, N.side_not_band, e₁, Real.sin_pi_sub]
      cases u <;> simp [hηdef, h, h.le]
    · show N.side (N.plane i) (N.band (i + 1) _) = u
      rw [hp₂, N.side_not_band, e₂]
      cases u <;> simp [hηdef, h, h.le]
  obtain ⟨μ, rfl⟩ : ∃ μ : Bool, j = (bif μ then i + 1 else i - 1) := by
    rcases hj with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  set ε : ℝ := bif μ then w else -w with hεdef
  set m : ℤ := bif μ then 1 else 0 with hmdef
  have hsin : ∀ x : ℝ, Real.sin (2 * π * (ε * x + (m : ℝ) / 2)) = -w * Real.sin (2 * π * x) := by
    intro x
    rw [show 2 * π * (ε * x + (m : ℝ) / 2) = ε * (2 * π * x) + m * π by ring,
      Real.sin_add_int_mul_pi]
    rcases hw with h | h <;> cases μ <;> simp [hεdef, hmdef, h]
  refine ⟨{
    band := fun q => N.band i (ε * q.1 + m / 2, η * q.2)
    nbr := fun b => bif xor b μ then i + 1 else i - 1
    arc := fun b => bif xor b μ then hi else lo
    above := u
    other := v
    isCircleBand := ⟨ε, η, m, by rcases hw with h | h <;> cases μ <;> simp [hεdef, h], hη,
      fun _ => rfl⟩
    isCircleBand_arc := fun b => by cases b <;> cases μ <;> assumption
    nbr_eq := by cases μ <;> simp
    arc_zero := fun b => by
      have hper : ∀ k : ℤ, ∀ s, N.band i (s + k, 0) = N.band i (s, 0) := fun k s =>
        (N.isAnnularBand i).apply_add_int s 0 k
      cases μ <;> cases b <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, cond_true, cond_false, hlo0, hhi0] <;>
      rcases hw with h | h <;> simp only [hεdef, hmdef, h, cond_true, cond_false] <;>
      first
        | (norm_num; done)
        | (rw [← hper 1 (1 / 2)]; norm_num; done)
        | (rw [← hper (-1) (1 / 2)]; norm_num)
        | (rw [← hper 1 0]; norm_num)
    side_band := fun x y hy => by
      rw [N.side_band]
      cases u <;> simp [hηdef, hy, hy.le]
    side_arc := fun b s hs => by
      cases b <;> cases μ <;> first | exact (hside s hs).1 | exact (hside s hs).2
    side_other := fun x y hx => by
      rw [N.side_not_band, hsin]
      rcases lt_or_gt_of_ne hx with h | h <;> cases v <;>
        simp [hwdef, h, h.not_gt] }, rfl, rfl, by cases μ <;> rfl⟩

end Canon.Necklace

end
