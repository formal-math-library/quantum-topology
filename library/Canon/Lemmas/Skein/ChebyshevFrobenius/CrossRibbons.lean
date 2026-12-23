/-
The two bands of a crossing of two components as graphs over flat ribbons of the once-punctured
torus, in a cross model of the crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SlabInverse
import Canon.Lemmas.Skein.ChebyshevFrobenius.ReparamInverse
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.Staircase
import Canon.Lemmas.Skein.Punctured.ProjBand
import Canon.Lemmas.Skein.Punctured.Diagonals
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.OrientedBall

/-!
# The bands of a crossing as graphs over flat ribbons

Let `j` be a cross model (`Skein.KCF.IsCrossModel`) of the crossing of the bands `b i₁` (upper)
and `b i₂` (lower) of a family of bands in the ball `φ`: an embedding of the thickened
once-punctured torus which is the tube of the first band over the curve `y = 1/2`, the tube of
the second band over the curve `x = 1/2`, and the ball after `Skein.KCF.slabPoint` over the
window of the crossing.  This file shows that, for every `0 < ρ ≤ r`, the two bands thinned by
`ρ` are graphs of smooth height functions over flat ribbons of the punctured torus of slopes
`(1, 0)` and `(0, 1)`, the first graph above the second where the ribbons meet, and that the
graphs of the heights reversed in the window are the two bands with the crossing changed.

With `R₁`, `R₂` the inverses of the reparametrisations `S₁`, `S₂` of the two tubes, the ribbons
are `(s, u) ↦ proj (R₁ s, 1/2 + ρ e₁ u / 32)` and `(s, u) ↦ proj (1/2 + ρ e₂ u / 32, R₂ s)` for
`|u| ≤ 1`.  Over a point of the window with coordinates `(X, Y)` the height of the model at
which the slab reaches the height `z` of the ball is `Skein.KCF.slabInv r X Y z`; the upper band
is at the height `hill X` of the ball and the lower one at the height `-hill Y`, and these
heights are reached because `hill X (1 - hill Y) ≤ 8 Y² < r` on the thin ribbons.

## Main definitions

* `Skein.KCF.ribbonHeight`: the height of a ribbon of the model.
* `Skein.KCF.IsArm`: the part of a cross model along one of its two bands.
* `Skein.KCF.armBand`: the band of the plane under a ribbon.

## Main results

* `Skein.KCF.IsArm.graph`, `Skein.KCF.IsArm.graph_neg_of_notMem`,
  `Skein.KCF.IsArm.graph_neg_of_strip`: the graphs of the heights over a ribbon.
* `Skein.KCF.isFlatRibbon_armBand`, `Skein.KCF.isFlatRibbon_armBand_swap`: the ribbons are flat.
* `Skein.KCF.ribbonHeight_lt_ribbonHeight`: the upper ribbon is above the lower one.
* `Skein.KCF.IsCrossModel.exists_ribbons`: the two bands of a crossing, and the two bands of the
  crossing changed, as graphs over flat ribbons.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured Filter Topology

/-! ### The difference from the nearest half-integer -/

/-- A real number is a half-integer plus its difference from the nearest half-integer. -/
theorem eq_offHalf_add (x : ℝ) : x = 1 / 2 + offHalf x + round (x - 1 / 2) := by
  unfold offHalf
  ring

/-- Off the integers, the difference from the nearest half-integer is locally the difference
from one half-integer. -/
theorem eventually_offHalf_eq {x₀ : ℝ} (h : |offHalf x₀| < 1 / 2) :
    ∀ᶠ x in 𝓝 x₀, offHalf x = x - 1 / 2 - round (x₀ - 1 / 2) := by
  have hpos : 0 < 1 / 2 - |offHalf x₀| := by linarith
  filter_upwards [Metric.ball_mem_nhds x₀ hpos] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h1 : x - 1 / 2 = (round (x₀ - 1 / 2) : ℝ) + (offHalf x₀ + (x - x₀)) := by
    unfold offHalf
    ring
  have h2 : |offHalf x₀ + (x - x₀)| < 1 / 2 := by
    have := abs_add_le (offHalf x₀) (x - x₀)
    linarith
  have h3 : round (x - 1 / 2) = round (x₀ - 1 / 2) := by
    rw [h1]
    exact Squeeze.round_add_eq _ h2
  unfold offHalf
  rw [h3]

/-- The distance from the nearest half-integer is continuous: a point at distance more than `a`
has a neighbourhood of such points. -/
theorem eventually_lt_abs_offHalf {x₀ a : ℝ} (h : a < |offHalf x₀|) :
    ∀ᶠ x in 𝓝 x₀, a < |offHalf x| := by
  have hpos : 0 < |offHalf x₀| - a := by linarith
  filter_upwards [Metric.ball_mem_nhds x₀ hpos] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h1 := StripSurgery.abs_gap_sub_le (x - 1 / 2) (x₀ - 1 / 2)
  have h2 : x - 1 / 2 - (x₀ - 1 / 2) = x - x₀ := by ring
  rw [h2] at h1
  have h3 := (abs_le.1 h1).1
  change a < StripSurgery.gap (x - 1 / 2)
  change a < StripSurgery.gap (x₀ - 1 / 2) at h
  change |x - x₀| < StripSurgery.gap (x₀ - 1 / 2) - a at hx
  linarith

/-! ### The heights of the ribbons -/

/-- At the height `0` of the model the slab is at the height `0` of the ball. -/
theorem slabHeight_zero (r X Y : ℝ) : slabHeight r X Y 0 = 0 := by
  have h1 : Real.smoothTransition (3 * (0 : ℝ) + 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : Real.smoothTransition (3 * (0 : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  unfold slabHeight level tilt
  rw [h1, h2]
  ring

/-- The height `0` of the ball is reached at the height `0` of the model. -/
theorem slabInv_zero {r : ℝ} (hr : 0 < r) (X Y : ℝ) : slabInv r X Y 0 = 0 := by
  have := slabInv_slabHeight hr X Y 0
  rwa [slabHeight_zero] at this

/-- The height of the slab is symmetric in the two coordinates of the plane. -/
theorem slabHeight_comm (r X Y t : ℝ) : slabHeight r X Y t = slabHeight r Y X t := by
  unfold slabHeight
  rw [mul_comm (hill X)]

/-- The height of the slab is even in the first coordinate of the plane. -/
theorem slabHeight_neg (r X Y t : ℝ) : slabHeight r (-X) Y t = slabHeight r X Y t := by
  unfold slabHeight
  rw [hill_neg]

/-- The inverse of the height of the slab is symmetric in the two coordinates of the plane. -/
theorem slabInv_comm (r X Y z : ℝ) : slabInv r X Y z = slabInv r Y X z := by
  unfold slabInv
  rw [show slabHeight r X Y = slabHeight r Y X from funext fun t => slabHeight_comm r X Y t]

/-- The heights `σ hill X`, `|σ| ≤ 1`, are reached by the slab over `(X, Y)` for small `Y`. -/
theorem abs_mul_hill_lt {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) {σ X Y : ℝ} (hσ : |σ| ≤ 1)
    (hY : |Y| ≤ r / 2) : |σ * hill X| < r + hill X * hill Y := by
  have h1 : 1 - hill Y ≤ 8 * Y ^ 2 := one_sub_hill_le (hY.trans (by linarith))
  have h2 : Y ^ 2 ≤ (r / 2) ^ 2 := by
    have := abs_le.1 hY
    nlinarith [this.1, this.2]
  have h3 : |σ * hill X| ≤ hill X := by
    rw [abs_mul, abs_of_nonneg (hill_nonneg X)]
    exact mul_le_of_le_one_left (hill_nonneg X) hσ
  have h4 : hill X * (1 - hill Y) ≤ 1 * (1 - hill Y) :=
    mul_le_mul_of_nonneg_right (hill_le_one X) (by linarith [hill_le_one Y])
  nlinarith

/-- The inverse of the height of the slab is strictly increasing on the heights reached. -/
theorem slabInv_lt_slabInv {r : ℝ} (hr : 0 < r) {X Y z z' : ℝ}
    (hz : |z| < r + hill X * hill Y) (hz' : |z'| < r + hill X * hill Y) (h : z < z') :
    slabInv r X Y z < slabInv r X Y z' := by
  by_contra hcon
  have h1 := (strictMono_slabHeight hr X Y).monotone (not_lt.1 hcon)
  rw [slabHeight_slabInv hz, slabHeight_slabInv hz'] at h1
  linarith

/-- The height of a ribbon of the model: over the point of the plane with coordinates
`X = 8 offHalf (R s)` along the ribbon and `Y = 8 κ clamp u` across it, the height of the model at
which the slab reaches the height `σ hill X` of the ball. -/
def ribbonHeight (r κ : ℝ) (R : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  slabInv r (8 * offHalf (R p.1)) (8 * (κ * StripSurgery.clamp p.2))
    (σ * hill (8 * offHalf (R p.1)))

/-- The coordinate across a ribbon is small. -/
theorem abs_eight_mul_clamp_le {r κ : ℝ} (hκ : 32 * |κ| ≤ r) (u : ℝ) :
    |8 * (κ * StripSurgery.clamp u)| ≤ r / 2 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 := StripSurgery.abs_clamp_le u
  have h2 := abs_nonneg κ
  have h3 := abs_nonneg (StripSurgery.clamp u)
  nlinarith

/-- The height of a ribbon vanishes off the hill. -/
theorem ribbonHeight_of_le {r : ℝ} (hr : 0 < r) (κ : ℝ) (R : ℝ → ℝ) (σ : ℝ) {p : ℝ × ℝ}
    (h : 1 / 8 ≤ |offHalf (R p.1)|) : ribbonHeight r κ R σ p = 0 := by
  have h1 : hill (8 * offHalf (R p.1)) = 0 := by
    refine hill_of_one_le ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  unfold ribbonHeight
  rw [h1, mul_zero, slabInv_zero hr]

/-- The height of a ribbon is the height of the model at which the slab reaches the height
`σ hill X` of the ball. -/
theorem slabHeight_ribbonHeight {r κ σ : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hκ : 32 * |κ| ≤ r)
    (hσ : |σ| ≤ 1) (R : ℝ → ℝ) (p : ℝ × ℝ) :
    slabHeight r (8 * offHalf (R p.1)) (8 * (κ * StripSurgery.clamp p.2))
      (ribbonHeight r κ R σ p) = σ * hill (8 * offHalf (R p.1)) :=
  slabHeight_slabInv (abs_mul_hill_lt hr hr' hσ (abs_eight_mul_clamp_le hκ _))

/-- The height of a ribbon has period `1` along the ribbon. -/
theorem ribbonHeight_add_one {r κ σ : ℝ} {R : ℝ → ℝ} {m : ℤ} (hR : ∀ s, R (s + 1) = R s + m)
    (s u : ℝ) : ribbonHeight r κ R σ (s + 1, u) = ribbonHeight r κ R σ (s, u) := by
  unfold ribbonHeight
  simp only [hR, offHalf_add_int]

/-- The height of a ribbon is smooth. -/
theorem contDiff_ribbonHeight {r κ σ : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hκ : 32 * |κ| ≤ r)
    (hσ : |σ| ≤ 1) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (ribbonHeight r κ R σ) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  have hRc : Tendsto (fun p : ℝ × ℝ => R p.1) (𝓝 p₀) (𝓝 (R p₀.1)) :=
    (hR.continuous.comp continuous_fst).continuousAt
  by_cases hx : |offHalf (R p₀.1)| < 1 / 2
  · have hev : ∀ᶠ p in 𝓝 p₀, ribbonHeight r κ R σ p =
        slabInv r (8 * (R p.1 - 1 / 2 - round (R p₀.1 - 1 / 2)))
          (8 * (κ * StripSurgery.clamp p.2))
          (σ * hill (8 * (R p.1 - 1 / 2 - round (R p₀.1 - 1 / 2)))) := by
      filter_upwards [hRc.eventually (eventually_offHalf_eq hx)] with p hp
      unfold ribbonHeight
      rw [hp]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hR1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 := hR.comp contDiff_fst
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => StripSurgery.clamp p.2 :=
      StripSurgery.contDiff_clamp.comp contDiff_snd
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ((8 * (R p.1 - 1 / 2 - round (R p₀.1 - 1 / 2)), 8 * (κ * StripSurgery.clamp p.2),
          σ * hill (8 * (R p.1 - 1 / 2 - round (R p₀.1 - 1 / 2)))) : ℝ × ℝ × ℝ) := by
      have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => 8 * (R p.1 - 1 / 2 - round (R p₀.1 - 1 / 2)) :=
        contDiff_const.mul ((hR1.sub contDiff_const).sub contDiff_const)
      exact hX.prodMk ((contDiff_const.mul (contDiff_const.mul hc)).prodMk
        (contDiff_const.mul (contDiff_hill.comp hX)))
    have hz : |σ * hill (8 * (R p₀.1 - 1 / 2 - round (R p₀.1 - 1 / 2)))| <
        r + hill (8 * (R p₀.1 - 1 / 2 - round (R p₀.1 - 1 / 2))) *
          hill (8 * (κ * StripSurgery.clamp p₀.2)) :=
      abs_mul_hill_lt hr hr' hσ (abs_eight_mul_clamp_le hκ _)
    exact (contDiffAt_slabInv hr hz).comp p₀ hg.contDiffAt
  · have hx' : (1 : ℝ) / 8 < |offHalf (R p₀.1)| := by linarith [not_lt.1 hx]
    have hev : ∀ᶠ p in 𝓝 p₀, ribbonHeight r κ R σ p = 0 := by
      filter_upwards [hRc.eventually (eventually_lt_abs_offHalf hx')] with p hp
      exact ribbonHeight_of_le hr κ R σ hp.le
    exact contDiffAt_const.congr_of_eventuallyEq hev


/-! ### Points of the cubes -/

/-- A point of `ℝ³` with coordinates in `[-3, 3]` lies in the standard ball. -/
theorem mem_standardBall_mk {a b c : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : |c| ≤ 3) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
  intro k
  fin_cases k <;> simpa

/-- A point of `ℝ³` with coordinates in `[-5/2, 5/2]` lies in the inner cube. -/
theorem mem_innerCube_mk {a b c : ℝ} (ha : |a| ≤ 5 / 2) (hb : |b| ≤ 5 / 2) (hc : |c| ≤ 5 / 2) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ innerCube := by
  intro k
  fin_cases k <;> simpa

/-- The height `ε hill x`, `|ε| = 1`, is at most `1` in absolute value. -/
theorem abs_mul_hill_le {ε : ℝ} (hε : |ε| = 1) (x : ℝ) : |ε * hill x| ≤ 1 := by
  rw [abs_mul, hε, one_mul, abs_of_nonneg (hill_nonneg x)]
  exact hill_le_one x

/-- The level `0` of the model is the level `0` of the tubes. -/
theorem level_zero (r : ℝ) : level r 0 = 0 := by
  simp [level]

/-! ### One arm of a cross model -/

/-- **One arm of a cross model.**  The band `c` has the tube `π`, with flat strip
`π (x, w, 0) = c (S x, e w)`, which in the window is the ball `φ` after the frame
`(x, w, z) ↦ A (8 (x - 1/2), 8 w, ε hill (8 (x - 1/2)) + z)`; the model `j` is the tube over the
points `P x w` of the plane on the arm and the ball after the slab in the window.  Here `A` is a
symmetry of the cubes and `ε = ±1` says whether the band is the upper or the lower one. -/
structure IsArm {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (j : Surface.puncturedTorus × ℝ → M)
    (c : ℝ × ℝ → M) (S : ℝ → ℝ) (e r : ℝ) (π : EuclideanSpace ℝ (Fin 3) → M)
    (P : ℝ → ℝ → ℝ × ℝ) (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    Prop where
  radius_pos : 0 < r
  radius_le : r ≤ 1 / 32
  sign : |ε| = 1
  flat : ∀ x w : ℝ, |w| ≤ r → π !₂[x, w, 0] = c (S x, e * w)
  tube_add : ∀ (x w z : ℝ) (k : ℤ), π !₂[x + k, w, z] = π !₂[x, w, z]
  adapted : ∀ x w z : ℝ, |x - 1 / 2| ≤ 5 / 16 → |w| ≤ r → |z| ≤ r →
    π !₂[x, w, z] = φ (A !₂[8 * (x - 1 / 2), 8 * w, ε * hill (8 * (x - 1 / 2)) + z])
  notMem : ∀ x w z : ℝ, 5 / 16 < |x - 1 / 2| → |x - 1 / 2| ≤ 1 / 2 →
    π !₂[x, w, z] ∉ φ '' innerCube
  arm : ∀ x w t : ℝ, 1 / 4 ≤ |x - 1 / 2| → |x - 1 / 2| ≤ 1 / 2 → |w| ≤ r →
    j (proj (P x w), t) = π !₂[x, w, level r t]
  window : ∀ x w t : ℝ, |x - 1 / 2| ≤ 5 / 16 → |w| ≤ r →
    j (proj (P x w), t) =
      φ (A !₂[8 * (x - 1 / 2), 8 * w, slabHeight r (8 * (x - 1 / 2)) (8 * w) t])
  proj_add : ∀ (x w : ℝ) (k : ℤ), proj (P (x + k) w) = proj (P x w)
  injective : Function.Injective A
  mem_innerCube : ∀ q, A q ∈ innerCube ↔ q ∈ innerCube
  mem_standardBall : ∀ q, A q ∈ standardBall ↔ q ∈ standardBall
  injOn : InjOn φ standardBall

namespace IsArm

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M} {j : Surface.puncturedTorus × ℝ → M}
  {c : ℝ × ℝ → M} {S : ℝ → ℝ} {e r : ℝ} {π : EuclideanSpace ℝ (Fin 3) → M}
  {P : ℝ → ℝ → ℝ × ℝ} {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {R : ℝ → ℝ} {κ ρ : ℝ}

/-- The coordinate across the ribbon stays within the radius of the tube. -/
theorem abs_mul_le (h : IsArm φ j c S e r π P A ε) (hκr : 32 * |κ| ≤ r) {u : ℝ} (hu : |u| ≤ 1) :
    |κ * u| ≤ r := by
  rw [abs_mul]
  have h1 := abs_nonneg κ
  have h2 := h.radius_pos
  nlinarith [abs_nonneg u]

/-- The thinned band is the flat strip of the tube. -/
theorem band_eq (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s) (hκ : e * κ = ρ)
    (hκr : 32 * |κ| ≤ r) (s : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    c (s, ρ * u) = π !₂[1 / 2 + offHalf (R s), κ * u, 0] := by
  have h1 := h.flat (R s) (κ * u) (h.abs_mul_le hκr hu)
  rw [hSR, ← mul_assoc, hκ] at h1
  rw [← h1]
  have h2 := h.tube_add (1 / 2 + offHalf (R s)) (κ * u) 0 (round (R s - 1 / 2))
  rw [← eq_offHalf_add] at h2
  exact h2

/-- On the arm the graph of any of the heights over the ribbon is the thinned band. -/
theorem graph_of_le (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s) (hκ : e * κ = ρ)
    (hκr : 32 * |κ| ≤ r) (σ : ℝ) {s u : ℝ} (hu : |u| ≤ 1) (hx : 1 / 4 ≤ |offHalf (R s)|) :
    j (proj (P (R s) (κ * StripSurgery.clamp u)), ribbonHeight r κ R σ (s, u)) =
      c (s, ρ * u) := by
  have h0 : (1 : ℝ) / 8 ≤ |offHalf (R s)| := by linarith
  rw [ribbonHeight_of_le h.radius_pos κ R σ h0,
    StripSurgery.clamp_of_abs_le (hu.trans (by norm_num))]
  have h1 := h.proj_add (1 / 2 + offHalf (R s)) (κ * u) (round (R s - 1 / 2))
  rw [← eq_offHalf_add] at h1
  rw [h1, h.arm _ _ _ (by simpa using hx) (by simpa using abs_offHalf_le (R s))
    (h.abs_mul_le hκr hu), level_zero, h.band_eq hSR hκ hκr s hu]

/-- In the window the graph of a height over the ribbon is a strip of the ball. -/
theorem graph_of_window (h : IsArm φ j c S e r π P A ε) (hκr : 32 * |κ| ≤ r) {σ : ℝ}
    (hσ : |σ| ≤ 1) {s u : ℝ} (hu : |u| ≤ 1) (hx : |offHalf (R s)| ≤ 5 / 16) :
    j (proj (P (R s) (κ * StripSurgery.clamp u)), ribbonHeight r κ R σ (s, u)) =
      φ (A !₂[8 * offHalf (R s), 8 * (κ * u), σ * hill (8 * offHalf (R s))]) := by
  have hcl := StripSurgery.clamp_of_abs_le (hu.trans (by norm_num) : |u| ≤ 3 / 2)
  have h1 := h.proj_add (1 / 2 + offHalf (R s)) (κ * u) (round (R s - 1 / 2))
  rw [← eq_offHalf_add] at h1
  have h2 := slabHeight_ribbonHeight h.radius_pos (by linarith [h.radius_le]) hκr hσ R (s, u)
  simp only [hcl] at h2
  rw [hcl, h1, h.window _ _ _ (by simpa using hx) (h.abs_mul_le hκr hu)]
  simp only [add_sub_cancel_left]
  rw [h2]

/-- In the window the thinned band is a strip of the ball. -/
theorem band_eq_of_window (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s)
    (hκ : e * κ = ρ) (hκr : 32 * |κ| ≤ r) {s u : ℝ} (hu : |u| ≤ 1)
    (hx : |offHalf (R s)| ≤ 5 / 16) :
    c (s, ρ * u) = φ (A !₂[8 * offHalf (R s), 8 * (κ * u), ε * hill (8 * offHalf (R s))]) := by
  rw [h.band_eq hSR hκ hκr s hu, h.adapted _ _ _ (by simpa using hx) (h.abs_mul_le hκr hu)
    (by simpa using h.radius_pos.le)]
  simp only [add_sub_cancel_left, add_zero]

/-- The graph of the height `ε hill` over the ribbon is the thinned band. -/
theorem graph (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s) (hκ : e * κ = ρ)
    (hκr : 32 * |κ| ≤ r) {s u : ℝ} (hu : |u| ≤ 1) :
    j (proj (P (R s) (κ * StripSurgery.clamp u)), ribbonHeight r κ R ε (s, u)) =
      c (s, ρ * u) := by
  rcases le_or_gt (1 / 4) |offHalf (R s)| with hx | hx
  · exact h.graph_of_le hSR hκ hκr ε hu hx
  · rw [h.graph_of_window hκr h.sign.le hu (by linarith),
      h.band_eq_of_window hSR hκ hκr hu (by linarith)]

/-- Off the ball the graph of the reversed height over the ribbon is the thinned band. -/
theorem graph_neg_of_notMem (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s)
    (hκ : e * κ = ρ) (hκr : 32 * |κ| ≤ r) {s u : ℝ} (hu : |u| ≤ 1)
    (hout : c (s, ρ * u) ∉ φ '' standardBall) :
    j (proj (P (R s) (κ * StripSurgery.clamp u)), ribbonHeight r κ R (-ε) (s, u)) =
      c (s, ρ * u) := by
  rcases le_or_gt (1 / 4) |offHalf (R s)| with hx | hx
  · exact h.graph_of_le hSR hκ hκr (-ε) hu hx
  · exfalso
    apply hout
    rw [h.band_eq_of_window hSR hκ hκr hu (by linarith)]
    refine mem_image_of_mem _ ((h.mem_standardBall _).2 (mem_standardBall_mk ?_ ?_ ?_))
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [h.abs_mul_le hκr hu, h.radius_le]
    · linarith [abs_mul_hill_le h.sign (8 * offHalf (R s))]

/-- In the ball the graph of the reversed height over the ribbon is the strip of the band with
its height reversed. -/
theorem graph_neg_of_strip (h : IsArm φ j c S e r π P A ε) (hSR : ∀ s, S (R s) = s)
    (hκ : e * κ = ρ) (hκr : 32 * |κ| ≤ r) {s u : ℝ} (hu : |u| ≤ 1) {x δ : ℝ} (hx : |x| ≤ 3)
    (hδ : |δ| ≤ 1 / 4) (hc : c (s, ρ * u) = φ (A !₂[x, δ, ε * hill x])) :
    j (proj (P (R s) (κ * StripSurgery.clamp u)), ribbonHeight r κ R (-ε) (s, u)) =
      φ (A !₂[x, δ, -(ε * hill x)]) := by
  have hmem : A !₂[x, δ, ε * hill x] ∈ standardBall :=
    (h.mem_standardBall _).2 (mem_standardBall_mk hx (by linarith)
      (by linarith [abs_mul_hill_le h.sign x]))
  rcases le_or_gt |offHalf (R s)| (5 / 16) with hx' | hx'
  · have h1 := h.band_eq_of_window hSR hκ hκr hu hx'
    rw [hc] at h1
    have hmem' : A !₂[8 * offHalf (R s), 8 * (κ * u), ε * hill (8 * offHalf (R s))] ∈
        standardBall := by
      refine (h.mem_standardBall _).2 (mem_standardBall_mk ?_ ?_ ?_)
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith [h.abs_mul_le hκr hu, h.radius_le]
      · linarith [abs_mul_hill_le h.sign (8 * offHalf (R s))]
    have h2 := h.injective (h.injOn hmem hmem' h1)
    have h3 : x = 8 * offHalf (R s) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
    have h4 : δ = 8 * (κ * u) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
    rw [h.graph_of_window hκr (by rw [abs_neg]; exact h.sign.le) hu hx', ← h3, ← h4, neg_mul]
  · have h1 := h.graph_of_le hSR hκ hκr (-ε) hu (by linarith : (1 : ℝ) / 4 ≤ |offHalf (R s)|)
    rw [h1, hc]
    have h2 : c (s, ρ * u) ∉ φ '' innerCube := by
      rw [h.band_eq hSR hκ hκr s hu]
      exact h.notMem _ _ _ (by simpa using hx') (by simpa using abs_offHalf_le (R s))
    have h3 : 1 ≤ |x| := by
      by_contra hcon
      apply h2
      rw [hc]
      exact mem_image_of_mem _ ((h.mem_innerCube _).2 (mem_innerCube_mk
        (by linarith [not_le.1 hcon]) (by linarith) (by linarith [abs_mul_hill_le h.sign x])))
    rw [hill_of_one_le h3, mul_zero, neg_zero]

end IsArm

/-! ### The two arms of a cross model -/

/-- The quarter turn of `ℝ³` about the third axis preserves the cubes centred at the origin. -/
theorem quarterTurn_mem_cube_iff (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (∀ k, |quarterTurn q k| ≤ a) ↔ ∀ k, |q k| ≤ a := by
  rw [quarterTurn_apply]
  constructor
  · intro h k
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg] at h0 h1
    fin_cases k
    · exact h1
    · exact h0
    · simpa using h2
  · intro h k
    fin_cases k
    · simpa using h 1
    · simpa using h 0
    · simpa using h 2

section Arms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {S₁ S₂ : ℝ → ℝ} {e₁ e₂ r : ℝ}
  {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M} {j : Surface.puncturedTorus × ℝ → M}

/-- The arm of a cross model along the upper band. -/
theorem IsCrossModel.isArm₁ (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (hφ : IsOrientedBall o φ) (he₁ : |e₁| = 1) :
    IsArm φ j (b i₁) S₁ (32 * e₁) r π₁ (fun x w => (x, 1 / 2 + w)) id 1 where
  radius_pos := hj.tube₁.radius_pos
  radius_le := by
    have h1 := hj.tube₁.radius_le
    rw [abs_mul, he₁, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h1
    linarith
  sign := abs_one
  flat := hj.tube₁.flat
  tube_add := hj.tube₁.apply_add_intCast
  adapted x w z hx hw hz := by
    rw [hj.tube₁.adapted x w z hx hw hz]
    simp [alongFirst]
  notMem := hj.tube₁.notMem_innerCube
  arm x w t h1 h2 hw := by
    have h3 := hj.arm₁ x (1 / 2 + w) t h1 h2 (by simpa using hw)
    simpa using h3
  window x w t hx hw := by
    have h3 := hj.window x (1 / 2 + w) t (Or.inl ⟨hx, by simpa using hw⟩)
    simpa [slabPoint] using h3
  proj_add x w k := proj_eq_proj_of_sub_mem_lattice
    (mem_lattice_of_eq_intCast (m := k) (n := 0) (by simp) (by simp))
  injective := Function.injective_id
  mem_innerCube _ := Iff.rfl
  mem_standardBall _ := Iff.rfl
  injOn := hφ.2.2

/-- The arm of a cross model along the lower band. -/
theorem IsCrossModel.isArm₂ (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j)
    (hφ : IsOrientedBall o φ) (he₂ : |e₂| = 1) :
    IsArm φ j (b i₂) S₂ (-(32 * e₂)) r π₂ (fun y w => (1 / 2 - w, y)) quarterTurn (-1) where
  radius_pos := hj.tube₂.radius_pos
  radius_le := by
    have h1 := hj.tube₂.radius_le
    rw [abs_neg, abs_mul, he₂, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at h1
    linarith
  sign := by simp
  flat := hj.tube₂.flat
  tube_add := hj.tube₂.apply_add_intCast
  adapted x w z hx hw hz := by
    rw [hj.tube₂.adapted x w z hx hw hz]
    simp [alongSecond, quarterTurn_apply]
  notMem := hj.tube₂.notMem_innerCube
  arm x w t h1 h2 hw := by
    have h3 := hj.arm₂ (1 / 2 - w) x t (by simpa using hw) h1 h2
    simpa using h3
  window x w t hx hw := by
    have h3 := hj.window (1 / 2 - w) x t (Or.inr ⟨by simpa using hw, hx⟩)
    rw [h3]
    have h4 : 8 * (1 / 2 - w - 1 / 2) = -(8 * w) := by ring
    simp only [slabPoint, quarterTurn_apply, h4, slabHeight_neg]
    rw [slabHeight_comm]
    simp
  proj_add x w k := proj_eq_proj_of_sub_mem_lattice
    (mem_lattice_of_eq_intCast (m := 0) (n := k) (by simp) (by simp))
  injective := quarterTurn.injective
  mem_innerCube q := quarterTurn_mem_cube_iff _ q
  mem_standardBall q := quarterTurn_mem_cube_iff _ q
  injOn := hφ.2.2


end Arms

/-! ### The flat ribbons -/

/-- A function of the line which shifts by `m` when the variable grows by `1` shifts by `k m`
when the variable grows by the integer `k`. -/
theorem apply_add_intCast_of_shift {f : ℝ → ℝ} {m : ℝ} (hf : ∀ x, f (x + 1) = f x + m) (x : ℝ)
    (k : ℤ) : f (x + k) = f x + k * m := by
  have hp : Function.Periodic (fun x => f x - m * x) 1 := fun x => by
    simp only
    rw [hf]
    ring
  have h1 := (hp.int_mul k) x
  simp only [mul_one] at h1
  have h2 : m * (x + k) = m * x + k * m := by ring
  linarith

/-- A point of the plane whose second coordinate is at distance less than `1/2` from `1/2` is
not a lattice point. -/
theorem notMem_lattice_of_abs_snd {q : ℝ × ℝ} (h : |q.2 - 1 / 2| < 1 / 2) : q ∉ lattice := by
  intro hq
  obtain ⟨m, n, -, hn⟩ := exists_eq_intCast_of_mem_lattice (a := q.1) (b := q.2) hq
  rw [hn] at h
  have h1 := abs_lt.1 h
  have h2 : (0 : ℝ) < n := by linarith [h1.1]
  have h3 : (n : ℝ) < 1 := by linarith [h1.2]
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- A point of the plane whose first coordinate is at distance less than `1/2` from `1/2` is
not a lattice point. -/
theorem notMem_lattice_of_abs_fst {q : ℝ × ℝ} (h : |q.1 - 1 / 2| < 1 / 2) : q ∉ lattice := by
  intro hq
  obtain ⟨m, n, hm, -⟩ := exists_eq_intCast_of_mem_lattice (a := q.1) (b := q.2) hq
  rw [hm] at h
  have h1 := abs_lt.1 h
  have h2 : (0 : ℝ) < m := by linarith [h1.1]
  have h3 : (m : ℝ) < 1 := by linarith [h1.2]
  have h4 : 0 < m := by exact_mod_cast h2
  have h5 : m < 1 := by exact_mod_cast h3
  omega

/-- The band of the plane along the line `y = 1/2`, reparametrised by `R`, of half-width
`|κ|`. -/
def armBand (κ : ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R p.1, 1 / 2 + κ * StripSurgery.clamp p.2)

/-- The band along the line `y = 1/2` avoids the lattice. -/
theorem armBand_notMem_lattice {κ : ℝ} (hκ : |κ| < 1 / 4) (R : ℝ → ℝ) (p : ℝ × ℝ) :
    armBand κ R p ∉ lattice := by
  refine notMem_lattice_of_abs_snd ?_
  have h1 := StripSurgery.abs_clamp_le p.2
  simp only [armBand, add_sub_cancel_left, abs_mul]
  nlinarith [abs_nonneg κ, abs_nonneg (StripSurgery.clamp p.2)]

/-- The clamp has derivative `1` on `[-1, 1]`. -/
theorem hasDerivAt_clamp {t : ℝ} (ht : |t| ≤ 1) : HasDerivAt StripSurgery.clamp 1 t := by
  have h1 : (fun u : ℝ => u) =ᶠ[nhds t] StripSurgery.clamp := by
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    filter_upwards [Metric.ball_mem_nhds t hpos] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    refine (StripSurgery.clamp_of_abs_le ?_).symm
    have := abs_add_le (u - t) t
    rw [sub_add_cancel] at this
    linarith
  exact (hasDerivAt_id t).congr_of_eventuallyEq h1.symm

section Ribbon

variable {κ : ℝ} {S R : ℝ → ℝ} {m : ℤ}

/-- The band along the line `y = 1/2` is a band of the plane modulo the lattice. -/
theorem isBandFamilyMod_armBand (hκ0 : κ ≠ 0) (hκ : |κ| < 1 / 4) (hR : ContDiff ℝ ∞ R)
    (hSR : ∀ s, S (R s) = s) (hS : ∀ x, S (x + 1) = S x + m) (hRs : ∀ s, R (s + 1) = R s + m)
    (hdR : ∀ s, deriv R s ≠ 0) : IsBandFamilyMod lattice fun _ : Fin 1 => armBand κ R := by
  refine ⟨fun _ => ?_, fun _ s t => ?_, fun _ s t ht => ?_, fun _ _ s t s' t' ht ht' h => ?_⟩
  · exact (hR.comp contDiff_fst).prodMk (contDiff_const.add
      (contDiff_const.mul (StripSurgery.contDiff_clamp.comp contDiff_snd)))
  · have h1 : armBand κ R (s + 1, t) - armBand κ R (s, t) = ((m : ℝ), (0 : ℝ)) := by
      simp [armBand, hRs]
    rw [h1]
    exact mem_lattice_of_eq_intCast (m := m) (n := 0) rfl (by simp)
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => R p.1) (deriv R s • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (s, t) :=
      ((hR.differentiable (by simp) s).hasDerivAt).comp_hasFDerivAt (s, t) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 / 2 + κ * StripSurgery.clamp p.2)
        ((κ * 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      HasDerivAt.comp_hasFDerivAt (s, t) (h₂ := fun u => 1 / 2 + κ * StripSurgery.clamp u)
        (f := Prod.snd) (((hasDerivAt_clamp ht).const_mul κ).const_add (1 / 2)) hasFDerivAt_snd
    have h3 : HasFDerivAt (armBand κ R) ((deriv R s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((κ * 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := h1.prodMk h2
    rw [h3.fderiv]
    intro v v' hv
    have hv1 := congrArg Prod.fst hv
    have hv2 := congrArg Prod.snd hv
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at hv1 hv2
    exact Prod.ext (mul_left_cancel₀ (hdR s) hv1) (mul_left_cancel₀ hκ0 hv2)
  · obtain ⟨a, b, ha, hb⟩ := exists_eq_intCast_of_mem_lattice (a := R s - R s')
      (b := 1 / 2 + κ * StripSurgery.clamp t - (1 / 2 + κ * StripSurgery.clamp t')) h
    rw [StripSurgery.clamp_of_abs_le (ht.trans (by norm_num)),
      StripSurgery.clamp_of_abs_le (ht'.trans (by norm_num))] at hb
    have hb' : κ * (t - t') = b := by linarith
    have hb0 : b = 0 := by
      have h1 : |(b : ℝ)| < 1 := by
        rw [← hb', abs_mul]
        have h2 : |t - t'| ≤ 2 := by
          have := abs_sub t t'
          linarith
        nlinarith [abs_nonneg κ, abs_nonneg (t - t')]
      have h2 : |b| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h2
    rw [hb0, Int.cast_zero] at hb'
    have htt : t = t' := by
      have := (mul_eq_zero.1 hb').resolve_left hκ0
      linarith
    refine ⟨Subsingleton.elim _ _, htt, -a * m, ?_⟩
    have h1 : R s' = R s + ((-a : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 := apply_add_intCast_of_shift hS (R s) (-a)
    rw [← h1, hSR, hSR] at h2
    rw [h2]
    push_cast
    ring

/-- The centre line of the band along the line `y = 1/2` is the lift of a simple closed curve
of the punctured torus. -/
theorem isPLoop_armCore (hR : ContDiff ℝ ∞ R) (hSR : ∀ s, S (R s) = s)
    (hS : ∀ x, S (x + 1) = S x + m) (hRs : ∀ s, R (s + 1) = R s + m)
    (hdR : ∀ s, deriv R s ≠ 0) : IsPLoop (fun s => (R s, (1 : ℝ) / 2)) (m, 0) := by
  refine ⟨hR.prodMk contDiff_const, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' h => ?_⟩
  · simp [hRs]
  · have hd : HasDerivAt (fun s => (R s, (1 : ℝ) / 2)) (deriv R s, 0) s :=
      (hR.differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s _)
    rw [hd.deriv]
    intro h0
    exact hdR s (congrArg Prod.fst h0)
  · exact notMem_lattice_of_abs_snd (by norm_num)
  · obtain ⟨a, b, ha, -⟩ := exists_eq_intCast_of_mem_lattice (a := R s - R s')
      (b := (1 : ℝ) / 2 - 1 / 2) h
    refine ⟨-a * m, ?_⟩
    have h1 : R s' = R s + ((-a : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 := apply_add_intCast_of_shift hS (R s) (-a)
    rw [← h1, hSR, hSR] at h2
    rw [h2]
    push_cast
    ring

/-- The centre line of the band along the line `x = 1/2` is the lift of a simple closed curve
of the punctured torus. -/
theorem isPLoop_armCore_swap (hR : ContDiff ℝ ∞ R) (hSR : ∀ s, S (R s) = s)
    (hS : ∀ x, S (x + 1) = S x + m) (hRs : ∀ s, R (s + 1) = R s + m)
    (hdR : ∀ s, deriv R s ≠ 0) : IsPLoop (fun s => ((1 : ℝ) / 2, R s)) (0, m) := by
  refine ⟨contDiff_const.prodMk hR, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' h => ?_⟩
  · simp [hRs]
  · have hd : HasDerivAt (fun s => ((1 : ℝ) / 2, R s)) (0, deriv R s) s :=
      (hasDerivAt_const s _).prodMk (hR.differentiable (by simp) s).hasDerivAt
    rw [hd.deriv]
    intro h0
    exact hdR s (congrArg Prod.snd h0)
  · exact notMem_lattice_of_abs_fst (by norm_num)
  · obtain ⟨a, b, -, hb⟩ := exists_eq_intCast_of_mem_lattice (a := (1 : ℝ) / 2 - 1 / 2)
      (b := R s - R s') h
    refine ⟨-b * m, ?_⟩
    have h1 : R s' = R s + ((-b : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2 := apply_add_intCast_of_shift hS (R s) (-b)
    rw [← h1, hSR, hSR] at h2
    rw [h2]
    push_cast
    ring

/-- Exchanging the two coordinates of the plane carries bands modulo the lattice to bands modulo
the lattice. -/
theorem isBandFamilyMod_swap {n : ℕ} {B : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hB : IsBandFamilyMod lattice B) : IsBandFamilyMod lattice fun i p => (B i p).swap := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hsw : ∀ v : ℝ × ℝ, v ∈ lattice → v.swap ∈ lattice := by
    rintro v ⟨⟨a, b⟩, rfl⟩
    exact ⟨(b, a), rfl⟩
  have hsub : ∀ v w : ℝ × ℝ, v.swap - w.swap = (v - w).swap := fun v w => rfl
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i k s t s' t' ht ht' h => ?_⟩
  · exact (contDiff_snd.comp (h1 i)).prodMk (contDiff_fst.comp (h1 i))
  · rw [hsub]
    exact hsw _ (h2 i s t)
  · have hd : HasFDerivAt (fun p => (B i p).swap)
        ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (fderiv ℝ (B i) (s, t)))
        (s, t) :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.comp (s, t)
        ((h1 i).differentiable (by simp) (s, t)).hasFDerivAt
    rw [hd.fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective.comp (h3 i s t ht)
  · rw [hsub] at h
    have h5 := hsw _ h
    rw [Prod.swap_swap] at h5
    exact h4 i k s t s' t' ht ht' h5

/-- The ribbon of the punctured torus along the curve `y = 1/2` is flat of slope `(1, 0)`. -/
theorem isFlatRibbon_armBand (hκ0 : κ ≠ 0) (hκ : |κ| < 1 / 4) (hm : |m| = 1)
    (hR : ContDiff ℝ ∞ R) (hSR : ∀ s, S (R s) = s) (hS : ∀ x, S (x + 1) = S x + m)
    (hRs : ∀ s, R (s + 1) = R s + m) (hdR : ∀ s, deriv R s ≠ 0) :
    IsFlatRibbon (fun p => proj (armBand κ R p)) (1, 0) := by
  refine ⟨isBandFamily_proj_comp (isBandFamilyMod_armBand hκ0 hκ hR hSR hS hRs hdR)
    fun _ p => armBand_notMem_lattice hκ R p, fun s => (R s, 1 / 2), (m, 0), ?_,
    isPLoop_armCore hR hSR hS hRs hdR, congrArg range (funext fun s => ?_)⟩
  · rcases (abs_eq (zero_le_one' ℤ)).1 hm with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; simp)
  · have h0 : StripSurgery.clamp 0 = 0 := StripSurgery.clamp_of_abs_le (by norm_num)
    simp [armBand, h0]

/-- The ribbon of the punctured torus along the curve `x = 1/2` is flat of slope `(0, 1)`. -/
theorem isFlatRibbon_armBand_swap (hκ0 : κ ≠ 0) (hκ : |κ| < 1 / 4) (hm : |m| = 1)
    (hR : ContDiff ℝ ∞ R) (hSR : ∀ s, S (R s) = s) (hS : ∀ x, S (x + 1) = S x + m)
    (hRs : ∀ s, R (s + 1) = R s + m) (hdR : ∀ s, deriv R s ≠ 0) :
    IsFlatRibbon (fun p : ℝ × ℝ => proj (1 / 2 - κ * StripSurgery.clamp p.2, R p.1)) (0, 1) := by
  have he : (fun p : ℝ × ℝ => proj (1 / 2 - κ * StripSurgery.clamp p.2, R p.1)) =
      fun p => proj (armBand (-κ) R p).swap := by
    funext p
    simp [armBand, sub_eq_add_neg]
  rw [he]
  have hκ' : |-κ| < 1 / 4 := by rwa [abs_neg]
  refine ⟨isBandFamily_proj_comp
    (isBandFamilyMod_swap (isBandFamilyMod_armBand (neg_ne_zero.2 hκ0) hκ' hR hSR hS hRs hdR))
    fun _ p => ?_,
    fun s => (1 / 2, R s), (0, m), ?_, isPLoop_armCore_swap hR hSR hS hRs hdR,
    congrArg range (funext fun s => ?_)⟩
  · refine notMem_lattice_of_abs_fst ?_
    have h1 := StripSurgery.abs_clamp_le p.2
    simp only [armBand, Prod.swap_prod_mk, add_sub_cancel_left, abs_mul, abs_neg]
    nlinarith [abs_nonneg κ, abs_nonneg (StripSurgery.clamp p.2)]
  · rcases (abs_eq (zero_le_one' ℤ)).1 hm with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; simp)
  · have h0 : StripSurgery.clamp 0 = 0 := StripSurgery.clamp_of_abs_le (by norm_num)
    simp [armBand, h0]


end Ribbon

/-! ### The upper ribbon is above the lower ribbon -/

/-- The inverse of the height of the slab is even in the first coordinate of the plane. -/
theorem slabInv_neg (r X Y z : ℝ) : slabInv r (-X) Y z = slabInv r X Y z := by
  unfold slabInv
  rw [show slabHeight r (-X) Y = slabHeight r X Y from funext fun t => slabHeight_neg r X Y t]

/-- Where the ribbon along `y = 1/2` meets the ribbon along `x = 1/2`, the height `hill` over
the first is above the height `-hill` over the second, and the height `-hill` over the first is
below the height `hill` over the second. -/
theorem ribbonHeight_lt_ribbonHeight {r κ₁ κ₂ : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hκ₁ : 32 * |κ₁| ≤ r) (hκ₂ : 32 * |κ₂| ≤ r) (R₁ R₂ : ℝ → ℝ) {p q : ℝ × ℝ} (hp : |p.2| ≤ 1)
    (hq : |q.2| ≤ 1)
    (h : proj (armBand κ₁ R₁ p) = proj (1 / 2 - κ₂ * StripSurgery.clamp q.2, R₂ q.1)) :
    ribbonHeight r κ₂ R₂ (-1) q < ribbonHeight r κ₁ R₁ 1 p ∧
      ribbonHeight r κ₁ R₁ (-1) p < ribbonHeight r κ₂ R₂ 1 q := by
  obtain ⟨s, u⟩ := p
  obtain ⟨s', u'⟩ := q
  simp only at hp hq h
  have hcu := StripSurgery.clamp_of_abs_le (hp.trans (by norm_num) : |u| ≤ 3 / 2)
  have hcu' := StripSurgery.clamp_of_abs_le (hq.trans (by norm_num) : |u'| ≤ 3 / 2)
  have hκu : |κ₁ * u| ≤ r / 32 := by
    rw [abs_mul]
    nlinarith [abs_nonneg κ₁, abs_nonneg u]
  have hκu' : |κ₂ * u'| ≤ r / 32 := by
    rw [abs_mul]
    nlinarith [abs_nonneg κ₂, abs_nonneg u']
  have hoff₁ : armBand κ₁ R₁ (s, u) ∉ lattice :=
    armBand_notMem_lattice (by linarith [abs_nonneg κ₁]) R₁ _
  have hoff₂ : ((1 / 2 - κ₂ * StripSurgery.clamp u', R₂ s') : ℝ × ℝ) ∉ lattice := by
    refine notMem_lattice_of_abs_fst ?_
    rw [hcu']
    have : (1 : ℝ) / 2 - κ₂ * u' - 1 / 2 = -(κ₂ * u') := by ring
    rw [this, abs_neg]
    linarith
  have hl := (proj_eq_proj_iff hoff₁ hoff₂).1 h
  simp only [armBand, hcu, hcu'] at hl
  obtain ⟨a, b, ha, hb⟩ := exists_eq_intCast_of_mem_lattice (a := R₁ s - (1 / 2 - κ₂ * u'))
    (b := 1 / 2 + κ₁ * u - R₂ s') hl
  have hx₁ : offHalf (R₁ s) = -(κ₂ * u') := by
    have h1 : R₁ s = 1 / 2 + -(κ₂ * u') + a := by linarith
    rw [h1]
    exact offHalf_eq a (by ring) (by rw [abs_neg]; linarith)
  have hx₂ : offHalf (R₂ s') = κ₁ * u := by
    have h1 : R₂ s' = 1 / 2 + κ₁ * u + ((-b : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [h1]
    exact offHalf_eq (-b) (by ring) (by linarith)
  have hga : ∀ σ, ribbonHeight r κ₁ R₁ σ (s, u) =
      slabInv r (8 * (κ₂ * u')) (8 * (κ₁ * u)) (σ * hill (8 * (κ₂ * u'))) := by
    intro σ
    unfold ribbonHeight
    simp only [hx₁, hcu]
    rw [show 8 * -(κ₂ * u') = -(8 * (κ₂ * u')) by ring, slabInv_neg, hill_neg]
  have hgb : ∀ σ, ribbonHeight r κ₂ R₂ σ (s', u') =
      slabInv r (8 * (κ₂ * u')) (8 * (κ₁ * u)) (σ * hill (8 * (κ₁ * u))) := by
    intro σ
    unfold ribbonHeight
    simp only [hx₂, hcu']
    exact slabInv_comm r _ _ _
  rw [hga, hga, hgb, hgb]
  have hXs : |8 * (κ₂ * u')| ≤ r / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hYs : |8 * (κ₁ * u)| ≤ r / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hXpos : 0 < hill (8 * (κ₂ * u')) := hill_pos_iff.2 (by linarith)
  have hYpos : 0 < hill (8 * (κ₁ * u)) := hill_pos_iff.2 (by linarith)
  have d1 : ∀ σ : ℝ, |σ| ≤ 1 → |σ * hill (8 * (κ₂ * u'))| <
      r + hill (8 * (κ₂ * u')) * hill (8 * (κ₁ * u)) := fun σ hσ =>
    abs_mul_hill_lt hr (by linarith) hσ hYs
  have d2 : ∀ σ : ℝ, |σ| ≤ 1 → |σ * hill (8 * (κ₁ * u))| <
      r + hill (8 * (κ₂ * u')) * hill (8 * (κ₁ * u)) := fun σ hσ => by
    have := abs_mul_hill_lt hr (by linarith) (X := 8 * (κ₁ * u)) hσ hXs
    rwa [mul_comm (hill (8 * (κ₁ * u)))] at this
  constructor
  · exact slabInv_lt_slabInv hr (d2 (-1) (by simp)) (d1 1 (by simp)) (by linarith)
  · exact slabInv_lt_slabInv hr (d1 (-1) (by simp)) (d2 1 (by simp)) (by linarith)

/-! ### The bands of a crossing as graphs over flat ribbons -/

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The bands of a crossing as graphs over flat ribbons.**  In a cross model of the crossing
of the bands `b i₁`, `b i₂`, for every `0 < ρ ≤ r` the two bands, thinned by `ρ`, are graphs
over flat ribbons of the punctured torus of slopes `(1, 0)` and `(0, 1)`, the first above the
second where the ribbons meet; and the graphs with the heights exchanged are the two bands with
the crossing changed: they are the thinned bands off the ball, and in the ball the two strips of
the crossing with their heights reversed. -/
theorem IsCrossModel.exists_ribbons {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {S₁ S₂ : ℝ → ℝ}
    {r : ℝ} {π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M} {j : Surface.puncturedTorus × ℝ → M}
    (hj : IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∃ (τa τb : ℝ × ℝ → Surface.puncturedTorus) (ga gb ga' gb' : ℝ × ℝ → ℝ),
      IsFlatRibbon τa (1, 0) ∧ IsFlatRibbon τb (0, 1) ∧
      ContDiff ℝ ∞ ga ∧ ContDiff ℝ ∞ gb ∧ ContDiff ℝ ∞ ga' ∧ ContDiff ℝ ∞ gb' ∧
      (∀ s u, ga (s + 1, u) = ga (s, u)) ∧ (∀ s u, gb (s + 1, u) = gb (s, u)) ∧
      (∀ s u, ga' (s + 1, u) = ga' (s, u)) ∧ (∀ s u, gb' (s + 1, u) = gb' (s, u)) ∧
      (∀ s u, |u| ≤ 1 → j (τa (s, u), ga (s, u)) = b i₁ (s, ρ * u)) ∧
      (∀ s u, |u| ≤ 1 → j (τb (s, u), gb (s, u)) = b i₂ (s, ρ * u)) ∧
      (∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τa p = τb q → gb q < ga p) ∧
      (∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τa p = τb q → ga' p < gb' q) ∧
      (∀ s u, |u| ≤ 1 → b i₁ (s, ρ * u) ∉ φ '' standardBall →
        j (τa (s, u), ga' (s, u)) = b i₁ (s, ρ * u)) ∧
      (∀ s u, |u| ≤ 1 → b i₂ (s, ρ * u) ∉ φ '' standardBall →
        j (τb (s, u), gb' (s, u)) = b i₂ (s, ρ * u)) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ (k : ℤ) (u : ℝ), |u| ≤ 1 → ρ * u = e₁ * v →
        j (τa (t₁ + c₁ * x + k, u), ga' (t₁ + c₁ * x + k, u)) = φ (overStripBar (x, v))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ (k : ℤ) (u : ℝ), |u| ≤ 1 → ρ * u = e₂ * v →
        j (τb (t₂ + c₂ * y + k, u), gb' (t₂ + c₂ * y + k, u)) = φ (underStripBar (y, v))) := by
  have ha₁ := hj.isArm₁ h.ball h.sign₁
  have ha₂ := hj.isArm₂ h.ball h.sign₂
  have hr := ha₁.radius_pos
  have hr' := ha₁.radius_le
  obtain ⟨m₁, hm₁, hS₁⟩ := hj.tube₁.shift
  obtain ⟨m₂, hm₂, hS₂⟩ := hj.tube₂.shift
  obtain ⟨R₁, hR₁, hSR₁, -, hRs₁, hdR₁⟩ :=
    exists_inverse_of_shift hj.tube₁.contDiff hj.tube₁.deriv_ne hm₁ hS₁
  obtain ⟨R₂, hR₂, hSR₂, -, hRs₂, hdR₂⟩ :=
    exists_inverse_of_shift hj.tube₂.contDiff hj.tube₂.deriv_ne hm₂ hS₂
  have hee₁ : e₁ * e₁ = 1 := by rw [← abs_mul_abs_self, h.sign₁, one_mul]
  have hee₂ : e₂ * e₂ = 1 := by rw [← abs_mul_abs_self, h.sign₂, one_mul]
  have hκ₁ : 32 * e₁ * (ρ * e₁ / 32) = ρ := by
    have : 32 * e₁ * (ρ * e₁ / 32) = ρ * (e₁ * e₁) := by ring
    rw [this, hee₁, mul_one]
  have hκ₂ : -(32 * e₂) * -(ρ * e₂ / 32) = ρ := by
    have : -(32 * e₂) * -(ρ * e₂ / 32) = ρ * (e₂ * e₂) := by ring
    rw [this, hee₂, mul_one]
  have hκr₁ : 32 * |ρ * e₁ / 32| ≤ r := by
    rw [abs_div, abs_mul, h.sign₁, abs_of_pos hρ, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hκr₂ : 32 * |-(ρ * e₂ / 32)| ≤ r := by
    rw [abs_neg, abs_div, abs_mul, h.sign₂, abs_of_pos hρ,
      abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hκ0₁ : ρ * e₁ / 32 ≠ 0 := by
    have : e₁ ≠ 0 := fun h0 => by rw [h0] at hee₁; norm_num at hee₁
    positivity
  have hκ0₂ : -(ρ * e₂ / 32) ≠ 0 := by
    have : e₂ ≠ 0 := fun h0 => by rw [h0] at hee₂; norm_num at hee₂
    exact neg_ne_zero.2 (by positivity)
  have hκs₁ : |ρ * e₁ / 32| < 1 / 4 := by linarith [abs_nonneg (ρ * e₁ / 32)]
  have hκs₂ : |-(ρ * e₂ / 32)| < 1 / 4 := by linarith [abs_nonneg (-(ρ * e₂ / 32))]
  have hσ : |(1 : ℝ)| ≤ 1 := by simp
  have hσ' : |(-1 : ℝ)| ≤ 1 := by simp
  refine ⟨fun p => proj (armBand (ρ * e₁ / 32) R₁ p),
    fun p => proj (1 / 2 - -(ρ * e₂ / 32) * StripSurgery.clamp p.2, R₂ p.1),
    ribbonHeight r (ρ * e₁ / 32) R₁ 1, ribbonHeight r (-(ρ * e₂ / 32)) R₂ (-1),
    ribbonHeight r (ρ * e₁ / 32) R₁ (-1), ribbonHeight r (-(ρ * e₂ / 32)) R₂ 1,
    isFlatRibbon_armBand hκ0₁ hκs₁ hm₁ hR₁ hSR₁ hS₁ hRs₁ hdR₁,
    isFlatRibbon_armBand_swap hκ0₂ hκs₂ hm₂ hR₂ hSR₂ hS₂ hRs₂ hdR₂,
    contDiff_ribbonHeight hr (by linarith) hκr₁ hσ hR₁,
    contDiff_ribbonHeight hr (by linarith) hκr₂ hσ' hR₂,
    contDiff_ribbonHeight hr (by linarith) hκr₁ hσ' hR₁,
    contDiff_ribbonHeight hr (by linarith) hκr₂ hσ hR₂,
    ribbonHeight_add_one hRs₁, ribbonHeight_add_one hRs₂, ribbonHeight_add_one hRs₁,
    ribbonHeight_add_one hRs₂, fun s u hu => ha₁.graph hSR₁ hκ₁ hκr₁ hu,
    fun s u hu => ha₂.graph hSR₂ hκ₂ hκr₂ hu,
    fun p q hp hq hpq => (ribbonHeight_lt_ribbonHeight hr hr' hκr₁ hκr₂ R₁ R₂ hp hq hpq).1,
    fun p q hp hq hpq => (ribbonHeight_lt_ribbonHeight hr hr' hκr₁ hκr₂ R₁ R₂ hp hq hpq).2,
    fun s u hu hout => ha₁.graph_neg_of_notMem hSR₁ hκ₁ hκr₁ hu hout, fun s u hu hout => ?_,
    fun x hx v hv k u hu huv => ?_, fun y hy v hv k u hu huv => ?_⟩
  · have h1 := ha₂.graph_neg_of_notMem hSR₂ hκ₂ hκr₂ hu hout
    rwa [neg_neg] at h1
  · have hc : b i₁ (t₁ + c₁ * x + k, ρ * u) = φ (id !₂[x, v / 4, 1 * hill x]) := by
      rw [h.bands.apply_add_int, huv, h.upper x hx v hv, overStrip, one_mul]
      rfl
    have h1 := ha₁.graph_neg_of_strip hSR₁ hκ₁ hκr₁ hu (abs_le.2 ⟨hx.1, hx.2⟩)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_le.2 ⟨hv.1, hv.2⟩]) hc
    refine h1.trans ?_
    rw [overStripBar, one_mul]
    rfl
  · have hc : b i₂ (t₂ + c₂ * y + k, ρ * u) = φ (quarterTurn !₂[y, -(v / 4), -1 * hill y]) := by
      rw [h.bands.apply_add_int, huv, h.lower y hy v hv, underStrip]
      simp [quarterTurn_apply]
    have h1 := ha₂.graph_neg_of_strip hSR₂ hκ₂ hκr₂ hu (abs_le.2 ⟨hy.1, hy.2⟩)
      (by rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [abs_le.2 ⟨hv.1, hv.2⟩]) hc
    rw [neg_neg] at h1
    refine h1.trans ?_
    rw [underStripBar]
    simp [quarterTurn_apply]

end Crossing

end Skein.KCF
