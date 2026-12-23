/-
A solid cylinder outside a collar of the unit circle: its discs leave the closed unit ball
through the collar, pass around it and close above a given height.
-/
import Canon.Lemmas.Skein.CylinderLinking
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# The solid cylinder outside a collar

Let `ε` be a collar of the boundary circle of the closed unit disc, seen in the plane: a map of
`Circle × [0, 1]` into the closed unit ball of a normed space `F` which carries the circle at
level `0` to the unit sphere.  The circle at level `1` of the collar bounds a disc inside, but
a set lying over the closed unit ball may have points above that disc.  On the other side there
is room: in `F × ℝ`, the circle at level `1` and height `t` is pushed along the collar to the
unit sphere, then radially outwards to the sphere of radius `3 - t`, lifted to the height
`H + 1 - t`, and closed by a horizontal disc.  For `t ∈ [-1, 1]` these discs are disjoint and
fill a solid cylinder whose side is the band of height `[-1, 1]` over the circle at level `1`
of the collar, and which meets the cylinder over the closed unit ball below the height `H` only
in the thickened collar.

## Main definitions

* `Skein.outerCylinder ε H`: the map of `ℂ × ℝ` into `F × ℝ` made of these discs.

## Main results

* `Skein.continuousOn_outerCylinder`, `Skein.injOn_outerCylinder`: it is continuous and
  injective on the solid cylinder `D × [-1, 1]` when `ε` is continuous and injective on
  `Circle × [0, 1]`, takes values in the closed unit ball and maps the circle at level `0` to
  the unit sphere.
* `Skein.outerCylinder_of_norm_eq_one`: on the side it is the circle at level `1` of the collar.
* `Skein.outerCylinder_mem_or`: its points are points of the collar, or lie outside the closed
  unit ball, or at the height `H` at least.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The number `x` cut off to the interval `[0, 1]` is `1` when `1 ≤ x`. -/
private theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : max 0 (min 1 x) = 1 := by
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- The number `x` cut off to the interval `[0, 1]` is `x` when `0 ≤ x ≤ 1`. -/
private theorem clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right h1, max_eq_right h0]

/-- The number `x` cut off to the interval `[0, 1]` is `0` when `x ≤ 0`. -/
private theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : max 0 (min 1 x) = 0 := by
  rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- The smallest of three numbers that are at least `t`, one of which is `t`, is `t`. -/
private theorem min_min_eq {a b c t : ℝ} (ha : t ≤ a) (hb : t ≤ b) (hc : t ≤ c)
    (h : a = t ∨ b = t ∨ c = t) : min a (min b c) = t := by
  refine le_antisymm ?_ (le_min ha (le_min hb hc))
  rcases h with h | h | h
  · exact (min_le_left _ _).trans h.le
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans h.le
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans h.le

/-- Two complex numbers with the same norm and, unless they vanish, the same direction are
equal. -/
private theorem eq_of_norm_eq_of_dir_eq {z z' : ℂ} (hn : ‖z‖ = ‖z'‖)
    (hd : z ≠ 0 → Jordan.dir z = Jordan.dir z') : z = z' := by
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero] at hn
    exact (norm_eq_zero.1 hn.symm).symm
  · have hz' : z' ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hn]
      exact norm_ne_zero_iff.2 hz
    rw [← Jordan.norm_mul_dir hz, ← Jordan.norm_mul_dir hz', hn, hd hz]

/-- The factor by which `Skein.outerCylinder` scales the point of the collar over `(z, t)`: it
is `1` for `3/4 ≤ ‖z‖`, grows to `3 - t` as `‖z‖` decreases to `1/2`, stays there down to
`‖z‖ = 1/4`, and then decreases to `0`. -/
def outerScale (p : ℂ × ℝ) : ℝ :=
  min 1 (4 * ‖p.1‖) * (1 + (2 - p.2) * max 0 (min 1 (3 - 4 * ‖p.1‖)))

/-- The level of the collar used by `Skein.outerCylinder` over `(z, t)`: it is `4 ‖z‖ - 3` for
`3/4 ≤ ‖z‖`, and `0` for smaller `‖z‖`. -/
def outerLevel (p : ℂ × ℝ) : ℝ :=
  max 0 (4 * ‖p.1‖ - 3)

/-- The height of the point of `Skein.outerCylinder` over `(z, t)`: it is `t` for `1/2 ≤ ‖z‖`,
grows to `H + 1 - t` as `‖z‖` decreases to `1/4`, and stays there. -/
def outerHeight (H : ℝ) (p : ℂ × ℝ) : ℝ :=
  p.2 + (H + 1 - 2 * p.2) * max 0 (min 1 (2 - 4 * ‖p.1‖))

/-- The solid cylinder outside a collar.  Let `ε` map the cylinder `Circle × [0, 1]` into the
closed unit ball of `F`, the circle at level `0` going to the unit sphere, as a collar of the
boundary of the closed unit disc does.  The disc of radius `1` at the height `t` of `ℂ × ℝ` is
mapped to `F × ℝ` as follows, the point `z` having the direction `u`: for `3/4 ≤ ‖z‖ ≤ 1` to the
point `ε (u, 4 ‖z‖ - 3)` at the height `t`; for `1/2 ≤ ‖z‖ ≤ 3/4` to the multiples of
`ε (u, 0)` by the factors from `1` to `3 - t`, at the height `t`; for `1/4 ≤ ‖z‖ ≤ 1/2` to
`(3 - t) ε (u, 0)` at the heights from `t` to `H + 1 - t`; and for `‖z‖ ≤ 1/4` to the multiples
of `ε (u, 0)` by the factors from `3 - t` to `0`, at the height `H + 1 - t`. -/
def outerCylinder (ε : Circle × ℝ → F) (H : ℝ) (p : ℂ × ℝ) : F × ℝ :=
  (outerScale p • ε (Jordan.dir p.1, outerLevel p), outerHeight H p)

/-- The four parts of `Skein.outerCylinder`: the factor, the level of the collar and the height
over `(z, t)`, according to the size of `‖z‖`. -/
theorem outerCylinder_cases (H : ℝ) (z : ℂ) (t : ℝ) :
    (‖z‖ < 1 / 4 ∧ outerScale (z, t) = 4 * ‖z‖ * (3 - t) ∧ outerLevel (z, t) = 0 ∧
        outerHeight H (z, t) = H + 1 - t) ∨
      (1 / 4 ≤ ‖z‖ ∧ ‖z‖ < 1 / 2 ∧ outerScale (z, t) = 3 - t ∧ outerLevel (z, t) = 0 ∧
        outerHeight H (z, t) = t + (H + 1 - 2 * t) * (2 - 4 * ‖z‖)) ∨
      (1 / 2 ≤ ‖z‖ ∧ ‖z‖ < 3 / 4 ∧ outerScale (z, t) = 1 + (2 - t) * (3 - 4 * ‖z‖) ∧
        outerLevel (z, t) = 0 ∧ outerHeight H (z, t) = t) ∨
      (3 / 4 ≤ ‖z‖ ∧ outerScale (z, t) = 1 ∧ outerLevel (z, t) = 4 * ‖z‖ - 3 ∧
        outerHeight H (z, t) = t) := by
  rcases lt_or_ge ‖z‖ (1 / 4) with h1 | h1
  · refine Or.inl ⟨h1, ?_, max_eq_left (by linarith), ?_⟩
    · show min 1 (4 * ‖z‖) * (1 + (2 - t) * max 0 (min 1 (3 - 4 * ‖z‖))) = _
      rw [min_eq_right (a := (1 : ℝ)) (b := 4 * ‖z‖) (by linarith),
        clamp_of_one_le (by linarith)]
      ring
    · show t + (H + 1 - 2 * t) * max 0 (min 1 (2 - 4 * ‖z‖)) = _
      rw [clamp_of_one_le (by linarith)]
      ring
  rcases lt_or_ge ‖z‖ (1 / 2) with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_, max_eq_left (by linarith), ?_⟩)
    · show min 1 (4 * ‖z‖) * (1 + (2 - t) * max 0 (min 1 (3 - 4 * ‖z‖))) = _
      rw [min_eq_left (a := (1 : ℝ)) (b := 4 * ‖z‖) (by linarith),
        clamp_of_one_le (by linarith)]
      ring
    · show t + (H + 1 - 2 * t) * max 0 (min 1 (2 - 4 * ‖z‖)) = _
      rw [clamp_of_mem (by linarith) (by linarith)]
  rcases lt_or_ge ‖z‖ (3 / 4) with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_, max_eq_left (by linarith), ?_⟩))
    · show min 1 (4 * ‖z‖) * (1 + (2 - t) * max 0 (min 1 (3 - 4 * ‖z‖))) = _
      rw [min_eq_left (a := (1 : ℝ)) (b := 4 * ‖z‖) (by linarith),
        clamp_of_mem (by linarith) (by linarith)]
      ring
    · show t + (H + 1 - 2 * t) * max 0 (min 1 (2 - 4 * ‖z‖)) = _
      rw [clamp_of_nonpos (by linarith)]
      ring
  · refine Or.inr (Or.inr (Or.inr ⟨h3, ?_, max_eq_right (by linarith), ?_⟩))
    · show min 1 (4 * ‖z‖) * (1 + (2 - t) * max 0 (min 1 (3 - 4 * ‖z‖))) = _
      rw [min_eq_left (a := (1 : ℝ)) (b := 4 * ‖z‖) (by linarith),
        clamp_of_nonpos (by linarith)]
      ring
    · show t + (H + 1 - 2 * t) * max 0 (min 1 (2 - 4 * ‖z‖)) = _
      rw [clamp_of_nonpos (by linarith)]
      ring

/-- Over the solid cylinder `Skein.outerCylinder` uses the levels `[0, 1]` of the collar. -/
theorem outerLevel_mem {p : ℂ × ℝ} (hp : p ∈ solidCylinder) : outerLevel p ∈ Icc (0 : ℝ) 1 := by
  have hz : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

variable {ε : Circle × ℝ → F} {H : ℝ}

/-- On the side of the solid cylinder, `Skein.outerCylinder` is the circle at level `1` of the
collar, at the same height. -/
theorem outerCylinder_of_norm_eq_one (ε : Circle × ℝ → F) (H : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (t : ℝ) : outerCylinder ε H (z, t) = (ε (Jordan.dir z, 1), t) := by
  rcases outerCylinder_cases H z t with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h1, h2, h3⟩
  · linarith
  · linarith
  · linarith
  · rw [outerCylinder, h1, h2, h3, one_smul, hz]
    norm_num

/-- The point of `Skein.outerCylinder` over a point of the solid cylinder is a point of the
collar, or it lies outside the closed unit ball, or at the height `H` at least. -/
theorem outerCylinder_mem_or (ε : Circle × ℝ → F) (hb : ∀ u, ‖ε (u, 0)‖ = 1) (H : ℝ)
    {p : ℂ × ℝ} (hp : p ∈ solidCylinder) :
    (∃ u s, s ∈ Icc (0 : ℝ) 1 ∧ (outerCylinder ε H p).1 = ε (u, s)) ∨
      1 < ‖(outerCylinder ε H p).1‖ ∨ H ≤ (outerCylinder ε H p).2 := by
  obtain ⟨z, t⟩ := p
  have ht : t ∈ Icc (-1 : ℝ) 1 := hp.2
  have hlev := outerLevel_mem hp
  rcases outerCylinder_cases H z t with ⟨-, -, -, h3⟩ | ⟨-, -, h1, h2, -⟩ | ⟨-, h, h1, h2, -⟩ |
    ⟨-, h1, -, -⟩
  · refine Or.inr (Or.inr ?_)
    show H ≤ outerHeight H (z, t)
    rw [h3]
    linarith [ht.2]
  · refine Or.inr (Or.inl ?_)
    show 1 < ‖outerScale (z, t) • ε (Jordan.dir z, outerLevel (z, t))‖
    rw [h1, h2, norm_smul_of_nonneg (by linarith [ht.2]), hb, mul_one]
    linarith [ht.2]
  · refine Or.inr (Or.inl ?_)
    show 1 < ‖outerScale (z, t) • ε (Jordan.dir z, outerLevel (z, t))‖
    have hpos : 0 < (2 - t) * (3 - 4 * ‖z‖) := mul_pos (by linarith [ht.2]) (by linarith)
    rw [h1, h2, norm_smul_of_nonneg (by linarith), hb, mul_one]
    linarith
  · refine Or.inl ⟨Jordan.dir z, outerLevel (z, t), hlev, ?_⟩
    show outerScale (z, t) • ε (Jordan.dir z, outerLevel (z, t)) = _
    rw [h1, one_smul]

/-- The height `t` of a point of the solid cylinder is read off its image under
`Skein.outerCylinder`: it is the smallest of the height `h` of the image, of `3` minus the norm
of its first component, and of `H + 1 - h`. -/
theorem min_outerCylinder (hn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1)
    (hb : ∀ u, ‖ε (u, 0)‖ = 1) (hH : 1 < H) {p : ℂ × ℝ} (hp : p ∈ solidCylinder) :
    min (outerCylinder ε H p).2
      (min (3 - ‖(outerCylinder ε H p).1‖) (H + 1 - (outerCylinder ε H p).2)) = p.2 := by
  obtain ⟨z, t⟩ := p
  have ht : t ∈ Icc (-1 : ℝ) 1 := hp.2
  have hlev := outerLevel_mem hp
  show min (outerHeight H (z, t))
    (min (3 - ‖outerScale (z, t) • ε (Jordan.dir z, outerLevel (z, t))‖)
      (H + 1 - outerHeight H (z, t))) = t
  rcases outerCylinder_cases H z t with ⟨h, h1, h2, h3⟩ | ⟨h, h', h1, h2, h3⟩ |
    ⟨h, h', h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩
  · rw [h1, h2, h3, norm_smul_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z)) (by linarith [ht.2])), hb, mul_one]
    have hle : 4 * ‖z‖ * (3 - t) ≤ 3 - t :=
      mul_le_of_le_one_left (by linarith [ht.2]) (by linarith)
    exact min_min_eq (by linarith [ht.2]) (by linarith) (by linarith) (Or.inr (Or.inr (by ring)))
  · rw [h1, h2, h3, norm_smul_of_nonneg (by linarith [ht.2]), hb, mul_one]
    have h0 : 0 ≤ (H + 1 - 2 * t) * (2 - 4 * ‖z‖) :=
      mul_nonneg (by linarith [ht.2]) (by linarith)
    have hle : (H + 1 - 2 * t) * (2 - 4 * ‖z‖) ≤ H + 1 - 2 * t :=
      mul_le_of_le_one_right (by linarith [ht.2]) (by linarith)
    exact min_min_eq (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by ring)))
  · have h0 : 0 ≤ (2 - t) * (3 - 4 * ‖z‖) := mul_nonneg (by linarith [ht.2]) (by linarith)
    have hle : (2 - t) * (3 - 4 * ‖z‖) ≤ 2 - t :=
      mul_le_of_le_one_right (by linarith [ht.2]) (by linarith)
    rw [h1, h2, h3, norm_smul_of_nonneg (by linarith), hb, mul_one]
    exact min_min_eq le_rfl (by linarith) (by linarith [ht.2]) (Or.inl rfl)
  · rw [h1, h3, one_smul]
    have hle := hn (Jordan.dir z) _ hlev
    exact min_min_eq le_rfl (by linarith [ht.2]) (by linarith [ht.2]) (Or.inl rfl)

/-- Two points of the solid cylinder at the same height with the same image under
`Skein.outerCylinder` are equal; here the first is the one closer to the axis. -/
private theorem eq_of_outerCylinder_eq_of_le (hi : InjOn ε (univ ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1) (hb : ∀ u, ‖ε (u, 0)‖ = 1) (hH : 1 < H)
    {z z' : ℂ} {t : ℝ} (hz : (z, t) ∈ solidCylinder) (hz' : (z', t) ∈ solidCylinder)
    (hle : ‖z‖ ≤ ‖z'‖) (h : outerCylinder ε H (z, t) = outerCylinder ε H (z', t)) : z = z' := by
  have ht : t ∈ Icc (-1 : ℝ) 1 := hz.2
  have hlev := outerLevel_mem hz
  have hlev' := outerLevel_mem hz'
  have h0mem : ∀ u : Circle, (u, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun u =>
    ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
  have hdir : ε (Jordan.dir z, 0) = ε (Jordan.dir z', 0) → Jordan.dir z = Jordan.dir z' :=
    fun hw => (Prod.mk.inj (hi (h0mem _) (h0mem _) hw)).1
  have hQ : 0 < H + 1 - 2 * t := by linarith [ht.2]
  obtain ⟨hv, hh⟩ := Prod.mk.inj h
  change outerScale (z, t) • ε (Jordan.dir z, outerLevel (z, t)) =
    outerScale (z', t) • ε (Jordan.dir z', outerLevel (z', t)) at hv
  change outerHeight H (z, t) = outerHeight H (z', t) at hh
  have hnorm := congrArg norm hv
  rcases outerCylinder_cases H z t with ⟨a, a1, a2, a3⟩ | ⟨a, a', a1, a2, a3⟩ |
    ⟨a, a', a1, a2, a3⟩ | ⟨a, a1, a2, a3⟩ <;>
  rcases outerCylinder_cases H z' t with ⟨b, b1, b2, b3⟩ | ⟨b, b', b1, b2, b3⟩ |
    ⟨b, b', b1, b2, b3⟩ | ⟨b, b1, b2, b3⟩
  -- the first point on the top disc
  · rw [a1, a2, b1, b2] at hv
    rw [a1, a2, b1, b2, norm_smul_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z)) (by linarith [ht.2])),
      norm_smul_of_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z')) (by linarith [ht.2])), hb, hb,
      mul_one, mul_one] at hnorm
    have hρ : ‖z‖ = ‖z'‖ := by
      have h4 := mul_right_cancel₀ (by linarith [ht.2] : (3 - t) ≠ 0) hnorm
      linarith
    refine eq_of_norm_eq_of_dir_eq hρ fun hz0 => hdir ?_
    rw [← hρ] at hv
    exact smul_right_injective F
      (mul_pos (mul_pos (by norm_num) (norm_pos_iff.2 hz0)) (by linarith [ht.2])).ne' hv
  · exfalso
    rw [a3, b3] at hh
    have h5 : (H + 1 - 2 * t) * (4 * ‖z'‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · rw [a1, a2, b1, b2, norm_smul_of_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg z)) (by linarith [ht.2])),
        norm_smul_of_nonneg (by linarith [ht.2]), hb, hb, mul_one, mul_one] at hnorm
      have h7 : (4 * ‖z‖ - 1) * (3 - t) = 0 := by linarith
      rcases mul_eq_zero.1 h7 with h8 | h8
      · linarith
      · linarith [ht.2]
  · exfalso
    rw [a3, b3] at hh
    linarith [ht.2]
  · exfalso
    rw [a3, b3] at hh
    linarith [ht.2]
  -- the first point on the wall
  · exfalso
    linarith
  · rw [a1, a2, b1, b2] at hv
    rw [a3, b3] at hh
    have hρ : ‖z‖ = ‖z'‖ := by
      have h4 := mul_left_cancel₀ hQ.ne' (add_left_cancel hh)
      linarith
    refine eq_of_norm_eq_of_dir_eq hρ fun _ => hdir ?_
    exact smul_right_injective F (by linarith [ht.2] : (3 - t) ≠ 0) hv
  · exfalso
    rw [a3, b3] at hh
    have h5 : 0 < (H + 1 - 2 * t) * (2 - 4 * ‖z‖) := mul_pos hQ (by linarith)
    linarith
  · exfalso
    rw [a3, b3] at hh
    have h5 : 0 < (H + 1 - 2 * t) * (2 - 4 * ‖z‖) := mul_pos hQ (by linarith)
    linarith
  -- the first point on the annulus
  · exfalso
    linarith
  · exfalso
    linarith
  · have h0 : 0 ≤ (2 - t) * (3 - 4 * ‖z‖) := mul_nonneg (by linarith [ht.2]) (by linarith)
    have h0' : 0 ≤ (2 - t) * (3 - 4 * ‖z'‖) := mul_nonneg (by linarith [ht.2]) (by linarith)
    rw [a1, a2, b1, b2] at hv
    rw [a1, a2, b1, b2, norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg (by linarith),
      hb, hb, mul_one, mul_one] at hnorm
    have hρ : ‖z‖ = ‖z'‖ := by
      have h4 := mul_left_cancel₀ (by linarith [ht.2] : (2 - t) ≠ 0) (add_left_cancel hnorm)
      linarith
    refine eq_of_norm_eq_of_dir_eq hρ fun _ => hdir ?_
    rw [← hρ] at hv
    exact smul_right_injective F (by linarith : (1 + (2 - t) * (3 - 4 * ‖z‖)) ≠ 0) hv
  · exfalso
    have h0 : 0 < (2 - t) * (3 - 4 * ‖z‖) := mul_pos (by linarith [ht.2]) (by linarith)
    rw [a1, a2, b1, one_smul, norm_smul_of_nonneg (by linarith), hb, mul_one] at hnorm
    have hle' := hn (Jordan.dir z') _ hlev'
    linarith
  -- the first point on the collar
  · exfalso
    linarith
  · exfalso
    linarith
  · exfalso
    linarith
  · rw [a1, b1, one_smul, one_smul] at hv
    have hq := hi ⟨mem_univ _, hlev⟩ ⟨mem_univ _, hlev'⟩ hv
    have hs : outerLevel (z, t) = outerLevel (z', t) := congrArg Prod.snd hq
    rw [a2, b2] at hs
    exact eq_of_norm_eq_of_dir_eq (by linarith) fun _ => congrArg Prod.fst hq

/-- `Skein.outerCylinder` is injective on the solid cylinder, when `ε` is injective on
`Circle × [0, 1]` with values in the closed unit ball, the circle at level `0` going to the unit
sphere, and `1 < H`. -/
theorem injOn_outerCylinder (hi : InjOn ε (univ ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1) (hb : ∀ u, ‖ε (u, 0)‖ = 1) (hH : 1 < H) :
    InjOn (outerCylinder ε H) solidCylinder := by
  rintro ⟨z, t⟩ hp ⟨z', t'⟩ hp' h
  have ht : t = t' := by
    have h1 := min_outerCylinder hn hb hH hp
    have h2 := min_outerCylinder hn hb hH hp'
    rw [h] at h1
    exact h1.symm.trans h2
  subst ht
  rcases le_total ‖z‖ ‖z'‖ with hle | hle
  · rw [eq_of_outerCylinder_eq_of_le hi hn hb hH hp hp' hle h]
  · rw [eq_of_outerCylinder_eq_of_le hi hn hb hH hp' hp hle h.symm]

/-- `Skein.outerCylinder` is continuous on the solid cylinder, when `ε` is continuous on
`Circle × [0, 1]` with values in the closed unit ball: near the axis the factor tends to `0`. -/
theorem continuousOn_outerCylinder (hc : ContinuousOn ε (univ ×ˢ Icc (0 : ℝ) 1))
    (hn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1) (H : ℝ) :
    ContinuousOn (outerCylinder ε H) solidCylinder := by
  have hk : Continuous outerScale :=
    (continuous_const.min (continuous_const.mul continuous_fst.norm)).mul
      (continuous_const.add ((continuous_const.sub continuous_snd).mul
        (continuous_const.max (continuous_const.min
          (continuous_const.sub (continuous_const.mul continuous_fst.norm))))))
  have hs : Continuous outerLevel :=
    continuous_const.max ((continuous_const.mul continuous_fst.norm).sub continuous_const)
  have hh : Continuous (outerHeight H) :=
    continuous_snd.add ((continuous_const.sub (continuous_const.mul continuous_snd)).mul
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_fst.norm)))))
  refine ContinuousOn.prodMk (fun p hp => ?_) hh.continuousOn
  by_cases h0 : p.1 = 0
  · have hk0 : outerScale p = 0 := by
      simp [outerScale, h0]
    have hval : outerScale p • ε (Jordan.dir p.1, outerLevel p) = 0 := by
      rw [hk0, zero_smul]
    show Tendsto (fun q : ℂ × ℝ => outerScale q • ε (Jordan.dir q.1, outerLevel q))
      (𝓝[solidCylinder] p) (𝓝 (outerScale p • ε (Jordan.dir p.1, outerLevel p)))
    rw [hval]
    refine squeeze_zero_norm' (a := fun q => |outerScale q|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hn _ _ (outerLevel_mem hq))
    · have h1 := (hk.abs.tendsto p).mono_left (nhdsWithin_le_nhds (s := solidCylinder))
      rwa [hk0, abs_zero] at h1
  · have hdir : ContinuousAt (fun q : ℂ × ℝ => Jordan.dir q.1) p :=
      ContinuousAt.comp (g := Jordan.dir) (f := Prod.fst)
        (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds h0))
        continuousAt_fst
    have hin : ContinuousWithinAt (fun q : ℂ × ℝ => (Jordan.dir q.1, outerLevel q))
        solidCylinder p :=
      (hdir.prodMk hs.continuousAt).continuousWithinAt
    have hε : ContinuousWithinAt (fun q : ℂ × ℝ => ε (Jordan.dir q.1, outerLevel q))
        solidCylinder p :=
      ContinuousWithinAt.comp (g := ε) (t := univ ×ˢ Icc (0 : ℝ) 1)
        (hc _ ⟨mem_univ _, outerLevel_mem hp⟩) hin fun q hq => ⟨mem_univ _, outerLevel_mem hq⟩
    exact hk.continuousAt.continuousWithinAt.smul hε

end Skein
