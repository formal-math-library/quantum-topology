/-
The geometry of the unit disc with `2 g` crossed bands.
-/
import Canon.Lemmas.Surface.BandModelType
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The geometry of the disc with crossed bands

The elementary facts on the model `Surface.BandModel.carrier g` of the surface of genus `g` with
one boundary circle: the disc is simply connected, the bands are embedded squares which meet the
disc exactly in their sides `t = 0` and `t = 1`, different bands are disjoint, and the model is
path connected.

In the coordinates angle and distance from the unit circle a band is a half-annulus about a
point of the circle, of radii `3/2` and `5/2` steps.  All angles of a band lie within `5` steps,
less than a full turn, so that a point of a band determines its angle; the height is positive
off the sides `t = 0` and `t = 1`; and the attaching arcs `0`, `4` of the bands `H` and `2`, `6`
of the bands `V` are pairwise disjoint.

## Main statements

* `Surface.BandModel.isSimplyConnected_range_disc`, `Surface.BandModel.isPathConnected_carrier`
* `Surface.BandModel.injective_bandH`, `Surface.BandModel.injective_bandV`
* `Surface.BandModel.range_bandH_inter_range_disc`,
  `Surface.BandModel.range_bandV_inter_range_disc`
* `Surface.BandModel.disjoint_range_bandH_bandV`, `Surface.BandModel.disjoint_range_bandH`,
  `Surface.BandModel.disjoint_range_bandV`
-/

open Set Metric Function

noncomputable section

namespace Surface.BandModel

/-- The step is not negative. -/
theorem step_nonneg (g : ℕ) : 0 ≤ step g := by
  unfold step
  positivity

/-- A full turn is `8 g` steps. -/
theorem two_pi_eq {g : ℕ} (hg : 0 < g) : 2 * Real.pi = 8 * g * step g := by
  have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold step
  field_simp
  ring

/-- Polar coordinates in the closed upper half-plane are injective. -/
theorem eq_of_mul_cos_eq_of_mul_sin_eq {ρ ρ' φ φ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hφ : φ ∈ Icc 0 Real.pi) (hφ' : φ' ∈ Icc 0 Real.pi)
    (hc : ρ * Real.cos φ = ρ' * Real.cos φ') (hs : ρ * Real.sin φ = ρ' * Real.sin φ') :
    ρ = ρ' ∧ φ = φ' := by
  have h2 : ρ ^ 2 = ρ' ^ 2 := by
    calc ρ ^ 2 = (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      _ = (ρ' * Real.cos φ') ^ 2 + (ρ' * Real.sin φ') ^ 2 := by rw [hc, hs]
      _ = ρ' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hρρ : ρ = ρ' := (sq_eq_sq₀ hρ.le hρ'.le).mp h2
  subst hρρ
  exact ⟨rfl, Real.injOn_cos hφ hφ' (mul_left_cancel₀ hρ.ne' hc)⟩

/-- The height of a point of a band is not negative. -/
theorem bandHeight_nonneg (g : ℕ) (p : unitInterval × unitInterval) : 0 ≤ bandHeight g p := by
  unfold bandHeight
  have h1 : 0 ≤ Real.sin (Real.pi * p.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
      (by nlinarith [Real.pi_pos, p.2.2.2])
  have h2 := step_nonneg g
  have h3 : (0 : ℝ) ≤ 3 / 2 + p.1 := by linarith [p.1.2.1]
  positivity

/-- The height of a point of a band vanishes exactly on the sides `t = 0` and `t = 1`. -/
theorem bandHeight_eq_zero_iff {g : ℕ} (hg : 0 < g) (p : unitInterval × unitInterval) :
    bandHeight g p = 0 ↔ p.2 = 0 ∨ p.2 = 1 := by
  have hσ := step_pos hg
  have h3 : (0 : ℝ) < 3 / 2 + p.1 := by linarith [p.1.2.1]
  unfold bandHeight
  constructor
  · intro h
    have hsin : Real.sin (Real.pi * p.2) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (mul_pos h3 hσ).ne'
      · exact h
    by_cases h1 : (p.2 : ℝ) < 1
    · left
      have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, p.2.2.1])
        (by nlinarith [Real.pi_pos])).mp hsin
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h Real.pi_ne_zero
      · exact Subtype.ext h
    · right
      exact Subtype.ext (le_antisymm p.2.2.2 (not_lt.mp h1))
  · rintro (h | h)
    · rw [h]; simp
    · rw [h]; simp

/-- Two points of bands of the same kind with the same angle on the circle and the same height
are the same point of the same band: the angles of a band lie within `5` steps, and the bands of
the same kind of two handles are `8` steps apart. -/
theorem eq_of_exp_bandAngle_eq {g : ℕ} (i j : Fin g) (c : ℝ)
    {p p' : unitInterval × unitInterval}
    (hexp : Circle.exp (bandAngle g (step g * (8 * i + c)) p) =
      Circle.exp (bandAngle g (step g * (8 * j + c)) p'))
    (hh : bandHeight g p = bandHeight g p') : i = j ∧ p = p' := by
  have hg : 0 < g := i.pos
  have hσ := step_pos hg
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hexp
  rw [two_pi_eq hg] at hn
  unfold bandAngle at hn
  unfold bandHeight at hh
  have hρ0 : 0 < (3 / 2 + (p.1 : ℝ)) * step g := mul_pos (by linarith [p.1.2.1]) hσ
  have hρ'0 : 0 < (3 / 2 + (p'.1 : ℝ)) * step g := mul_pos (by linarith [p'.1.2.1]) hσ
  have hρle : (3 / 2 + (p.1 : ℝ)) * step g ≤ 5 / 2 * step g := by nlinarith [p.1.2.2]
  have hρ'le : (3 / 2 + (p'.1 : ℝ)) * step g ≤ 5 / 2 * step g := by nlinarith [p'.1.2.2]
  have hx : |(3 / 2 + (p.1 : ℝ)) * step g * Real.cos (Real.pi * p.2)| ≤ 5 / 2 * step g := by
    rw [abs_mul, abs_of_pos hρ0]
    nlinarith [Real.abs_cos_le_one (Real.pi * p.2), abs_nonneg (Real.cos (Real.pi * p.2))]
  have hx' : |(3 / 2 + (p'.1 : ℝ)) * step g * Real.cos (Real.pi * p'.2)| ≤ 5 / 2 * step g := by
    rw [abs_mul, abs_of_pos hρ'0]
    nlinarith [Real.abs_cos_le_one (Real.pi * p'.2), abs_nonneg (Real.cos (Real.pi * p'.2))]
  have hk : step g * (8 * (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ)) =
      (3 / 2 + (p'.1 : ℝ)) * step g * Real.cos (Real.pi * p'.2) -
        (3 / 2 + (p.1 : ℝ)) * step g * Real.cos (Real.pi * p.2) := by
    push_cast
    linear_combination -hn
  have hk0 : (g : ℤ) * n + (j : ℤ) - (i : ℤ) = 0 := by
    have h1 : |step g * (8 * (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ))| ≤ 5 * step g := by
      rw [hk]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_of_pos hσ, abs_mul] at h1
    have h2 : |(((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ)| < 1 := by
      have : |(8 : ℝ)| = 8 := abs_of_pos (by norm_num)
      rw [this] at h1
      nlinarith [abs_nonneg (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ)]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
  have hi : (i : ℤ) < g := by exact_mod_cast i.2
  have hj : (j : ℤ) < g := by exact_mod_cast j.2
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith
    · nlinarith
  have hij : i = j := by
    rw [hn0] at hk0
    exact Fin.ext (by omega)
  refine ⟨hij, ?_⟩
  rw [hk0] at hk
  obtain ⟨h1, h2⟩ := eq_of_mul_cos_eq_of_mul_sin_eq hρ0 hρ'0
    ⟨mul_nonneg Real.pi_pos.le p.2.2.1, by nlinarith [Real.pi_pos, p.2.2.2]⟩
    ⟨mul_nonneg Real.pi_pos.le p'.2.2.1, by nlinarith [Real.pi_pos, p'.2.2.2]⟩
    (by simp only [Int.cast_zero, mul_zero] at hk; linarith) hh
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have := mul_right_cancel₀ hσ.ne' h1
    linarith
  · exact mul_left_cancel₀ Real.pi_ne_zero h2

/-- A point of a side of a band `H` and a point of a side of a band `V` have different angles on
the circle: the attaching arcs `0`, `4` of the bands `H` and `2`, `6` of the bands `V` are
disjoint. -/
theorem exp_bandAngle_ne {g : ℕ} (i j : Fin g) {p p' : unitInterval × unitInterval}
    (h0 : bandHeight g p = 0) (h0' : bandHeight g p' = 0) :
    Circle.exp (bandAngle g (step g * (8 * i + 5 / 2)) p) ≠
      Circle.exp (bandAngle g (step g * (8 * j + 9 / 2)) p') := by
  intro hexp
  have hg : 0 < g := i.pos
  have hσ := step_pos hg
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hexp
  rw [two_pi_eq hg] at hn
  unfold bandAngle at hn
  have hs := p.1.2
  have hs' := p'.1.2
  have key : ∀ ε ε' : ℝ, Real.cos (Real.pi * p.2) = ε → Real.cos (Real.pi * p'.2) = ε' →
      (8 : ℝ) * (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ) =
        -(3 / 2 + (p.1 : ℝ)) * ε + (3 / 2 + (p'.1 : ℝ)) * ε' - 2 := by
    intro ε ε' hε hε'
    rw [hε, hε'] at hn
    apply mul_left_cancel₀ hσ.ne'
    push_cast
    linear_combination -hn
  have hc : Real.cos (Real.pi * p.2) = 1 ∨ Real.cos (Real.pi * p.2) = -1 := by
    rcases (bandHeight_eq_zero_iff hg p).mp h0 with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  have hc' : Real.cos (Real.pi * p'.2) = 1 ∨ Real.cos (Real.pi * p'.2) = -1 := by
    rcases (bandHeight_eq_zero_iff hg p').mp h0' with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  have hfin : ∀ x : ℝ, (8 : ℝ) * (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ) = x → -7 ≤ x →
      x ≤ 3 → x ≠ 0 → False := by
    intro x hx h1 h2 h3
    have h4 : (-1 : ℝ) < (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ) := by linarith
    have h5 : (((g : ℤ) * n + (j : ℤ) - (i : ℤ) : ℤ) : ℝ) < 1 := by linarith
    have h6 : -1 < (g : ℤ) * n + (j : ℤ) - (i : ℤ) := by exact_mod_cast h4
    have h7 : (g : ℤ) * n + (j : ℤ) - (i : ℤ) < 1 := by exact_mod_cast h5
    have h8 : (g : ℤ) * n + (j : ℤ) - (i : ℤ) = 0 := by omega
    rw [h8] at hx
    exact h3 (by simpa using hx.symm)
  rcases hc with hc | hc <;> rcases hc' with hc' | hc'
  · exact hfin _ (key _ _ hc hc') (by linarith [hs.1, hs.2, hs'.1, hs'.2])
      (by linarith [hs.1, hs.2, hs'.1, hs'.2]) (by linarith [hs.1, hs.2, hs'.1, hs'.2])
  · exact hfin _ (key _ _ hc hc') (by linarith [hs.1, hs.2, hs'.1, hs'.2])
      (by linarith [hs.1, hs.2, hs'.1, hs'.2]) (by linarith [hs.1, hs.2, hs'.1, hs'.2])
  · exact hfin _ (key _ _ hc hc') (by linarith [hs.1, hs.2, hs'.1, hs'.2])
      (by linarith [hs.1, hs.2, hs'.1, hs'.2]) (by linarith [hs.1, hs.2, hs'.1, hs'.2])
  · exact hfin _ (key _ _ hc hc') (by linarith [hs.1, hs.2, hs'.1, hs'.2])
      (by linarith [hs.1, hs.2, hs'.1, hs'.2]) (by linarith [hs.1, hs.2, hs'.1, hs'.2])

/-- The disc of the model is the product of the closed unit disc and the height zero. -/
theorem range_disc_eq : range disc = closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) := by
  ext ⟨z, h⟩
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    exact ⟨w.2, rfl⟩
  · rintro ⟨hz, hh⟩
    obtain rfl : h = 0 := hh
    exact ⟨⟨z, hz⟩, rfl⟩

/-- The disc of the model is convex. -/
theorem convex_range_disc : Convex ℝ (range disc) := by
  rw [range_disc_eq]
  exact (convex_closedBall 0 1).prod (convex_singleton 0)

/-- The disc of the model is simply connected. -/
theorem isSimplyConnected_range_disc : IsSimplyConnected (range disc) := by
  have := convex_range_disc.contractibleSpace ⟨disc ⟨0, by simp⟩, mem_range_self _⟩
  change SimplyConnectedSpace (range disc)
  infer_instance

/-- A point of a band `H` lies at the distance `1 + bandHeight` from the origin. -/
theorem norm_bandH_fst (g : ℕ) (i : Fin g) (p : unitInterval × unitInterval) :
    ‖(bandH g i p).1‖ = 1 + bandHeight g p := by
  change ‖((1 + bandHeight g p : ℝ) : ℂ) * (Circle.exp _ : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [bandHeight_nonneg g p])]

/-- Two bands `H` have a common point only if they are the same band, at the same point of the
square. -/
theorem eq_of_bandH_eq {g : ℕ} {i j : Fin g} {p p' : unitInterval × unitInterval}
    (h : bandH g i p = bandH g j p') : i = j ∧ p = p' := by
  have hh : bandHeight g p = bandHeight g p' := by
    have h1 : ‖(bandH g i p).1‖ = ‖(bandH g j p').1‖ := by rw [h]
    rw [norm_bandH_fst, norm_bandH_fst] at h1
    linarith
  refine eq_of_exp_bandAngle_eq i j (5 / 2) ?_ hh
  have h1 : (bandH g i p).1 = (bandH g j p').1 := by rw [h]
  change ((1 + bandHeight g p : ℝ) : ℂ) * (Circle.exp _ : ℂ) =
    ((1 + bandHeight g p' : ℝ) : ℂ) * (Circle.exp _ : ℂ) at h1
  rw [hh] at h1
  have hne : ((1 + bandHeight g p' : ℝ) : ℂ) ≠ 0 := by
    have := bandHeight_nonneg g p'
    exact_mod_cast (by linarith : (1 + bandHeight g p' : ℝ) ≠ 0)
  exact Circle.ext (mul_left_cancel₀ hne h1)

/-- Two bands `V` have a common point only if they are the same band, at the same point of the
square. -/
theorem eq_of_bandV_eq {g : ℕ} {i j : Fin g} {p p' : unitInterval × unitInterval}
    (h : bandV g i p = bandV g j p') : i = j ∧ p = p' := by
  have hh : bandHeight g p = bandHeight g p' := congrArg Prod.snd h
  have h1 : (bandV g i p).1 = (bandV g j p').1 := by rw [h]
  exact eq_of_exp_bandAngle_eq i j (9 / 2) (Circle.ext h1) hh

/-- The band `H i` is an embedded square. -/
theorem injective_bandH (g : ℕ) (i : Fin g) : Injective (bandH g i) := fun _ _ h =>
  (eq_of_bandH_eq h).2

/-- The band `V i` is an embedded square. -/
theorem injective_bandV (g : ℕ) (i : Fin g) : Injective (bandV g i) := fun _ _ h =>
  (eq_of_bandV_eq h).2

/-- The band `H i` meets the disc in its bottom and top sides. -/
theorem range_bandH_inter_range_disc (g : ℕ) (i : Fin g) :
    range (bandH g i) ∩ range disc = bandH g i '' {p | p.2 = 0 ∨ p.2 = 1} := by
  have hg : 0 < g := i.pos
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨w, hw⟩⟩
    refine ⟨p, (bandHeight_eq_zero_iff hg p).mp ?_, rfl⟩
    have h1 : ‖(bandH g i p).1‖ ≤ 1 := by
      rw [← hw]
      exact mem_closedBall_zero_iff.mp w.2
    rw [norm_bandH_fst] at h1
    linarith [bandHeight_nonneg g p]
  · rintro ⟨p, hp, rfl⟩
    have h0 := (bandHeight_eq_zero_iff hg p).mpr hp
    exact ⟨mem_range_self p, ⟨(bandH g i p).1,
      mem_closedBall_zero_iff.mpr (by rw [norm_bandH_fst, h0]; norm_num)⟩, rfl⟩

/-- The band `V i` meets the disc in its bottom and top sides. -/
theorem range_bandV_inter_range_disc (g : ℕ) (i : Fin g) :
    range (bandV g i) ∩ range disc = bandV g i '' {p | p.2 = 0 ∨ p.2 = 1} := by
  have hg : 0 < g := i.pos
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨w, hw⟩⟩
    exact ⟨p, (bandHeight_eq_zero_iff hg p).mp (congrArg Prod.snd hw).symm, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have h0 : bandHeight g p = 0 := (bandHeight_eq_zero_iff hg p).mpr hp
    refine ⟨mem_range_self p, ⟨(bandV g i p).1, mem_closedBall_zero_iff.mpr ?_⟩,
      Prod.ext rfl h0.symm⟩
    change ‖(Circle.exp _ : ℂ)‖ ≤ 1
    rw [Circle.norm_coe]

/-- The bands `H` are disjoint from the bands `V`. -/
theorem disjoint_range_bandH_bandV (g : ℕ) (i j : Fin g) :
    Disjoint (range (bandH g i)) (range (bandV g j)) := by
  rw [Set.disjoint_left]
  rintro y ⟨p, rfl⟩ ⟨p', h⟩
  have h0' : bandHeight g p' = 0 := congrArg Prod.snd h
  have h0 : bandHeight g p = 0 := by
    have h1 : ‖(bandV g j p').1‖ = ‖(bandH g i p).1‖ := by rw [h]
    rw [norm_bandH_fst] at h1
    change ‖(Circle.exp _ : ℂ)‖ = _ at h1
    rw [Circle.norm_coe] at h1
    linarith
  refine exp_bandAngle_ne i j h0 h0' ?_
  have h1 : (bandH g i p).1 = (bandV g j p').1 := by rw [h]
  change ((1 + bandHeight g p : ℝ) : ℂ) * (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ) at h1
  rw [h0] at h1
  exact Circle.ext (by simpa using h1)

/-- Different bands `H` are disjoint. -/
theorem disjoint_range_bandH (g : ℕ) {i j : Fin g} (h : i ≠ j) :
    Disjoint (range (bandH g i)) (range (bandH g j)) := by
  rw [Set.disjoint_left]
  rintro y ⟨p, rfl⟩ ⟨p', h'⟩
  exact h (eq_of_bandH_eq h'.symm).1

/-- Different bands `V` are disjoint. -/
theorem disjoint_range_bandV (g : ℕ) {i j : Fin g} (h : i ≠ j) :
    Disjoint (range (bandV g i)) (range (bandV g j)) := by
  rw [Set.disjoint_left]
  rintro y ⟨p, rfl⟩ ⟨p', h'⟩
  exact h (eq_of_bandV_eq h'.symm).1

/-- The model is path connected. -/
theorem isPathConnected_carrier (g : ℕ) : IsPathConnected (carrier g) := by
  have hdisc : IsPathConnected (range disc) :=
    convex_range_disc.isPathConnected ⟨disc ⟨0, by simp⟩, mem_range_self _⟩
  have hI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hband : ∀ x, IsPathConnected (range disc ∪ range (band g x)) := by
    intro x
    refine hdisc.union (isPathConnected_range (band g x).continuous) ?_
    rcases x with j | j
    · have hmem : bandV g j.rev (0, 0) ∈ range (bandV g j.rev) ∩ range disc := by
        rw [range_bandV_inter_range_disc]
        exact mem_image_of_mem _ (Or.inl rfl)
      exact ⟨_, hmem.2, hmem.1⟩
    · have hmem : bandH g j.rev (0, 0) ∈ range (bandH g j.rev) ∩ range disc := by
        rw [range_bandH_inter_range_disc]
        exact mem_image_of_mem _ (Or.inl rfl)
      exact ⟨_, hmem.2, hmem.1⟩
  refine ⟨disc ⟨0, by simp⟩, Or.inl (mem_range_self _), ?_⟩
  rintro y (hy | hy)
  · exact (hdisc.joinedIn _ (mem_range_self _) _ hy).mono subset_union_left
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    exact ((hband x).joinedIn _ (Or.inl (mem_range_self _)) _ (Or.inr hx)).mono
      (union_subset_union_right _ (subset_iUnion (fun x => range (band g x)) x))

/-- The model with `2 g` crossed bands is a marked piece of genus `g` with the chain of its
boundary circle. -/
theorem isMarked_carrier {g : ℕ} (hg : 0 < g) :
    IsMarked (carrier g) (chain g) g 0 :=
  isMarked_carrier_of (injective_bandH g) (injective_bandV g) (range_bandH_inter_range_disc g)
    (range_bandV_inter_range_disc g) (disjoint_range_bandH_bandV g)
    (fun _ _ h => disjoint_range_bandH g h) (fun _ _ h => disjoint_range_bandV g h) hg

end Surface.BandModel
