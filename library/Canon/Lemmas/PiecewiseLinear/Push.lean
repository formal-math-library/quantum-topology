/-
Pushes of the boundary of the cube along its first coordinate.
-/
import Canon.Lemmas.PiecewiseLinear.CubeKnots
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushes of the boundary of the cube

A map `y ↦ y + d y • e₀` of `ℝ⁴` moves every point along the first coordinate by the amount `d y`.
If `d` is continuous, varies along the first coordinate at most half as fast as the coordinate,
and is bounded by `(1/2 - |y₀|) / 2` where this is positive and vanishes elsewhere, the map is a
bijection of the boundary of the cube `[-1, 1]⁴` onto itself.

* `Knot.mapsTo_push`, `Knot.injective_push`, `Knot.surjOn_push`: the three parts of this fact.
* `Knot.squarePush`: a piecewise linear push, depending on a time, that moves a small square in
  the facet `y₃ = 1` of the cube to a translate of it.
* `Knot.image_cubeLift_squarePush_one`: the family that it induces on the round sphere moves the
  subset over the square onto the subset over the translate.
* `Knot.bentPush`: a continuous push that is not piecewise linear; the family that it induces on
  the round sphere consists of homeomorphisms and moves the subset over a square onto a subset
  over a curve with an arc of a parabola, which is not a polygonal knot
  (`Knot.not_isPolygonal_image_cubeNormalize_image_cubeLift_bentPush`).
-/

namespace Knot

open Metric Set

/-- The first coordinate of a pushed point. -/
theorem push_apply_zero (y : Fin 4 → ℝ) (c : ℝ) :
    (y + c • (Pi.single 0 1 : Fin 4 → ℝ)) 0 = y 0 + c := by
  simp

/-- The other coordinates of a pushed point. -/
theorem push_apply_of_ne (y : Fin 4 → ℝ) (c : ℝ) {i : Fin 4} (hi : i ≠ 0) :
    (y + c • (Pi.single 0 1 : Fin 4 → ℝ)) i = y i := by
  simp [hi]

/-- Where a displacement bounded by `max 0 (1/2 - |y₀|) / 2` does not vanish, the first coordinate
is small. -/
theorem abs_lt_of_push_ne_zero {d : (Fin 4 → ℝ) → ℝ}
    (h3 : ∀ y, |d y| ≤ max 0 (1 / 2 - |y 0|) / 2) {y : Fin 4 → ℝ} (hd : d y ≠ 0) :
    |y 0| < 1 / 2 ∧ |d y| ≤ (1 / 2 - |y 0|) / 2 := by
  have hpos : 0 < |d y| := abs_pos.mpr hd
  have h3y := h3 y
  have hlt : |y 0| < 1 / 2 := by
    by_contra hge
    rw [max_eq_left (by linarith [not_lt.mp hge])] at h3y
    linarith
  refine ⟨hlt, ?_⟩
  rwa [max_eq_right (by linarith)] at h3y

/-- A push whose displacement is bounded by `max 0 (1/2 - |y₀|) / 2` keeps the boundary of the
cube. -/
theorem mapsTo_push {d : (Fin 4 → ℝ) → ℝ} (h3 : ∀ y, |d y| ≤ max 0 (1 / 2 - |y 0|) / 2) :
    MapsTo (fun y => y + d y • (Pi.single 0 1 : Fin 4 → ℝ)) (sphere 0 1) (sphere 0 1) := by
  intro y hy
  rw [mem_sphere_zero_iff_norm] at hy ⊢
  show ‖y + d y • (Pi.single 0 1 : Fin 4 → ℝ)‖ = 1
  by_cases hd : d y = 0
  · simpa [hd] using hy
  · obtain ⟨h1, i, hi⟩ := (norm_eq_one_iff y).mp hy
    obtain ⟨hlt, hle⟩ := abs_lt_of_push_ne_zero h3 hd
    have hi0 : i ≠ 0 := by
      rintro rfl
      linarith
    refine (norm_eq_one_iff _).mpr ⟨fun j => ?_, i, ?_⟩
    · by_cases hj : j = 0
      · subst hj
        rw [push_apply_zero]
        have := abs_add_le (y 0) (d y)
        linarith
      · rw [push_apply_of_ne _ _ hj]
        exact h1 j
    · rw [push_apply_of_ne _ _ hi0]
      exact hi

/-- A push whose displacement varies along the first coordinate at most half as fast as the
coordinate is injective. -/
theorem injective_push {d : (Fin 4 → ℝ) → ℝ}
    (h2 : ∀ y s, |d (y + s • (Pi.single 0 1 : Fin 4 → ℝ)) - d y| ≤ |s| / 2) :
    Function.Injective fun y => y + d y • (Pi.single 0 1 : Fin 4 → ℝ) := by
  intro y y' h
  have hi : ∀ i : Fin 4, i ≠ 0 → y i = y' i := fun i hi => by
    have := congrFun h i
    simpa [hi] using this
  have h0 : y 0 + d y = y' 0 + d y' := by
    have := congrFun h 0
    simpa using this
  have hy' : y' = y + (y' 0 - y 0) • (Pi.single 0 1 : Fin 4 → ℝ) := by
    funext i
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · simp [hi0, hi i hi0]
  have h2' := h2 y (y' 0 - y 0)
  rw [← hy'] at h2'
  have hs : y' 0 - y 0 = d y - d y' := by linarith
  have hle : |y' 0 - y 0| ≤ |y' 0 - y 0| / 2 := by
    calc |y' 0 - y 0| = |d y' - d y| := by rw [hs, abs_sub_comm]
      _ ≤ |y' 0 - y 0| / 2 := h2'
  have hz : |y' 0 - y 0| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  have hz' : y' 0 = y 0 := by linarith [abs_eq_zero.mp hz]
  funext i
  by_cases hi0 : i = 0
  · subst hi0
    exact hz'.symm
  · exact hi i hi0

/-- A continuous push whose displacement is bounded by `max 0 (1/2 - |y₀|) / 2` maps the boundary
of the cube onto itself. -/
theorem surjOn_push {d : (Fin 4 → ℝ) → ℝ} (h1 : Continuous d)
    (h3 : ∀ y, |d y| ≤ max 0 (1 / 2 - |y 0|) / 2) :
    SurjOn (fun y => y + d y • (Pi.single 0 1 : Fin 4 → ℝ)) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  have hbound : ∀ y, |d y| ≤ 1 / 4 := fun y => by
    have h3y := h3 y
    have : max 0 (1 / 2 - |y 0|) ≤ 1 / 2 := max_le (by norm_num) (by linarith [abs_nonneg (y 0)])
    linarith
  have hg : Continuous fun s : ℝ => s - d (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) :=
    continuous_id.sub (h1.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  have hmem : (0 : ℝ) ∈ Icc
      ((fun s : ℝ => s - d (z - s • (Pi.single 0 1 : Fin 4 → ℝ))) (-1 / 4))
      ((fun s : ℝ => s - d (z - s • (Pi.single 0 1 : Fin 4 → ℝ))) (1 / 4)) := by
    constructor
    · have := abs_le.mp (hbound (z - (-1 / 4 : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)))
      show (-1 / 4 : ℝ) - d (z - (-1 / 4 : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)) ≤ 0
      linarith
    · have := abs_le.mp (hbound (z - (1 / 4 : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)))
      show 0 ≤ (1 / 4 : ℝ) - d (z - (1 / 4 : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ))
      linarith
  obtain ⟨s, -, hgs⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    hg.continuousOn hmem
  have hds : d (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) = s := by
    have : s - d (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) = 0 := hgs
    linarith
  refine ⟨z - s • (Pi.single 0 1 : Fin 4 → ℝ), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    by_cases hs0 : s = 0
    · simpa [hs0] using hz
    · have hdy : d (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) ≠ 0 := by
        rw [hds]
        exact hs0
      obtain ⟨hlt, hle⟩ := abs_lt_of_push_ne_zero h3 hdy
      rw [hds] at hle
      obtain ⟨hz1, i, hi⟩ := (norm_eq_one_iff z).mp hz
      have hy0 : (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) 0 = z 0 - s := by simp
      have hyi : ∀ j : Fin 4, j ≠ 0 → (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) j = z j := by
        intro j hj
        simp [hj]
      rw [hy0] at hlt hle
      have hi0 : i ≠ 0 := by
        rintro rfl
        have := abs_add_le (z 0 - s) s
        rw [sub_add_cancel] at this
        linarith [abs_nonneg (z 0 - s)]
      refine (norm_eq_one_iff _).mpr ⟨fun j => ?_, i, ?_⟩
      · by_cases hj : j = 0
        · subst hj
          rw [hy0]
          linarith
        · rw [hyi j hj]
          exact hz1 j
      · rw [hyi i hi0]
        exact hi
  · show z - s • (Pi.single 0 1 : Fin 4 → ℝ) +
      d (z - s • (Pi.single 0 1 : Fin 4 → ℝ)) • (Pi.single 0 1 : Fin 4 → ℝ) = z
    rw [hds, sub_add_cancel]

/-- Changing the first argument of a minimum changes the minimum by no more. -/
theorem abs_min_sub_min_le_abs_left (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max a c b c
  simpa using h

/-- Changing the second argument of a minimum changes the minimum by no more. -/
theorem abs_min_sub_min_le_abs_right (a b c : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max c a c b
  simpa using h

/-- The displacement of the square push at the point `y` and the time `t`: half of the least of
`t`, `1/2 - max (|y₀|, |y₁|, |y₂|)` and `y₃`, and zero where this is negative. -/
noncomputable def squarePushDisplacement (p : (Fin 4 → ℝ) × ℝ) : ℝ :=
  max 0 (min (min p.2 (1 / 2 - max (max |p.1 0| |p.1 1|) |p.1 2|)) (p.1 3)) / 2

/-- The square push: at the time `t` the point `y` of `ℝ⁴` is moved along the first coordinate by
the amount `squarePushDisplacement (y, t)`. -/
noncomputable def squarePush (p : (Fin 4 → ℝ) × ℝ) : Fin 4 → ℝ :=
  p.1 + squarePushDisplacement p • (Pi.single 0 1 : Fin 4 → ℝ)

/-- The displacement of the square push is continuous. -/
theorem continuous_squarePushDisplacement : Continuous squarePushDisplacement := by
  unfold squarePushDisplacement
  fun_prop

/-- The square push is continuous. -/
theorem continuous_squarePush : Continuous squarePush :=
  continuous_fst.add (continuous_squarePushDisplacement.smul continuous_const)

/-- The displacement of the square push is bounded by `max 0 (1/2 - |y₀|) / 2`. -/
theorem abs_squarePushDisplacement_le (y : Fin 4 → ℝ) (t : ℝ) :
    |squarePushDisplacement (y, t)| ≤ max 0 (1 / 2 - |y 0|) / 2 := by
  unfold squarePushDisplacement
  rw [abs_of_nonneg (div_nonneg (le_max_left _ _) (by norm_num))]
  have h : min (min t (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3) ≤ 1 / 2 - |y 0| := by
    refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
    have : |y 0| ≤ max (max |y 0| |y 1|) |y 2| := le_max_of_le_left (le_max_left _ _)
    linarith
  have h2 := max_le_max (le_refl (0 : ℝ)) h
  linarith

/-- The displacement of the square push varies along the first coordinate at most half as fast as
the coordinate. -/
theorem abs_squarePushDisplacement_sub_le (y : Fin 4 → ℝ) (t s : ℝ) :
    |squarePushDisplacement (y + s • (Pi.single 0 1 : Fin 4 → ℝ), t) -
      squarePushDisplacement (y, t)| ≤ |s| / 2 := by
  unfold squarePushDisplacement
  simp only [push_apply_zero, push_apply_of_ne y s (show (1 : Fin 4) ≠ 0 by decide),
    push_apply_of_ne y s (show (2 : Fin 4) ≠ 0 by decide),
    push_apply_of_ne y s (show (3 : Fin 4) ≠ 0 by decide)]
  have e1 : abs (max (max |y 0 + s| |y 1|) |y 2| - max (max |y 0| |y 1|) |y 2|) ≤ |s| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
    have h := abs_abs_sub_abs_le (y 0 + s) (y 0)
    simpa using h
  have e2 : abs ((1 / 2 - max (max |y 0 + s| |y 1|) |y 2|) -
      (1 / 2 - max (max |y 0| |y 1|) |y 2|)) ≤ |s| := by
    rw [show (1 / 2 - max (max |y 0 + s| |y 1|) |y 2|) - (1 / 2 - max (max |y 0| |y 1|) |y 2|) =
      -(max (max |y 0 + s| |y 1|) |y 2| - max (max |y 0| |y 1|) |y 2|) by ring, abs_neg]
    exact e1
  have e3 := (abs_min_sub_min_le_abs_left
    (min t (1 / 2 - max (max |y 0 + s| |y 1|) |y 2|))
    (min t (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3)).trans
      ((abs_min_sub_min_le_abs_right _ _ t).trans e2)
  have e4 := (abs_max_sub_max_le_abs
    (min (min t (1 / 2 - max (max |y 0 + s| |y 1|) |y 2|)) (y 3))
    (min (min t (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3)) 0).trans e3
  rw [max_comm 0, max_comm 0, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right e4 (by norm_num)

/-- The square push is a selection among finitely many affine maps. -/
theorem isAffineSelectionOn_squarePush :
    PiecewiseLinear.IsAffineSelectionOn squarePush univ := by
  have hc : ∀ i : Fin 4, PiecewiseLinear.IsAffineSelectionOn
      (fun p : (Fin 4 → ℝ) × ℝ => p.1 i) univ := fun i =>
    PiecewiseLinear.isAffineSelectionOn_affine
      ((LinearMap.proj i : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).toAffineMap univ
  have ht : PiecewiseLinear.IsAffineSelectionOn (fun p : (Fin 4 → ℝ) × ℝ => p.2) univ :=
    PiecewiseLinear.isAffineSelectionOn_affine (LinearMap.snd ℝ (Fin 4 → ℝ) ℝ).toAffineMap univ
  have hfst : PiecewiseLinear.IsAffineSelectionOn (fun p : (Fin 4 → ℝ) × ℝ => p.1) univ :=
    PiecewiseLinear.isAffineSelectionOn_affine (LinearMap.fst ℝ (Fin 4 → ℝ) ℝ).toAffineMap univ
  have hM := ((hc 0).abs.max (hc 1).abs).max (hc 2).abs
  have hA := (PiecewiseLinear.isAffineSelectionOn_const (1 / 2 : ℝ) univ).sub hM
  have hm := (ht.min hA).min (hc 3)
  have hd := ((PiecewiseLinear.isAffineSelectionOn_const (0 : ℝ) univ).max hm).const_smul
    (1 / 2 : ℝ)
  refine (hfst.add (hd.smul_const (Pi.single 0 1 : Fin 4 → ℝ))).congr fun p _ => ?_
  unfold squarePush squarePushDisplacement
  rw [smul_eq_mul, div_eq_mul_inv, mul_comm, one_div]

/-- At every time the square push keeps the boundary of the cube. -/
theorem mapsTo_squarePush (t : ℝ) :
    MapsTo (fun y => squarePush (y, t)) (sphere 0 1) (sphere 0 1) :=
  mapsTo_push (d := fun y => squarePushDisplacement (y, t))
    fun y => abs_squarePushDisplacement_le y t

/-- At every time the square push is injective. -/
theorem injective_squarePush (t : ℝ) : Function.Injective fun y => squarePush (y, t) :=
  injective_push (d := fun y => squarePushDisplacement (y, t))
    fun y s => abs_squarePushDisplacement_sub_le y t s

/-- At every time the square push maps the boundary of the cube onto itself. -/
theorem surjOn_squarePush (t : ℝ) :
    SurjOn (fun y => squarePush (y, t)) (sphere 0 1) (sphere 0 1) :=
  surjOn_push (d := fun y => squarePushDisplacement (y, t))
    (continuous_squarePushDisplacement.comp (Continuous.prodMk_left t))
    fun y => abs_squarePushDisplacement_le y t

/-- At the time `0` the square push is the identity. -/
theorem squarePush_zero (y : Fin 4 → ℝ) : squarePush (y, 0) = y := by
  have h : squarePushDisplacement (y, 0) = 0 := by
    unfold squarePushDisplacement
    have : min (min (0 : ℝ) (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3) ≤ 0 :=
      (min_le_left _ _).trans (min_le_left _ _)
    show max 0 (min (min (0 : ℝ) (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3)) / 2 = 0
    rw [max_eq_left this, zero_div]
  unfold squarePush
  rw [h, zero_smul, add_zero]

/-- At the time `1` the square push translates the square of half side `1/4` around the centre of
the facet `y₃ = 1` by `1/8` along the first coordinate. -/
theorem squarePush_one_of_mem {y : Fin 4 → ℝ} (h3 : y 3 = 1) (h2 : y 2 = 0)
    (h : max |y 0| |y 1| = 1 / 4) :
    squarePush (y, 1) = y + (1 / 8 : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ) := by
  have hd : squarePushDisplacement (y, 1) = 1 / 8 := by
    unfold squarePushDisplacement
    show max 0 (min (min (1 : ℝ) (1 / 2 - max (max |y 0| |y 1|) |y 2|)) (y 3)) / 2 = 1 / 8
    rw [h, h2, h3, abs_zero]
    norm_num
  unfold squarePush
  rw [hd]

/-- At the time `1` the square push carries the square of half side `1/4` around the centre of the
facet `y₃ = 1` onto its translate by `1/8` along the first coordinate. -/
theorem image_squarePush_one :
    (fun y => squarePush (y, 1)) '' {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0| |y 1| = 1 / 4} =
      {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0 - 1 / 8| |y 1| = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨y, ⟨h3, h2, h⟩, rfl⟩
    show squarePush (y, 1) 3 = 1 ∧ squarePush (y, 1) 2 = 0 ∧
      max |squarePush (y, 1) 0 - 1 / 8| |squarePush (y, 1) 1| = 1 / 4
    rw [squarePush_one_of_mem h3 h2 h, push_apply_zero,
      push_apply_of_ne y _ (show (1 : Fin 4) ≠ 0 by decide),
      push_apply_of_ne y _ (show (2 : Fin 4) ≠ 0 by decide),
      push_apply_of_ne y _ (show (3 : Fin 4) ≠ 0 by decide), add_sub_cancel_right]
    exact ⟨h3, h2, h⟩
  · rintro ⟨h3, h2, h⟩
    have hy : z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ) ∈
        {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0| |y 1| = 1 / 4} := by
      show (z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)) 3 = 1 ∧
        (z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)) 2 = 0 ∧
        max |(z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)) 0|
          |(z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ)) 1| = 1 / 4
      rw [push_apply_zero, push_apply_of_ne z _ (show (1 : Fin 4) ≠ 0 by decide),
        push_apply_of_ne z _ (show (2 : Fin 4) ≠ 0 by decide),
        push_apply_of_ne z _ (show (3 : Fin 4) ≠ 0 by decide), ← sub_eq_add_neg]
      exact ⟨h3, h2, h⟩
    refine ⟨_, hy, ?_⟩
    show squarePush (z + (-(1 / 8) : ℝ) • (Pi.single 0 1 : Fin 4 → ℝ), 1) = z
    rw [squarePush_one_of_mem hy.1 hy.2.1 hy.2.2, add_assoc, ← add_smul]
    norm_num

/-- The square push keeps the boundary of the cube at all times. -/
theorem mapsTo_squarePush_prod :
    MapsTo squarePush (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (sphere 0 1) :=
  fun p hp => mapsTo_squarePush p.2 hp.1

/-- The family of maps of the round sphere induced by the square push is continuous. -/
theorem continuous_cubeLift_squarePush : Continuous (cubeLift squarePush) :=
  continuous_cubeLift continuous_squarePush.continuousOn mapsTo_squarePush_prod

/-- The family of maps of the round sphere induced by the square push reads on the cube as the
square push. -/
theorem cubeNormalize_cubeLift_squarePush
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval) :
    cubeNormalize (cubeLift squarePush p : EuclideanSpace ℝ (Fin 4)).ofLp =
      squarePush (cubeNormalize (p.1 : EuclideanSpace ℝ (Fin 4)).ofLp, (p.2 : ℝ)) :=
  cubeNormalize_cubeLift mapsTo_squarePush_prod p

/-- At every time the map of the round sphere induced by the square push is a homeomorphism. -/
theorem isHomeomorph_cubeLift_squarePush (t : unitInterval) :
    IsHomeomorph fun x => cubeLift squarePush (x, t) :=
  isHomeomorph_cubeLift continuous_squarePush.continuousOn mapsTo_squarePush_prod t
    (injective_squarePush t).injOn (surjOn_squarePush t)

/-- At the time `0` the map of the round sphere induced by the square push is the identity. -/
theorem cubeLift_squarePush_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cubeLift squarePush (x, 0) = x := by
  show roundNormalize (squarePush (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp,
    ((0 : unitInterval) : ℝ))) = x
  rw [Set.Icc.coe_zero, squarePush_zero, roundNormalize_cubeNormalize_coe]

/-- At the time `1` the map of the round sphere induced by the square push carries the subset
`x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4` onto the subset `x₂ = 0`, `x₃ > 0`,
`max (|x₀ - x₃ / 8|, |x₁|) = x₃ / 4`. -/
theorem image_cubeLift_squarePush_one :
    (fun x => cubeLift squarePush (x, 1)) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0 - x.1 3 / 8| |x.1 1| = x.1 3 / 4} := by
  have hs : {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4} ⊆
      sphere (0 : Fin 4 → ℝ) 1 := by
    simpa using facetSquare_subset_sphere (a := 0) (by norm_num)
  rw [sphereSquare_eq_preimage, sphereSquareShift_eq_preimage,
    image_cubeLift mapsTo_squarePush_prod 1 hs, Set.Icc.coe_one, image_squarePush_one]

/-! ### A push that is not piecewise linear -/

/-- A polygonal knot meets a set in finitely many points if every straight segment does. -/
theorem IsPolygonal.finite_inter {E : Type*} [AddCommGroup E] [Module ℝ E] {K C : Set E}
    (hK : IsPolygonal K) (hC : ∀ a b : E, (segment ℝ a b ∩ C).Finite) : (K ∩ C).Finite := by
  obtain ⟨n, v, rfl⟩ := hK.exists_eq_iUnion_segment
  rw [iUnion_inter]
  exact finite_iUnion fun i => hC _ _

/-- A straight segment of `ℝ⁴` meets the parabola `y₀ = 1/4 + 2 y₁²` of the plane `y₂ = 0`,
`y₃ = 1` in finitely many points: three different points of the parabola are not on a line. -/
theorem finite_segment_inter_parabola (a b : Fin 4 → ℝ) :
    (segment ℝ a b ∩ {y | y 3 = 1 ∧ y 2 = 0 ∧ y 0 = 1 / 4 + 2 * y 1 ^ 2}).Finite := by
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := (Set.not_finite.mp hinf : Set.Infinite _).exists_subset_card_eq 3
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ z ∈ ({p, q, r} : Finset (Fin 4 → ℝ)), ∃ θ : ℝ,
      z = a + θ • (b - a) ∧ z 3 = 1 ∧ z 2 = 0 ∧ z 0 = 1 / 4 + 2 * z 1 ^ 2 := by
    intro z hz
    obtain ⟨hseg, hC⟩ := hT hz
    rw [segment_eq_image'] at hseg
    obtain ⟨θ, -, rfl⟩ := hseg
    exact ⟨θ, rfl, hC⟩
  obtain ⟨θ₁, rfl, hp3, hp2, hp0⟩ := hmem p (by simp)
  obtain ⟨θ₂, rfl, hq3, hq2, hq0⟩ := hmem q (by simp)
  obtain ⟨θ₃, rfl, hr3, hr2, hr0⟩ := hmem r (by simp)
  have h12 : θ₁ ≠ θ₂ := fun h => hpq (by rw [h])
  have h13 : θ₁ ≠ θ₃ := fun h => hpr (by rw [h])
  have h23 : θ₂ ≠ θ₃ := fun h => hqr (by rw [h])
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hp3 hp2 hp0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hq3 hq2 hq0
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hr3 hr2 hr0
  have e12 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr h12
  have e13 : θ₁ - θ₃ ≠ 0 := sub_ne_zero.mpr h13
  have e23 : θ₂ - θ₃ ≠ 0 := sub_ne_zero.mpr h23
  -- the coordinates `2` and `3` of `b - a` vanish
  have d2 : b 2 - a 2 = 0 := by
    have : (θ₁ - θ₂) * (b 2 - a 2) = 0 := by linear_combination hp2 - hq2
    exact (mul_eq_zero.mp this).resolve_left e12
  have d3 : b 3 - a 3 = 0 := by
    have : (θ₁ - θ₂) * (b 3 - a 3) = 0 := by linear_combination hp3 - hq3
    exact (mul_eq_zero.mp this).resolve_left e12
  -- the quadratic equation in `θ` has three roots, so its leading coefficient vanishes
  have k12 : 2 * (b 1 - a 1) ^ 2 * (θ₁ + θ₂) + (4 * a 1 * (b 1 - a 1) - (b 0 - a 0)) = 0 := by
    have : (θ₁ - θ₂) *
        (2 * (b 1 - a 1) ^ 2 * (θ₁ + θ₂) + (4 * a 1 * (b 1 - a 1) - (b 0 - a 0))) = 0 := by
      linear_combination hq0 - hp0
    exact (mul_eq_zero.mp this).resolve_left e12
  have k13 : 2 * (b 1 - a 1) ^ 2 * (θ₁ + θ₃) + (4 * a 1 * (b 1 - a 1) - (b 0 - a 0)) = 0 := by
    have : (θ₁ - θ₃) *
        (2 * (b 1 - a 1) ^ 2 * (θ₁ + θ₃) + (4 * a 1 * (b 1 - a 1) - (b 0 - a 0))) = 0 := by
      linear_combination hr0 - hp0
    exact (mul_eq_zero.mp this).resolve_left e13
  have d1 : b 1 - a 1 = 0 := by
    have : (θ₂ - θ₃) * (2 * (b 1 - a 1) ^ 2) = 0 := by linear_combination k12 - k13
    have h2 := (mul_eq_zero.mp this).resolve_left e23
    have h3 : (b 1 - a 1) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  have d0 : b 0 - a 0 = 0 := by
    rw [d1] at k12
    linarith
  have hba : b - a = 0 := by
    funext i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact d3
  exact hpq (by rw [hba, smul_zero, smul_zero])

/-- The displacement of the bent push at the point `y` and the time `t`: that of the square push,
multiplied by `min 1 (16 y₁²)`. -/
noncomputable def bentPushDisplacement (p : (Fin 4 → ℝ) × ℝ) : ℝ :=
  squarePushDisplacement p * min 1 (16 * p.1 1 ^ 2)

/-- The bent push: at the time `t` the point `y` of `ℝ⁴` is moved along the first coordinate by
the amount `bentPushDisplacement (y, t)`.  It is continuous but not piecewise linear. -/
noncomputable def bentPush (p : (Fin 4 → ℝ) × ℝ) : Fin 4 → ℝ :=
  p.1 + bentPushDisplacement p • (Pi.single 0 1 : Fin 4 → ℝ)

/-- The displacement of the bent push is continuous. -/
theorem continuous_bentPushDisplacement : Continuous bentPushDisplacement := by
  unfold bentPushDisplacement
  exact continuous_squarePushDisplacement.mul (by fun_prop)

/-- The bent push is continuous. -/
theorem continuous_bentPush : Continuous bentPush :=
  continuous_fst.add (continuous_bentPushDisplacement.smul continuous_const)

/-- The factor `min 1 (16 s²)` lies between `0` and `1`. -/
theorem abs_min_one_le (s : ℝ) : |min 1 (16 * s ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one (by positivity))]
  exact min_le_left _ _

/-- The displacement of the bent push is bounded by `max 0 (1/2 - |y₀|) / 2`. -/
theorem abs_bentPushDisplacement_le (y : Fin 4 → ℝ) (t : ℝ) :
    |bentPushDisplacement (y, t)| ≤ max 0 (1 / 2 - |y 0|) / 2 := by
  unfold bentPushDisplacement
  rw [abs_mul]
  calc |squarePushDisplacement (y, t)| * |min 1 (16 * y 1 ^ 2)|
      ≤ |squarePushDisplacement (y, t)| * 1 :=
        mul_le_mul_of_nonneg_left (abs_min_one_le _) (abs_nonneg _)
    _ = |squarePushDisplacement (y, t)| := mul_one _
    _ ≤ max 0 (1 / 2 - |y 0|) / 2 := abs_squarePushDisplacement_le y t

/-- The displacement of the bent push varies along the first coordinate at most half as fast as
the coordinate. -/
theorem abs_bentPushDisplacement_sub_le (y : Fin 4 → ℝ) (t s : ℝ) :
    |bentPushDisplacement (y + s • (Pi.single 0 1 : Fin 4 → ℝ), t) -
      bentPushDisplacement (y, t)| ≤ |s| / 2 := by
  unfold bentPushDisplacement
  simp only [push_apply_of_ne y s (show (1 : Fin 4) ≠ 0 by decide)]
  rw [← sub_mul, abs_mul]
  calc |squarePushDisplacement (y + s • (Pi.single 0 1 : Fin 4 → ℝ), t) -
        squarePushDisplacement (y, t)| * |min 1 (16 * y 1 ^ 2)|
      ≤ |squarePushDisplacement (y + s • (Pi.single 0 1 : Fin 4 → ℝ), t) -
        squarePushDisplacement (y, t)| * 1 :=
        mul_le_mul_of_nonneg_left (abs_min_one_le _) (abs_nonneg _)
    _ = |squarePushDisplacement (y + s • (Pi.single 0 1 : Fin 4 → ℝ), t) -
        squarePushDisplacement (y, t)| := mul_one _
    _ ≤ |s| / 2 := abs_squarePushDisplacement_sub_le y t s

/-- The bent push keeps the boundary of the cube at all times. -/
theorem mapsTo_bentPush_prod :
    MapsTo bentPush (sphere (0 : Fin 4 → ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (sphere 0 1) :=
  fun p hp => mapsTo_push (d := fun y => bentPushDisplacement (y, p.2))
    (fun y => abs_bentPushDisplacement_le y p.2) hp.1

/-- The family of maps of the round sphere induced by the bent push is continuous. -/
theorem continuous_cubeLift_bentPush : Continuous (cubeLift bentPush) :=
  continuous_cubeLift continuous_bentPush.continuousOn mapsTo_bentPush_prod

/-- At every time the map of the round sphere induced by the bent push is a homeomorphism. -/
theorem isHomeomorph_cubeLift_bentPush (t : unitInterval) :
    IsHomeomorph fun x => cubeLift bentPush (x, t) :=
  isHomeomorph_cubeLift continuous_bentPush.continuousOn mapsTo_bentPush_prod t
    (injective_push (d := fun y => bentPushDisplacement (y, t))
      fun y s => abs_bentPushDisplacement_sub_le y t s).injOn
    (surjOn_push (d := fun y => bentPushDisplacement (y, t))
      (continuous_bentPushDisplacement.comp (Continuous.prodMk_left (t : ℝ)))
      fun y => abs_bentPushDisplacement_le y t)

/-- At the time `0` the map of the round sphere induced by the bent push is the identity. -/
theorem cubeLift_bentPush_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cubeLift bentPush (x, 0) = x := by
  have h : ∀ y : Fin 4 → ℝ, bentPush (y, 0) = y := by
    intro y
    have h0 : squarePush (y, 0) = y := squarePush_zero y
    have hd : squarePushDisplacement (y, 0) = 0 := by
      have h1 := congrFun h0 0
      unfold squarePush at h1
      simpa using h1
    unfold bentPush bentPushDisplacement
    rw [hd, zero_mul, zero_smul, add_zero]
  show roundNormalize (bentPush (cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp,
    ((0 : unitInterval) : ℝ))) = x
  rw [Set.Icc.coe_zero, h, roundNormalize_cubeNormalize_coe]

/-- At the time `1` the bent push moves the point `(1/4, s, 0, 1)` of the square of half side
`1/4` around the centre of the facet `y₃ = 1` to the point `(1/4 + 2 s², s, 0, 1)` of a
parabola. -/
theorem bentPush_one_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 4) :
    bentPush (![1 / 4, s, 0, 1], 1) = ![1 / 4 + 2 * s ^ 2, s, 0, 1] := by
  have hd : squarePushDisplacement (![1 / 4, s, 0, 1], 1) = 1 / 8 := by
    unfold squarePushDisplacement
    show max 0 (min (min (1 : ℝ) (1 / 2 - max (max |(1 / 4 : ℝ)| |s|) |(0 : ℝ)|)) 1) / 2 = 1 / 8
    rw [abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), max_eq_left hs]
    norm_num
  have hs2 : 16 * s ^ 2 ≤ 1 := by
    have h1 : s ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    linarith
  have hb : bentPushDisplacement (![1 / 4, s, 0, 1], 1) = 2 * s ^ 2 := by
    unfold bentPushDisplacement
    rw [hd]
    show 1 / 8 * min 1 (16 * s ^ 2) = 2 * s ^ 2
    rw [min_eq_right hs2]
    ring
  unfold bentPush
  rw [hb]
  funext i
  fin_cases i <;> simp

/-- The image at the time `1` under the bent push of the square of half side `1/4` around the
centre of the facet `y₃ = 1` is not a polygonal knot: it contains an arc of a parabola. -/
theorem not_isPolygonal_image_bentPush_one :
    ¬ IsPolygonal ((fun y => bentPush (y, 1)) ''
      {y : Fin 4 → ℝ | y 3 = 1 ∧ y 2 = 0 ∧ max |y 0| |y 1| = 1 / 4}) := by
  intro hpoly
  have hfin := hpoly.finite_inter finite_segment_inter_parabola
  have hinj : InjOn (fun s : ℝ => (![1 / 4 + 2 * s ^ 2, s, 0, 1] : Fin 4 → ℝ))
      (Icc (0 : ℝ) (1 / 4)) := by
    intro s _ s' _ h
    have := congrFun h 1
    simpa using this
  refine ((Icc_infinite (by norm_num : (0 : ℝ) < 1 / 4)).image hinj).mono ?_ hfin
  rintro _ ⟨s, hs, rfl⟩
  have habs : |s| ≤ 1 / 4 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  refine ⟨⟨![1 / 4, s, 0, 1], ⟨by simp, by simp, ?_⟩, bentPush_one_of_abs_le habs⟩, by simp,
    by simp, by simp⟩
  show max |(1 / 4 : ℝ)| |s| = 1 / 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), max_eq_left habs]

/-- The map of the round sphere induced by the bent push at the time `1` carries the subset
`x₂ = 0`, `x₃ > 0`, `max (|x₀|, |x₁|) = x₃ / 4`, whose projection to the cube is a square, onto a
subset whose projection to the cube is not a polygonal knot. -/
theorem not_isPolygonal_image_cubeNormalize_image_cubeLift_bentPush :
    ¬ IsPolygonal ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) ''
        ((fun x => cubeLift bentPush (x, 1)) ''
          {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
            x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4})) := by
  have hs : {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4} ⊆
      sphere (0 : Fin 4 → ℝ) 1 := by
    simpa using facetSquare_subset_sphere (a := 0) (by norm_num)
  have hs' : (fun y => bentPush (y, ((1 : unitInterval) : ℝ))) ''
      {z : Fin 4 → ℝ | z 3 = 1 ∧ z 2 = 0 ∧ max |z 0| |z 1| = 1 / 4} ⊆
      sphere (0 : Fin 4 → ℝ) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact mapsTo_bentPush_prod (x := (y, ((1 : unitInterval) : ℝ))) ⟨hs hy, by simp⟩
  rw [sphereSquare_eq_preimage, image_cubeLift mapsTo_bentPush_prod 1 hs,
    image_cubeNormalize_preimage hs', Set.Icc.coe_one]
  exact not_isPolygonal_image_bentPush_one

end Knot
