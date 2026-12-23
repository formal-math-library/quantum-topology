import Canon.Lemmas.RiemannSurface.SphereDiscs

/-!
# A shear of the Riemann sphere between two annuli

Of the four unit discs around `0`, `3`, `6`, `9` of `SphereFourDiscs.fourDiscs`, the two around
`0` and `3` leave an annulus of the Riemann sphere, and the two around `0` and `6` leave another
one.  The shear `x + i y ↦ s(x) + i y`, where `s` is the identity up to `3 / 2` and the
translation by `3` from `2` on, is a homeomorphism of the sphere that carries the first annulus
onto the second, and the disc left by the disc around `3` onto the disc left by the disc around
`6`.  It is not holomorphic.
-/

open Set OnePoint Filter
open scoped Topology

noncomputable section

namespace SphereFourDiscs

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The shear of the real line: the identity up to `3 / 2`, the translation by `3` from `2`
on, and affine of slope `7` between them. -/
def shear (x : ℝ) : ℝ := x + 3 * max 0 (min 1 (2 * x - 3))

/-- Up to `3 / 2` the shear is the identity. -/
theorem shear_of_le {x : ℝ} (h : x ≤ 3 / 2) : shear x = x := by
  have h0 : max 0 (min 1 (2 * x - 3)) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [shear, h0, mul_zero, add_zero]

/-- From `2` on the shear is the translation by `3`. -/
theorem shear_of_ge {x : ℝ} (h : 2 ≤ x) : shear x = x + 3 := by
  have h1 : max 0 (min 1 (2 * x - 3)) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [shear, h1, mul_one]

/-- The shear is strictly increasing. -/
theorem strictMono_shear : StrictMono shear := by
  intro x y hxy
  have h : max 0 (min 1 (2 * x - 3)) ≤ max 0 (min 1 (2 * y - 3)) :=
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  unfold shear
  linarith

/-- The shear is continuous. -/
theorem continuous_shear : Continuous shear := by
  unfold shear
  fun_prop

/-- The shear moves no point to the left. -/
theorem le_shear (x : ℝ) : x ≤ shear x := by
  have h : 0 ≤ max 0 (min 1 (2 * x - 3)) := le_max_left _ _
  unfold shear
  linarith

/-- The shear moves no point further than `3`. -/
theorem shear_le (x : ℝ) : shear x ≤ x + 3 := by
  have h : max 0 (min 1 (2 * x - 3)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold shear
  linarith

/-- The shear is onto. -/
theorem surjective_shear : Function.Surjective shear :=
  continuous_shear.surjective (tendsto_atTop_mono le_shear tendsto_id)
    (tendsto_atBot_mono shear_le (tendsto_atBot_add_const_right _ 3 tendsto_id))

/-- The shear of the plane in the real direction, `x + i y ↦ shear x + i y`: a homeomorphism. -/
def planeShear : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((((strictMono_shear.orderIsoOfSurjective shear surjective_shear).toHomeomorph).prodCongr
      (Homeomorph.refl ℝ)).trans Complex.equivRealProdCLM.toHomeomorph.symm)

/-- The shear of the plane moves the real part by `shear` and keeps the imaginary part. -/
theorem planeShear_apply (z : ℂ) : planeShear z = ⟨shear z.re, z.im⟩ :=
  rfl

/-- On the half plane `re z ≤ 3 / 2` the shear of the plane is the identity. -/
theorem planeShear_of_re_le {z : ℂ} (h : z.re ≤ 3 / 2) : planeShear z = z := by
  rw [planeShear_apply, shear_of_le h]

/-- On the half plane `2 ≤ re z` the shear of the plane is the translation by `3`. -/
theorem planeShear_of_le_re {z : ℂ} (h : 2 ≤ z.re) : planeShear z = z + 3 := by
  rw [planeShear_apply, shear_of_ge h]
  apply Complex.ext <;> simp

/-- The shear of the Riemann sphere: the shear of the plane, fixing the point at infinity. -/
def sphereShear : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  planeShear.onePointCongr

/-- On the plane the shear of the sphere is the shear of the plane. -/
theorem sphereShear_coe (z : ℂ) :
    sphereShear (z : OnePoint ℂ) = ((planeShear z : ℂ) : OnePoint ℂ) :=
  rfl

/-- The two discs around `0` and `3`. -/
def nearHoles : Fin 2 ↪ Fin 4 :=
  Fin.castLEEmb (by norm_num)

/-- The two discs around `0` and `6`. -/
def farHoles : Fin 2 ↪ Fin 4 :=
  ⟨![0, 2], by decide⟩

/-- A point of the plane lies on the surface left by some of the four discs exactly when it is
at distance at least `1` from their centres. -/
theorem coe_mem_surface_comapEmbedding_iff {m : ℕ} (e : Fin m ↪ Fin 4) (z : ℂ) :
    (z : OnePoint ℂ) ∈ (fourDiscs.comapEmbedding e).surface ↔ ∀ i, 1 ≤ ‖z - centre (e i)‖ := by
  refine forall_congr' fun i => ?_
  show (z : OnePoint ℂ) ∉ (shiftChart (centre (e i))).symm '' Metric.ball 0 1 ↔ _
  rw [← not_lt, not_iff_not]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [shiftChart_symm_apply] at h
    have h' : w + centre (e i) = z := OnePoint.coe_injective h
    rw [← h', add_sub_cancel_right]
    simpa using hw
  · intro h
    refine ⟨z - centre (e i), by simpa using h, ?_⟩
    rw [shiftChart_symm_apply, sub_add_cancel]

/-- The point at infinity lies on the surface left by some of the four discs. -/
theorem infty_mem_surface_comapEmbedding {m : ℕ} (e : Fin m ↪ Fin 4) :
    (∞ : OnePoint ℂ) ∈ (fourDiscs.comapEmbedding e).surface := by
  rintro i ⟨w, -, h⟩
  have h' : (shiftChart (centre (e i))).symm w = ∞ := h
  rw [shiftChart_symm_apply] at h'
  exact OnePoint.coe_ne_infty _ h'

/-- The annulus left by the discs around `0` and `3`: the points of the plane at distance at
least `1` from `0` and from `3`, and the point at infinity. -/
theorem coe_mem_surface_nearHoles_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ (fourDiscs.comapEmbedding nearHoles).surface ↔
      1 ≤ ‖z‖ ∧ 1 ≤ ‖z - 3‖ := by
  rw [coe_mem_surface_comapEmbedding_iff, Fin.forall_fin_two]
  have h0 : centre (nearHoles 0) = 0 := centre_zero
  have h1 : centre (nearHoles 1) = 3 := centre_one
  rw [h0, h1, sub_zero]

/-- The annulus left by the discs around `0` and `6`: the points of the plane at distance at
least `1` from `0` and from `6`, and the point at infinity. -/
theorem coe_mem_surface_farHoles_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ (fourDiscs.comapEmbedding farHoles).surface ↔
      1 ≤ ‖z‖ ∧ 1 ≤ ‖z - 6‖ := by
  rw [coe_mem_surface_comapEmbedding_iff, Fin.forall_fin_two]
  have h0 : centre (farHoles 0) = 0 := centre_zero
  have h1 : centre (farHoles 1) = 6 := centre_two
  rw [h0, h1, sub_zero]

/-- A point of the open unit disc has real part less than `1`. -/
theorem re_lt_of_norm_lt {z : ℂ} (h : ‖z‖ < 1) : z.re < 1 :=
  (le_abs_self _).trans_lt ((Complex.abs_re_le_norm z).trans_lt h)

/-- A point of the open unit disc around the real number `c` has real part greater than
`c - 1`. -/
theorem lt_re_of_norm_sub_lt {z : ℂ} {c : ℝ} (h : ‖z - c‖ < 1) : c - 1 < z.re := by
  have h2 := (Complex.abs_re_le_norm (z - c)).trans_lt h
  have h3 : (z - (c : ℂ)).re = z.re - c := by simp
  rw [h3] at h2
  linarith [abs_lt.1 h2]

/-- The shear carries the points at distance at least `1` from `3` to points at distance at
least `1` from `6`. -/
theorem one_le_norm_planeShear_sub_six {z : ℂ} (hz : 1 ≤ ‖z - 3‖) : 1 ≤ ‖planeShear z - 6‖ := by
  by_contra h
  rw [not_le] at h
  have h5 : (6 : ℝ) - 1 < (planeShear z).re :=
    lt_re_of_norm_sub_lt (c := 6) (by simpa using h)
  have h2 : 2 ≤ z.re := by
    by_contra h2
    rw [not_le] at h2
    have h3 := strictMono_shear h2
    rw [shear_of_ge le_rfl] at h3
    rw [planeShear_apply] at h5
    simp only at h5
    linarith
  rw [planeShear_of_le_re h2] at h
  have h6 : z + 3 - 6 = z - 3 := by ring
  rw [h6] at h
  linarith

/-- The points that the shear carries to distance at least `1` from `6` are at distance at
least `1` from `3`. -/
theorem one_le_norm_sub_three {z : ℂ} (hz : 1 ≤ ‖planeShear z - 6‖) : 1 ≤ ‖z - 3‖ := by
  by_contra h
  rw [not_le] at h
  have h2 : (3 : ℝ) - 1 < z.re := lt_re_of_norm_sub_lt (c := 3) (by simpa using h)
  rw [planeShear_of_le_re (by linarith)] at hz
  have h6 : z + 3 - 6 = z - 3 := by ring
  rw [h6] at hz
  linarith

/-- The shear carries the annulus left by the discs around `0` and `3` into the annulus left by
the discs around `0` and `6`. -/
theorem mapsTo_sphereShear :
    MapsTo sphereShear (fourDiscs.comapEmbedding nearHoles).surface
      (fourDiscs.comapEmbedding farHoles).surface := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact infty_mem_surface_comapEmbedding _
  | coe z =>
    rw [coe_mem_surface_nearHoles_iff] at hx
    rw [sphereShear_coe, coe_mem_surface_farHoles_iff]
    constructor
    · by_contra h
      rw [not_le] at h
      have h1 : z.re < 1 :=
        (le_shear z.re).trans_lt (by simpa [planeShear_apply] using re_lt_of_norm_lt h)
      rw [planeShear_of_re_le (by linarith)] at h
      linarith [hx.1]
    · exact one_le_norm_planeShear_sub_six hx.2

/-- The inverse of the shear carries the annulus left by the discs around `0` and `6` into the
annulus left by the discs around `0` and `3`. -/
theorem mapsTo_sphereShear_symm :
    MapsTo sphereShear.symm (fourDiscs.comapEmbedding farHoles).surface
      (fourDiscs.comapEmbedding nearHoles).surface := by
  intro y hy
  obtain ⟨x, rfl⟩ := sphereShear.surjective y
  rw [Homeomorph.symm_apply_apply]
  induction x using OnePoint.rec with
  | infty => exact infty_mem_surface_comapEmbedding _
  | coe z =>
    rw [sphereShear_coe, coe_mem_surface_farHoles_iff] at hy
    rw [coe_mem_surface_nearHoles_iff]
    constructor
    · by_contra h
      rw [not_le] at h
      have h1 : z.re < 1 := re_lt_of_norm_lt h
      rw [planeShear_of_re_le (by linarith)] at hy
      linarith [hy.1]
    · exact one_le_norm_sub_three hy.2

/-- The shear is a bijection of the annulus left by the discs around `0` and `3` onto the
annulus left by the discs around `0` and `6`. -/
theorem bijOn_sphereShear :
    BijOn sphereShear (fourDiscs.comapEmbedding nearHoles).surface
      (fourDiscs.comapEmbedding farHoles).surface :=
  ⟨mapsTo_sphereShear, sphereShear.injective.injOn, fun y hy =>
    ⟨sphereShear.symm y, mapsTo_sphereShear_symm hy, sphereShear.apply_symm_apply y⟩⟩

/-- The disc around `3`. -/
def midHole : Fin 1 ↪ Fin 4 :=
  ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩

/-- The disc of the sphere left by the disc around `3`: the points of the plane at distance at
least `1` from `3`, and the point at infinity. -/
theorem coe_mem_surface_midHole_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ (fourDiscs.comapEmbedding midHole).surface ↔ 1 ≤ ‖z - 3‖ := by
  rw [coe_mem_surface_comapEmbedding_iff, Fin.forall_fin_one]
  have h0 : centre (midHole 0) = 3 := centre_one
  rw [h0]

/-- The disc of the sphere left by the disc around `6`: the points of the plane at distance at
least `1` from `6`, and the point at infinity. -/
theorem coe_mem_surface_oneDisc_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ oneDisc.surface ↔ 1 ≤ ‖z - 6‖ := by
  rw [oneDisc, coe_mem_surface_comapEmbedding_iff, Fin.forall_fin_one]
  have h0 : centre ((⟨fun _ => 2, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 4) 0) = 6 :=
    centre_two
  rw [h0]

/-- The shear is a bijection of the disc left by the disc around `3` onto the disc left by the
disc around `6`. -/
theorem bijOn_sphereShear_oneDisc :
    BijOn sphereShear (fourDiscs.comapEmbedding midHole).surface oneDisc.surface := by
  refine ⟨fun x hx => ?_, sphereShear.injective.injOn, fun y hy => ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact infty_mem_surface_comapEmbedding _
    | coe z =>
      rw [coe_mem_surface_midHole_iff] at hx
      rw [sphereShear_coe, coe_mem_surface_oneDisc_iff]
      exact one_le_norm_planeShear_sub_six hx
  · obtain ⟨x, rfl⟩ := sphereShear.surjective y
    refine ⟨x, ?_, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact infty_mem_surface_comapEmbedding _
    | coe z =>
      rw [sphereShear_coe, coe_mem_surface_oneDisc_iff] at hy
      rw [coe_mem_surface_midHole_iff]
      exact one_le_norm_sub_three hy

end SphereFourDiscs
