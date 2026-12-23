/-
The loop round a puncture of the sphere with three punctures, and the knot over it.
-/
import Canon.Lemmas.Surface.IdealRealization.CurveChart
import Canon.Lemmas.Teichmuller.CuspArc
import Canon.Lemmas.Teichmuller.SphereCircle

/-!
# The loop round a puncture of the sphere with three punctures

The sphere with three punctures is glued from two ideal triangles along their three sides, and
its complete hyperbolic structure is the quotient of the upper half-plane by the level two group
(`Hyperbolic.Pleated.sphereProj`).  The curve `Teichmuller.cuspCurve` of the upper half-plane,
which the translation `z ↦ z + 2` moves along itself, projects to a closed curve that goes once
round the puncture at the vertex `2` of the triangles: during the first half of each period it
runs in the face `0`, during the second half in the face `1`, and it crosses two edges.  In the
barycentric coordinates of each face it is the arc `(α, β, 1 - α - β)` of
`Teichmuller.cuspAl`, `Teichmuller.cuspBe`, so that in the charts of the atlas, in the interior
of a face and around an edge, it is given by one formula, a smooth curve with non-vanishing
velocity.

## Main statements

* `Teichmuller.cuspLoop`, `Teichmuller.cuspLoop_of_le`, `Teichmuller.cuspLoop_of_ge`: the loop
  and its points in the two faces.
* `Teichmuller.contMDiff_cuspLoop`, `Teichmuller.mfderiv_cuspLoop_ne_zero`: the loop is a smooth
  immersed curve of the surface.
* `Teichmuller.exists_int_of_cuspLoop_eq`: the loop is run once.
* `Teichmuller.cuspKnot`, `Teichmuller.isVerticalKnot_cuspKnot`: the knot with vertical framing
  over the loop.
* `Teichmuller.isHolonomyLift_cuspLoop`: the canonical lift of the holonomy of the complete
  structure along the loop is the matrix of the translation by `2`.
-/

open UpperHalfPlane Topology Set
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

open Hyperbolic.Pleated Surface Surface.IdealRealization FareySet.Modular

/-- The point of the plane of the ideal triangle with the barycentric coordinates
`(α, β, 1 - α - β)` of the arc round the vertex `2`, for the weights `α = cuspAl u` and
`β = cuspBe u`. -/
noncomputable def cuspPoint (u : ℝ) : Fin 3 → ℝ :=
  ![cuspAl u, cuspBe u, 1 - cuspAl u - cuspBe u]

/-- For `0 ≤ u ≤ 1` the point of the arc belongs to the ideal triangle. -/
theorem cuspPoint_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : cuspPoint u ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  have ha := cuspAl_nonneg h0 h1
  have hb := cuspBe_nonneg h0 h1
  have hs := half_le_cuspAl_add h0 h1
  have hs1 := cuspAl_add_lt_one u
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [cuspPoint] <;> linarith
  · simp [cuspPoint]
  · fin_cases i <;> simp [cuspPoint] <;> intro h <;> linarith

/-- The chart of the tile `i` sends the point of the triangle to the point of the arc, moved to
the tile. -/
theorem coe_tileChart_cuspPoint (i : Fin 2) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ((tileChart i ⟨cuspPoint u, cuspPoint_mem h0 h1⟩ : ℍ) : ℂ) = cuspArc u - ((i : ℕ) : ℂ) := by
  have hs := half_le_cuspAl_add h0 h1
  have hq := cuspAl_sq_add u
  have e0 : cuspPoint u 0 = cuspAl u := rfl
  have e1 : cuspPoint u 1 = cuspBe u := rfl
  have e2 : cuspPoint u 2 = 1 - cuspAl u - cuspBe u := rfl
  have hne : (cuspAl u : ℂ) + (cuspBe u : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : cuspAl u + cuspBe u ≠ 0)
  rw [coe_tileChart]
  simp only [e0, e1, e2]
  have e : cuspAl u * cuspBe u + cuspBe u * (1 - cuspAl u - cuspBe u) +
      (1 - cuspAl u - cuspBe u) * cuspAl u = cuspAl u + cuspBe u - 1 / 4 := by
    linear_combination -hq
  rw [e, cuspArc, cuspX, cuspY]
  push_cast
  field_simp
  ring

/-! ### The loop -/

/-- The loop round the puncture at the vertex `2`: the projection of the curve of the upper
half-plane. -/
noncomputable def cuspLoop (t : ℝ) : IdealRealization sphereSide :=
  sphereProj (cuspCurve t)

/-- The powers of the translation of the level two group act by `z ↦ z + 2 n`. -/
theorem coe_translation_zpow_smul (n : ℤ) (z : ℍ) :
    ((translation ^ n • z : ℍ) : ℂ) = (z : ℂ) + 2 * n := by
  obtain ⟨h1, h2⟩ := translation_zpow_smul n z
  apply Complex.ext
  · change (translation ^ n • z).re = _
    rw [h1]
    simp
  · change (translation ^ n • z).im = _
    rw [h2]
    simp

/-- A point and its translates by the even integers have the same image in the sphere with
three punctures. -/
theorem sphereProj_translation_zpow_smul (n : ℤ) (z : ℍ) :
    sphereProj (translation ^ n • z) = sphereProj z :=
  sphereProjFun_smul ⟨translation ^ n, Subgroup.zpow_mem _ translation_mem n⟩ z

/-- During the first half of each period the curve is above the tile `0`, moved by a
translation. -/
theorem cuspCurve_of_le (n : ℤ) {t : ℝ} (h0 : (n : ℝ) ≤ t) (h1 : t ≤ n + 1 / 2) :
    cuspCurve t = translation ^ n • tileChart 0
      ⟨cuspPoint (2 * (t - n)), cuspPoint_mem (by linarith) (by linarith)⟩ := by
  apply UpperHalfPlane.ext
  rw [coe_translation_zpow_smul, coe_tileChart_cuspPoint, cuspCurve_coe,
    cuspPath_of_mem (2 * n) (by push_cast; linarith) (by push_cast; linarith)]
  · have e : 2 * t - ((2 * n : ℤ) : ℝ) = 2 * (t - n) := by push_cast; ring
    rw [e]
    simp only [Fin.val_zero, Nat.cast_zero]
    push_cast
    ring
  · linarith
  · linarith

/-- During the second half of each period the curve is above the tile `1`, moved by a
translation. -/
theorem cuspCurve_of_ge (n : ℤ) {t : ℝ} (h0 : (n : ℝ) + 1 / 2 ≤ t) (h1 : t ≤ n + 1) :
    cuspCurve t = translation ^ (n + 1) • tileChart 1
      ⟨cuspPoint (2 * (t - n) - 1), cuspPoint_mem (by linarith) (by linarith)⟩ := by
  apply UpperHalfPlane.ext
  rw [coe_translation_zpow_smul, coe_tileChart_cuspPoint, cuspCurve_coe,
    cuspPath_of_mem (2 * n + 1) (by push_cast; linarith) (by push_cast; linarith)]
  · have e : 2 * t - ((2 * n + 1 : ℤ) : ℝ) = 2 * (t - n) - 1 := by push_cast; ring
    rw [e]
    simp only [Fin.val_one, Nat.cast_one]
    push_cast
    ring
  · linarith
  · linarith

/-- The first half of the loop: between the times `n` and `n + 1 / 2` the loop runs in the face
`0`. -/
theorem cuspLoop_of_le (n : ℤ) {t : ℝ} (h0 : (n : ℝ) ≤ t) (h1 : t ≤ n + 1 / 2) :
    cuspLoop t = mkOfPlane sphereSide 0 (cuspPoint (2 * (t - n))) := by
  rw [cuspLoop, cuspCurve_of_le n h0 h1, sphereProj_translation_zpow_smul,
    mkOfPlane_of_mem 0 (cuspPoint_mem (by linarith) (by linarith))]
  exact sphereProjFun_tileChart 0 _

/-- The second half of the loop: between the times `n + 1 / 2` and `n + 1` the loop runs in the
face `1`. -/
theorem cuspLoop_of_ge (n : ℤ) {t : ℝ} (h0 : (n : ℝ) + 1 / 2 ≤ t) (h1 : t ≤ n + 1) :
    cuspLoop t = mkOfPlane sphereSide 1 (cuspPoint (2 * (t - n) - 1)) := by
  rw [cuspLoop, cuspCurve_of_ge n h0 h1, sphereProj_translation_zpow_smul,
    mkOfPlane_of_mem 1 (cuspPoint_mem (by linarith) (by linarith))]
  exact sphereProjFun_tileChart 1 _

/-- The loop is closed, with the period `1`. -/
theorem periodic_cuspLoop : Function.Periodic cuspLoop 1 := by
  intro t
  have h := cuspCurve_add_one t
  have e : cuspCurve (t + 1) = translation ^ (1 : ℤ) • cuspCurve t := by
    apply UpperHalfPlane.ext
    rw [coe_translation_zpow_smul, h, trans_smul_coe]
    norm_num
  rw [cuspLoop, e, sphereProj_translation_zpow_smul, cuspLoop]

/-- The loop is continuous. -/
theorem continuous_cuspLoop : Continuous cuspLoop :=
  sphereProj.continuous.comp continuous_cuspCurve

/-! ### The loop in the charts -/

/-- In the first half of the arc the nearest side of the triangle is the side `2`, where the
arc starts. -/
theorem cuspPoint_nearSide_two {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 / 2) :
    NearSide (cuspPoint u) 2 := by
  have hb := cuspBe_nonneg h0 (by linarith)
  have hlt := cuspBe_lt_cuspAl h0 h1
  have h2 := cuspAl_add_two_mul_lt_one (cuspAl_sq_add u) hb hlt.le
  constructor
  · change cuspBe u < 1 - cuspAl u - cuspBe u
    linarith
  · exact hlt

/-- In the second half of the arc the nearest side of the triangle is the side `1`, where the
arc ends. -/
theorem cuspPoint_nearSide_one {u : ℝ} (h0 : 1 / 2 < u) (h1 : u ≤ 1) :
    NearSide (cuspPoint u) 1 := by
  have ha := cuspAl_nonneg (by linarith) h1
  have hlt := cuspAl_lt_cuspBe h0 h1
  have hq := cuspAl_sq_add u
  have h2 := cuspAl_add_two_mul_lt_one (a := cuspBe u) (b := cuspAl u) (by linarith) ha hlt.le
  constructor
  · exact hlt
  · change cuspAl u < 1 - cuspAl u - cuspBe u
    linarith

/-- Between its ends the arc is in the interior of the triangle. -/
theorem cuspPoint_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (i : Fin 3) : 0 < cuspPoint u i := by
  have ha := cuspAl_pos h0.le h1
  have hb := cuspBe_pos h0 h1.le
  have hs := cuspAl_add_lt_one u
  fin_cases i
  · exact ha
  · exact hb
  · change 0 < 1 - cuspAl u - cuspBe u
    linarith

/-- Between the times `n` and `n + 1 / 2` the loop is in the interior of the face `0`. -/
theorem cuspLoop_faceChart_zero (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (n : ℝ) (n + 1 / 2)) :
    cuspLoop t ∈ (faceChart sideLeTwo_sphereSide 0).source ∧
      (faceChart sideLeTwo_sphereSide 0 (cuspLoop t)).1 =
        !₂[1, 0] + cuspAl (2 * t - 2 * n) • !₂[-1, 0] + cuspBe (2 * t - 2 * n) • !₂[-1, -1] := by
  have e : 2 * (t - n) = 2 * t - 2 * n := by ring
  have hmem := cuspPoint_mem (u := 2 * t - 2 * n) (by linarith [ht.1]) (by linarith [ht.2])
  have hpos : ∀ i, 0 < ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) i :=
    cuspPoint_pos (by linarith [ht.1]) (by linarith [ht.2])
  rw [cuspLoop_of_le n ht.1.le ht.2.le, e, mkOfPlane_of_mem 0 hmem]
  refine ⟨⟨_, rfl, hpos⟩, ?_⟩
  rw [faceChart_coe _ 0 hpos]
  ext i
  fin_cases i
  · simp [cuspPoint]
    ring
  · simp [cuspPoint]

/-- Between the times `n + 1 / 2` and `n + 1` the loop is in the interior of the face `1`. -/
theorem cuspLoop_faceChart_one (n : ℤ) {t : ℝ} (ht : t ∈ Ioo ((n : ℝ) + 1 / 2) (n + 1)) :
    cuspLoop t ∈ (faceChart sideLeTwo_sphereSide 1).source ∧
      (faceChart sideLeTwo_sphereSide 1 (cuspLoop t)).1 =
        !₂[1, 0] + cuspAl (2 * t - (2 * n + 1)) • !₂[-1, 0] +
          cuspBe (2 * t - (2 * n + 1)) • !₂[-1, -1] := by
  have e : 2 * (t - n) - 1 = 2 * t - (2 * n + 1) := by ring
  have hmem := cuspPoint_mem (u := 2 * t - (2 * n + 1)) (by linarith [ht.1]) (by linarith [ht.2])
  have hpos : ∀ i, 0 < ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) i :=
    cuspPoint_pos (by linarith [ht.1]) (by linarith [ht.2])
  rw [cuspLoop_of_ge n ht.1.le ht.2.le, e, mkOfPlane_of_mem 1 hmem]
  refine ⟨⟨_, rfl, hpos⟩, ?_⟩
  rw [faceChart_coe _ 1 hpos]
  ext i
  fin_cases i
  · simp [cuspPoint]
    ring
  · simp [cuspPoint]

/-- Around the time `n + 1 / 2` the loop is near the edge `1`, and in the chart around the side
`1` of the face `0` it is given by the same formula on both sides of the edge. -/
theorem cuspLoop_edgeChart_half (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) + 1 / 4) (n + 3 / 4)) :
    cuspLoop t ∈ (edgeChart sideLeTwo_sphereSide 0 1).source ∧
      (edgeChart sideLeTwo_sphereSide 0 1 (cuspLoop t)).1 =
        !₂[1, -1] + cuspAl (2 * t - 2 * n) • !₂[1, 1] + cuspBe (2 * t - 2 * n) • !₂[0, 1] := by
  rcases le_or_gt t (n + 1 / 2) with h | h
  · have e : 2 * (t - n) = 2 * t - 2 * n := by ring
    have hmem := cuspPoint_mem (u := 2 * t - 2 * n) (by linarith [ht.1]) (by linarith)
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 1 :=
      cuspPoint_nearSide_one (by linarith [ht.1]) (by linarith)
    have hsrc : mk sphereSide 0 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_sphereSide 0 1).source :=
      ⟨0, _, 1, rfl, hnear, rfl⟩
    rw [cuspLoop_of_le n (by linarith [ht.1]) h, e, mkOfPlane_of_mem 0 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 1 hsrc, edgeChartMap_mk, edgeChartFun_self hnear,
      edgeShift_of_ne (side := sphereSide) (f := 0) (k := 1) (g := 1) (j := 2) (by decide) rfl]
    ext i
    fin_cases i <;> (simp [cuspPoint]; ring)
  · have e : 2 * (t - n) - 1 = 2 * t - 2 * n - 1 := by ring
    have hmem := cuspPoint_mem (u := 2 * t - 2 * n - 1) (by linarith) (by linarith [ht.2])
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 2 :=
      cuspPoint_nearSide_two (by linarith) (by linarith [ht.2])
    have hsrc : mk sphereSide 1 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_sphereSide 0 1).source :=
      ⟨1, _, 2, rfl, hnear, rfl⟩
    have e1 := cuspAl_add_one (2 * t - 2 * n - 1)
    have e2 := cuspBe_add_one (2 * t - 2 * n - 1)
    rw [sub_add_cancel] at e1 e2
    rw [cuspLoop_of_ge n h.le (by linarith [ht.2]), e, mkOfPlane_of_mem 1 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 1 hsrc, edgeChartMap_mk,
      edgeChartFun_of_ne (side := sphereSide) (f := 0) (k := 1) (g := 1) (j := 2) hnear rfl
        (by decide), e1, e2]
    ext i
    fin_cases i <;> (simp [cuspPoint]; ring)

/-- Around the time `n` the loop is near the edge `2`, and in the chart around the side `2` of
the face `0` it is given by the same formula on both sides of the edge. -/
theorem cuspLoop_edgeChart_int (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((n : ℝ) - 1 / 4) (n + 1 / 4)) :
    cuspLoop t ∈ (edgeChart sideLeTwo_sphereSide 0 2).source ∧
      (edgeChart sideLeTwo_sphereSide 0 2 (cuspLoop t)).1 =
        !₂[1, 0] + cuspAl (2 * t - 2 * n) • !₂[0, -1] + cuspBe (2 * t - 2 * n) • !₂[1, 0] := by
  rcases le_or_gt (n : ℝ) t with h | h
  · have e : 2 * (t - n) = 2 * t - 2 * n := by ring
    have hmem := cuspPoint_mem (u := 2 * t - 2 * n) (by linarith) (by linarith [ht.2])
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 2 :=
      cuspPoint_nearSide_two (by linarith) (by linarith [ht.2])
    have hsrc : mk sphereSide 0 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_sphereSide 0 2).source :=
      ⟨0, _, 2, rfl, hnear, rfl⟩
    rw [cuspLoop_of_le n h (by linarith [ht.2]), e, mkOfPlane_of_mem 0 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 2 hsrc, edgeChartMap_mk, edgeChartFun_self hnear,
      edgeShift_of_ne (side := sphereSide) (f := 0) (k := 2) (g := 1) (j := 1) (by decide) rfl]
    ext i
    fin_cases i
    · simp [cuspPoint]
      ring
    · simp [cuspPoint]
  · have e : 2 * (t - ((n - 1 : ℤ) : ℝ)) - 1 = 2 * t - 2 * n + 1 := by push_cast; ring
    have hmem := cuspPoint_mem (u := 2 * t - 2 * n + 1) (by linarith [ht.1]) (by linarith)
    have hnear : NearSide ((⟨_, hmem⟩ : idealTriangle) : Fin 3 → ℝ) 1 :=
      cuspPoint_nearSide_one (by linarith [ht.1]) (by linarith)
    have hsrc : mk sphereSide 1 ⟨_, hmem⟩ ∈ (edgeChart sideLeTwo_sphereSide 0 2).source :=
      ⟨1, _, 1, rfl, hnear, rfl⟩
    have e1 := cuspAl_add_one (2 * t - 2 * n)
    have e2 := cuspBe_add_one (2 * t - 2 * n)
    rw [cuspLoop_of_ge (n - 1) (by push_cast; linarith [ht.1]) (by push_cast; linarith), e,
      mkOfPlane_of_mem 1 hmem]
    refine ⟨hsrc, ?_⟩
    rw [edgeChart_coe _ 0 2 hsrc, edgeChartMap_mk,
      edgeChartFun_of_ne (side := sphereSide) (f := 0) (k := 2) (g := 1) (j := 1) hnear rfl
        (by decide)]
    ext i
    fin_cases i <;> (simp [cuspPoint]; linarith)

/-! ### The loop is smooth and immersed -/

/-- The first weight is a smooth function. -/
theorem contDiff_cuspAl : ContDiff ℝ ∞ cuspAl := by
  unfold cuspAl
  fun_prop

/-- The second weight is a smooth function. -/
theorem contDiff_cuspBe : ContDiff ℝ ∞ cuspBe := by
  unfold cuspBe
  fun_prop

/-- The form of the loop in a chart: a point moved by the two coordinates of the loop along two
vectors. -/
noncomputable def cuspReading (p v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p + cuspAl (2 * t - s) • v₁ + cuspBe (2 * t - s) • v₂

/-- The form of the loop in a chart is a smooth curve of the plane. -/
theorem contDiff_cuspReading (p v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContDiff ℝ ∞ (cuspReading p v₁ v₂ s) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * t - s := by fun_prop
  exact (contDiff_const.add ((contDiff_cuspAl.comp h).smul contDiff_const)).add
    ((contDiff_cuspBe.comp h).smul contDiff_const)

/-- The velocity of the form of the loop in a chart. -/
theorem hasDerivAt_cuspReading (p v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    HasDerivAt (cuspReading p v₁ v₂ s)
      ((cuspAlD (2 * t - s) * 2) • v₁ + (cuspBeD (2 * t - s) * 2) • v₂) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - s) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const s
  have ha := ((hasDerivAt_cuspAl (2 * t - s)).comp t h).smul_const v₁
  have hb := ((hasDerivAt_cuspBe (2 * t - s)).comp t h).smul_const v₂
  have := (ha.const_add p).add hb
  exact this

/-- When the two vectors are independent the velocity of the form of the loop in a chart does
not vanish: the derivatives of the two weights do not vanish together. -/
theorem deriv_cuspReading_ne_zero {p v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (s : ℝ)
    (hind : ∀ x y : ℝ, x • v₁ + y • v₂ = 0 → x = 0 ∧ y = 0) (t : ℝ) :
    deriv (cuspReading p v₁ v₂ s) t ≠ 0 := by
  rw [(hasDerivAt_cuspReading p v₁ v₂ s t).deriv]
  intro h
  obtain ⟨h1, h2⟩ := hind _ _ h
  have h3 := cuspBeD_mul_sub (2 * t - s)
  have hp := sqrt_three_pos
  have hpi := Real.pi_pos
  have ha : cuspAlD (2 * t - s) = 0 := by linarith
  have hb : cuspBeD (2 * t - s) = 0 := by linarith
  rw [ha, hb] at h3
  have : 0 < Real.pi * √3 / 18 := by positivity
  linarith

/-- Two vectors of the plane with a non-zero determinant are independent. -/
theorem eq_zero_of_smul_add_smul {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (x y : ℝ)
    (h : x • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) +
      y • (!₂[c, d] : EuclideanSpace ℝ (Fin 2)) = 0) :
    x = 0 ∧ y = 0 := by
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  simp at e0 e1
  have hx : x * (a * d - b * c) = 0 := by linear_combination d * e0 - c * e1
  have hy : y * (a * d - b * c) = 0 := by linear_combination a * e1 - b * e0
  exact ⟨(mul_eq_zero.1 hx).resolve_right hdet, (mul_eq_zero.1 hy).resolve_right hdet⟩

/-- Around every time the loop stays in the source of a chart of the atlas, of the interior of a
face or around an edge, in which it is a smooth curve with non-vanishing velocity. -/
theorem exists_chart_cuspLoop (t₀ : ℝ) :
    ∃ c ∈ atlasSet sideLeTwo_sphereSide, ∃ (p v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      (∀ x y : ℝ, x • v₁ + y • v₂ = 0 → x = 0 ∧ y = 0) ∧
        ∀ᶠ t in 𝓝 t₀, cuspLoop t ∈ c.source ∧ (c (cuspLoop t)).1 = cuspReading p v₁ v₂ s t := by
  have h0 := Int.floor_le t₀
  have h1 := Int.lt_floor_add_one t₀
  rcases h0.lt_or_eq with h0 | h0
  · rcases lt_trichotomy t₀ (⌊t₀⌋ + 1 / 2) with h | h | h
    · refine ⟨faceChart _ 0, Or.inl ⟨0, rfl⟩, !₂[1, 0], !₂[-1, 0], !₂[-1, -1], 2 * ⌊t₀⌋,
        eq_zero_of_smul_add_smul (by norm_num), ?_⟩
      filter_upwards [Ioo_mem_nhds h0 h] with t ht using cuspLoop_faceChart_zero _ ht
    · refine ⟨edgeChart _ 0 1, Or.inr ⟨0, 1, rfl⟩, !₂[1, -1], !₂[1, 1], !₂[0, 1], 2 * ⌊t₀⌋,
        eq_zero_of_smul_add_smul (by norm_num), ?_⟩
      filter_upwards [Ioo_mem_nhds (a := (⌊t₀⌋ : ℝ) + 1 / 4) (b := (⌊t₀⌋ : ℝ) + 3 / 4)
        (by linarith) (by linarith)] with t ht using cuspLoop_edgeChart_half _ ht
    · refine ⟨faceChart _ 1, Or.inl ⟨1, rfl⟩, !₂[1, 0], !₂[-1, 0], !₂[-1, -1], 2 * ⌊t₀⌋ + 1,
        eq_zero_of_smul_add_smul (by norm_num), ?_⟩
      filter_upwards [Ioo_mem_nhds h h1] with t ht using cuspLoop_faceChart_one _ ht
  · refine ⟨edgeChart _ 0 2, Or.inr ⟨0, 2, rfl⟩, !₂[1, 0], !₂[0, -1], !₂[1, 0], 2 * ⌊t₀⌋,
      eq_zero_of_smul_add_smul (by norm_num), ?_⟩
    filter_upwards [Ioo_mem_nhds (a := (⌊t₀⌋ : ℝ) - 1 / 4) (b := (⌊t₀⌋ : ℝ) + 1 / 4)
      (by linarith) (by linarith)] with t ht using cuspLoop_edgeChart_int _ ht

/-- The loop is a smooth curve of the sphere with three punctures. -/
theorem contMDiff_cuspLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ cuspLoop := by
  intro t₀
  obtain ⟨c, hc, p, v₁, v₂, s, -, hev⟩ := exists_chart_cuspLoop t₀
  exact contMDiffAt_of_chart_eq hc continuous_cuspLoop.continuousAt hev.self_of_nhds.1
    (contDiff_cuspReading p v₁ v₂ s).contDiffAt (hev.mono fun t h => h.2)

/-- The loop is immersed: its velocity vanishes nowhere. -/
theorem mfderiv_cuspLoop_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) cuspLoop t ≠ 0 := by
  obtain ⟨c, hc, p, v₁, v₂, s, hind, hev⟩ := exists_chart_cuspLoop t
  exact mfderiv_ne_zero_of_chart_eq hc continuous_cuspLoop.continuousAt hev.self_of_nhds.1
    (contDiff_cuspReading p v₁ v₂ s).contDiffAt (hev.mono fun t h => h.2)
    (deriv_cuspReading_ne_zero s hind t)

/-! ### The loop is run once -/

/-- A matrix of the level two group that sends a point above the height `1 / 2` to a point
above this height is a power of the translation by `2`: it moves the abscissa by an even
integer. -/
theorem exists_re_smul_of_half_lt_im {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) {z : ℍ} (hz : 1 / 2 < z.im)
    (hγz : 1 / 2 < (γ • z).im) : ∃ k : ℤ, (γ • z).re = z.re + 2 * k := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_sanov.1 hγ
  have hdet := det_entries γ
  have hc0 : c = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ c ^ 2 := by
        have := sq_nonneg c
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.not.2 hne
        omega
      exact_mod_cast this
    have hden := denom_pos γ z
    rw [Hyperbolic.Pleated.im_smul, lt_div_iff₀ hden] at hγz
    have e : ((γ 1 0 : ℤ) : ℝ) = 2 * c := by rw [hc]; push_cast; ring
    rw [e] at hγz
    have hy := z.im_pos
    nlinarith [sq_nonneg (2 * (c : ℝ) * z.re + γ 1 1), mul_pos hy hy]
  have e10 : γ 1 0 = 0 := by rw [hc, hc0, mul_zero]
  rw [e10, mul_zero, sub_zero] at hdet
  have ha1 : γ 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · omega
  have hd1 : γ 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
  refine ⟨b, ?_⟩
  rw [Hyperbolic.Pleated.re_smul, e10, ha1, hd1, hb]
  push_cast
  ring

/-- The loop is run once: two parameters with the same point differ by an integer. -/
theorem exists_int_of_cuspLoop_eq {t t' : ℝ} (h : cuspLoop t = cuspLoop t') :
    ∃ k : ℤ, t' = t + k := by
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1 h
  have hγ' : (γ : SL(2, ℤ)) • cuspCurve t' = cuspCurve t := hγ
  obtain ⟨k, hk⟩ := exists_re_smul_of_half_lt_im γ.2 (half_lt_im_cuspCurve t')
    (by rw [hγ']; exact half_lt_im_cuspCurve t)
  rw [hγ', ← re_cuspCurve_add_intCast] at hk
  refine ⟨-k, ?_⟩
  have := strictMono_re_cuspCurve.injective hk
  push_cast
  linarith

/-! ### The knot over the loop -/

/-- The vertical band of half-height `1` over the loop, at the height `0`, is a band family. -/
theorem isBandFamily_cuspLoop :
    Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => Skein.verticalBand cuspLoop (fun _ => 0) 1) :=
  Skein.isBandFamily_verticalBand_fin_one one_pos contMDiff_cuspLoop contDiff_const
    periodic_cuspLoop (fun _ => rfl) mfderiv_cuspLoop_ne_zero
    (fun _ _ h => Or.inl (exists_int_of_cuspLoop_eq h))
    (fun _ => BoundarylessManifold.isInteriorPoint)

/-- The knot with vertical framing over the loop round a puncture of the sphere with three
punctures: the stated tangle without ends whose points are the points over the loop at the
heights between `-1` and `1`. -/
noncomputable def cuspKnot (L : Type*) :
    Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sphereSide)) L :=
  Skein.linkTangle _ L isBandFamily_cuspLoop

/-- The knot over the loop round a puncture of the sphere with three punctures is a knot with
vertical framing over this loop. -/
theorem isVerticalKnot_cuspKnot (L : Type*) : (cuspKnot L).IsVerticalKnot cuspLoop :=
  ⟨fun _ => 0, 1, Skein.isTangleParam_of_isBandFamily isBandFamily_cuspLoop _, rfl,
    fun _ => rfl⟩

/-! ### The holonomy along the loop -/

/-- For the complete hyperbolic structure of the sphere with three punctures, the quotient of
the upper half-plane by the level two group, the canonical lift of the holonomy along the loop
round the puncture is the translation matrix with the entries `1, 2, 0, 1`. -/
theorem isHolonomyLift_cuspLoop :
    IsHolonomyLift (sphereProj : ℍ → IdealRealization sphereSide) (id : ℍ → ℍ) cuspLoop
      (trans 2) :=
  ⟨isDevelopment_sphereProj, periodic_cuspLoop, cuspCurve, continuous_cuspCurve, fun _ => rfl,
    contDiff_cuspCurve, deriv_cuspCurve_ne_zero, isTangentLift_cuspCurve⟩

end Teichmuller
