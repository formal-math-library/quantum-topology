/-
Signs of the coordinate changes of the open Möbius strip.
-/
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.PL.Interval

/-!
# Signs of the coordinate changes of the Möbius strip

The two charts of `Manifold.MoebiusStrip` differ, near every point of their overlap, by the
identity or by a glide reflection of the plane.  With the sign `PL.moebiusSign` attached to each
chart at each point, every coordinate change is near every point an affine map whose determinant
has the product of the two signs.  The sign of the second chart is not locally constant at the
seam: this is the non-orientability of the strip.  In particular the strip is a piecewise-linear
manifold.
-/

namespace PL

open Manifold Manifold.MoebiusStrip Set Filter Topology

/-- The glide reflection `(a, b) ↦ (a - 1, -b)` of the plane as an affine map. -/
noncomputable def glideDown : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) ((-1 : ℝ), (0 : ℝ))

/-- The inverse glide reflection `(a, b) ↦ (a + 1, -b)` of the plane as an affine map. -/
noncomputable def glideUp : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))

/-- The affine map `glideDown` is the glide with exponent one. -/
theorem glideDown_apply (q : ℝ × ℝ) : glideDown q = glide 1 q := by
  simp [glideDown, glide, glideDeriv_one_apply]
  ring

/-- The affine map `glideUp` is the glide with exponent minus one. -/
theorem glideUp_apply (q : ℝ × ℝ) : glideUp q = glide (-1) q := by
  simp [glideUp, glide, glideDeriv_one_apply]

/-- The glide reflection has determinant `-1`. -/
theorem det_glideDown_linear : LinearMap.det glideDown.linear = -1 := by
  have : glideDown.linear = ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    simp [glideDown]
  rw [this, det_glideDeriv_one]

/-- The inverse glide reflection has determinant `-1`. -/
theorem det_glideUp_linear : LinearMap.det glideUp.linear = -1 := by
  have : glideUp.linear = ((glideDeriv 1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    simp [glideUp]
  rw [this, det_glideDeriv_one]

/-- The two charts of the strip are different. -/
theorem chartA_ne_chartB : chartA ≠ chartB := by
  intro h
  have h1 : core (1 / 2) ∈ chartA.source := by
    change 0 < (core (1 / 2)).1.1
    rw [core_val ⟨by norm_num, by norm_num⟩]
    norm_num
  rw [h] at h1
  have h2 : (core (1 / 2)).1.1 ≠ 1 / 2 := h1
  rw [core_val ⟨by norm_num, by norm_num⟩] at h2
  exact h2 rfl

open Classical in
/-- The sign of a chart of the strip at a point: `-1` for the second chart at the points with
`1 / 2 < x`, where this chart applies the glide reflection, and `1` otherwise. -/
noncomputable def moebiusSign (e : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ))
    (x : MoebiusStrip) : ℤˣ :=
  if e = chartB ∧ 1 / 2 < x.1.1 then -1 else 1

/-- The first chart has sign `1` everywhere. -/
theorem moebiusSign_chartA (x : MoebiusStrip) : moebiusSign chartA x = 1 := by
  rw [moebiusSign, if_neg]
  exact fun h => chartA_ne_chartB h.1

/-- The second chart has sign `1` on the part `x < 1 / 2`. -/
theorem moebiusSign_chartB_of_lt {x : MoebiusStrip} (h : x.1.1 < 1 / 2) :
    moebiusSign chartB x = 1 := by
  rw [moebiusSign, if_neg]
  exact fun h' => absurd h (not_lt.2 h'.2.le)

/-- The second chart has sign `-1` on the part `1 / 2 < x`. -/
theorem moebiusSign_chartB_of_gt {x : MoebiusStrip} (h : 1 / 2 < x.1.1) :
    moebiusSign chartB x = -1 := by
  rw [moebiusSign, if_pos ⟨rfl, h⟩]

/-- Every coordinate change of the strip is, near every point, an affine map whose determinant has
the sign `moebiusSign e x * moebiusSign e' x`. -/
theorem exists_affine_eventually_eq_symm_trans
    {e e' : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ)} (he : e ∈ atlas (ℝ × ℝ) MoebiusStrip)
    (he' : e' ∈ atlas (ℝ × ℝ) MoebiusStrip) {x : MoebiusStrip} (hx : x ∈ e.source ∩ e'.source) :
    ∃ T : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ, (∀ᶠ q in 𝓝 (e x), (e.symm ≫ₕ e') q = T q) ∧
      0 < (((moebiusSign e x * moebiusSign e' x : ℤˣ) : ℤ) : ℝ) * LinearMap.det T.linear := by
  have hid : LinearMap.det (AffineMap.id ℝ (ℝ × ℝ)).linear = 1 := LinearMap.det_id
  have hself : ∀ c : OpenPartialHomeomorph MoebiusStrip (ℝ × ℝ), x ∈ c.source →
      ∃ T : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ, (∀ᶠ q in 𝓝 (c x), (c.symm ≫ₕ c) q = T q) ∧
        0 < (((moebiusSign c x * moebiusSign c x : ℤˣ) : ℤ) : ℝ) * LinearMap.det T.linear := by
    intro c hc
    refine ⟨AffineMap.id ℝ (ℝ × ℝ), ?_, ?_⟩
    · filter_upwards [c.open_target.mem_nhds (c.map_source hc)] with q hq
      simp [c.right_inv hq]
    · rw [Int.units_mul_self, hid]
      norm_num
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hself _ hx.1
  · -- from the first chart to the second
    have hxA : 0 < x.1.1 := hx.1
    have hxB : x.1.1 ≠ 1 / 2 := hx.2
    rcases lt_or_gt_of_ne hxB with hlt | hgt
    · refine ⟨AffineMap.id ℝ (ℝ × ℝ), ?_, ?_⟩
      · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
          (show chartA x ∈ Prod.fst ⁻¹' Ioo (-(1 / 2) : ℝ) (1 / 2) from
            ⟨show -(1 / 2) < x.1.1 by linarith, hlt⟩)] with q hq
        have := (coordB_proj (m := 0) (q := q) (by
          constructor <;> simp <;> linarith [hq.1, hq.2])).2
        rw [glide_zero] at this
        exact this
      · rw [moebiusSign_chartA, moebiusSign_chartB_of_lt hlt, hid]
        norm_num
    · refine ⟨glideDown, ?_, ?_⟩
      · filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
          (show chartA x ∈ Prod.fst ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2) from
            ⟨hgt, show x.1.1 < 3 / 2 by linarith [x.2.2]⟩)] with q hq
        have := (coordB_proj (m := 1) (q := q) (by
          constructor <;> push_cast <;> linarith [hq.1, hq.2])).2
        rw [← glideDown_apply] at this
        exact this
      · rw [moebiusSign_chartA, moebiusSign_chartB_of_gt hgt, det_glideDown_linear]
        norm_num
  · -- from the second chart to the first
    have hxB : x.1.1 ≠ 1 / 2 := hx.1
    have hxA : 0 < x.1.1 := hx.2
    rcases lt_or_gt_of_ne hxB with hlt | hgt
    · refine ⟨AffineMap.id ℝ (ℝ × ℝ), ?_, ?_⟩
      · have hpt : chartB x = x.1 := by
          change coordB x = x.1
          rw [coordB, if_pos hlt]
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
          (show chartB x ∈ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 from by
            rw [hpt]; exact ⟨hxA, by linarith⟩)] with q hq
        have := coordA_proj (n := 0) (q := q) (by simpa using hq)
        rw [glide_zero] at this
        exact this
      · rw [moebiusSign_chartA, moebiusSign_chartB_of_lt hlt, hid]
        norm_num
    · refine ⟨glideUp, ?_, ?_⟩
      · have hpt : chartB x = glide 1 x.1 := by
          change coordB x = glide 1 x.1
          rw [coordB, if_neg (not_lt.2 hgt.le)]
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
          (show chartB x ∈ Prod.fst ⁻¹' Ioo (-1 : ℝ) 0 from by
            rw [hpt]
            simp only [glide, mem_preimage, mem_Ioo]
            push_cast
            constructor <;> linarith [x.2.2])] with q hq
        have := coordA_proj (n := -1) (q := q) (by
          constructor <;> push_cast <;> linarith [hq.1, hq.2])
        rw [← glideUp_apply] at this
        exact this
      · rw [moebiusSign_chartA, moebiusSign_chartB_of_gt hgt, det_glideUp_linear]
        norm_num
  · exact hself _ hx.1

/-- The open Möbius strip with its two charts is a piecewise-linear manifold: its coordinate
changes are near every point the identity or a glide reflection. -/
theorem hasGroupoid_moebiusStrip : HasGroupoid MoebiusStrip (plGroupoid 𝓘(ℝ, ℝ × ℝ)) := by
  refine hasGroupoid_plGroupoid_of_forall 𝓘(ℝ, ℝ × ℝ) fun e he e' he' p hp => ?_
  rw [OpenPartialHomeomorph.trans_source] at hp
  have hx : e.symm p ∈ e.source ∩ e'.source := ⟨e.map_target hp.1, hp.2⟩
  obtain ⟨T, hT, -⟩ := exists_affine_eventually_eq_symm_trans he he' hx
  rw [e.right_inv hp.1] at hT
  exact isAffineSelectionAt_of_eventually_eq_affine T hT

end PL
