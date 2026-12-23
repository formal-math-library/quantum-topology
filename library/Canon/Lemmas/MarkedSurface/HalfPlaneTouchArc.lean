/-
More arcs in the closed half-plane: an arc touching the boundary line, an arc to an interior point.
-/
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Mathlib.Topology.Order.IntermediateValue

/-!
# An arc touching the boundary line and an arc to an interior point

Two more arcs of the closed half-plane, and a consequence of the intermediate value theorem.

## Main definitions and results

* `Topology.exists_ne_apply_eq_of_apply_zero_eq_apply_one`: a continuous real function on
  `[0, 1]` with the same value at `0` and at `1` takes some value at two different points
  strictly between `0` and `1`.
* `Manifold.HalfPlane.touchArc`: the arc `t ↦ (t (1 - t) (4 t - 1)², 2 t - 1)` from `south` to
  `north`, which touches the boundary line at the parameter `1 / 4` and passes to the right of
  `origin`.
* `Manifold.HalfPlane.radialSegment`: the segment `t ↦ (2 t, 0)` from `origin` to the interior
  point `(2, 0)`.
-/

open Set
open scoped Manifold ContDiff

namespace Topology

/-- A continuous real function on `[0, 1]` which takes the same value at `0` and at `1` is not
injective on the open interval: it takes some value at two different points strictly between
`0` and `1`. -/
theorem exists_ne_apply_eq_of_apply_zero_eq_apply_one {f : Icc (0 : ℝ) 1 → ℝ}
    (hf : Continuous f) (h : f 0 = f 1) :
    ∃ s t : Icc (0 : ℝ) 1, (0 < (s : ℝ) ∧ (s : ℝ) < 1) ∧ (0 < (t : ℝ) ∧ (t : ℝ) < 1) ∧
      s ≠ t ∧ f s = f t := by
  by_cases hconst : ∀ t, f t = f 0
  · refine ⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun h2 => ?_,
      (hconst _).trans (hconst _).symm⟩
    have h3 := congrArg Subtype.val h2
    norm_num at h3
  · push Not at hconst
    obtain ⟨u, hu⟩ := hconst
    have hu0 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun h2 =>
      hu (congrArg f (Subtype.ext h2.symm : u = 0))
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h2 =>
      hu ((congrArg f (Subtype.ext h2 : u = 1)).trans h.symm)
    have hg : Continuous fun x : ℝ => f (projIcc 0 1 zero_le_one x) :=
      hf.comp continuous_projIcc
    have hg0 : f (projIcc 0 1 zero_le_one 0) = f 0 :=
      congrArg f (projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one))
    have hg1 : f (projIcc 0 1 zero_le_one 1) = f 0 :=
      (congrArg f (projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one))).trans h.symm
    have hgu : f (projIcc 0 1 zero_le_one u) = f u := congrArg f (projIcc_of_mem zero_le_one u.2)
    have key : ∃ a ∈ Ioo (0 : ℝ) u, ∃ b ∈ Ioo (u : ℝ) 1,
        f (projIcc 0 1 zero_le_one a) = f (projIcc 0 1 zero_le_one b) := by
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hv : (f u + f 0) / 2 ∈ Ioo (f u) (f 0) := ⟨by linarith, by linarith⟩
        obtain ⟨a, ha, hav⟩ := intermediate_value_Ioo' hu0.le hg.continuousOn
          (show (f u + f 0) / 2 ∈ Ioo (f (projIcc 0 1 zero_le_one u))
            (f (projIcc 0 1 zero_le_one 0)) by rwa [hgu, hg0])
        obtain ⟨b, hb, hbv⟩ := intermediate_value_Ioo hu1.le hg.continuousOn
          (show (f u + f 0) / 2 ∈ Ioo (f (projIcc 0 1 zero_le_one u))
            (f (projIcc 0 1 zero_le_one 1)) by rwa [hgu, hg1])
        exact ⟨a, ha, b, hb, hav.trans hbv.symm⟩
      · have hv : (f u + f 0) / 2 ∈ Ioo (f 0) (f u) := ⟨by linarith, by linarith⟩
        obtain ⟨a, ha, hav⟩ := intermediate_value_Ioo hu0.le hg.continuousOn
          (show (f u + f 0) / 2 ∈ Ioo (f (projIcc 0 1 zero_le_one 0))
            (f (projIcc 0 1 zero_le_one u)) by rwa [hgu, hg0])
        obtain ⟨b, hb, hbv⟩ := intermediate_value_Ioo' hu1.le hg.continuousOn
          (show (f u + f 0) / 2 ∈ Ioo (f (projIcc 0 1 zero_le_one 1))
            (f (projIcc 0 1 zero_le_one u)) by rwa [hgu, hg1])
        exact ⟨a, ha, b, hb, hav.trans hbv.symm⟩
    obtain ⟨a, ha, b, hb, hab⟩ := key
    have ha1 : a < 1 := ha.2.trans hu1
    have hb0 : 0 < b := hu0.trans hb.1
    refine ⟨⟨a, ha.1.le, ha1.le⟩, ⟨b, hb0.le, hb.2.le⟩, ⟨ha.1, ha1⟩, ⟨hb0, hb.2⟩, fun h2 => ?_, ?_⟩
    · have h3 : a = b := congrArg Subtype.val h2
      exact absurd (ha.2.trans hb.1) (h3 ▸ lt_irrefl a)
    · rw [projIcc_of_mem zero_le_one ⟨ha.1.le, ha1.le⟩,
        projIcc_of_mem zero_le_one ⟨hb0.le, hb.2.le⟩] at hab
      exact hab

end Topology

namespace Manifold.HalfPlane

/-- The path `t ↦ (t (1 - t) (4 t - 1)², 2 t - 1)`, which runs from `(0, -1)` to `(0, 1)` in the
closed half-plane and touches the boundary line at the parameter `1 / 4`. -/
noncomputable def touchPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (t * (1 - t) * (4 * t - 1) ^ 2) • EuclideanSpace.single 0 1 + boundaryPath t

/-- The first coordinate of the touching path. -/
theorem touchPath_apply_zero (t : ℝ) : touchPath t 0 = t * (1 - t) * (4 * t - 1) ^ 2 := by
  simp [touchPath, boundaryPath_apply_zero]

/-- The second coordinate of the touching path. -/
theorem touchPath_apply_one (t : ℝ) : touchPath t 1 = 2 * t - 1 := by
  simp [touchPath, boundaryPath]

/-- For parameters between `0` and `1` the touching path stays in the closed half-plane. -/
theorem touchPath_apply_zero_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ touchPath t 0 := fun t ht => by
  rw [touchPath_apply_zero]
  exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)

/-- The touching path is smooth. -/
theorem contDiff_touchPath : ContDiff ℝ ∞ touchPath :=
  (((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
    (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2)).smul contDiff_const).add
    contDiff_boundaryPath

/-- The velocity of the touching path is never zero: its second coordinate is `2`. -/
theorem deriv_touchPath_ne_zero (t : ℝ) : deriv touchPath t ≠ 0 := fun h => by
  have hp : DifferentiableAt ℝ (fun s : ℝ => s * (1 - s) * (4 * s - 1) ^ 2) t := by fun_prop
  have hd := (hp.hasDerivAt.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hasDerivAt_boundaryPath t)
  rw [show deriv touchPath t = _ from hd.deriv] at h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp at h1

/-- The arc from `south` to `north` in the closed half-plane which touches the boundary line at
the parameter `1 / 4` and passes to the right of `origin`. -/
noncomputable def touchArc : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc touchPath touchPath_apply_zero_nonneg

/-- The touching arc starts at `south`. -/
theorem touchArc_bot : touchArc 0 = south := by
  refine Subtype.ext ?_
  change touchPath 0 = -EuclideanSpace.single 1 1
  simp [touchPath, boundaryPath]

/-- The touching arc ends at `north`. -/
theorem touchArc_top : touchArc 1 = north := by
  refine Subtype.ext ?_
  change touchPath 1 = EuclideanSpace.single 1 1
  simp [touchPath, boundaryPath]
  norm_num

/-- The touching arc is a smooth map of the interval into the half-plane. -/
theorem contMDiff_touchArc : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ touchArc :=
  contMDiff_arc _ contDiff_touchPath

/-- The differential of the touching arc is injective at every point, end points included. -/
theorem injective_mfderiv_touchArc (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) touchArc t) :=
  injective_mfderiv_arc _ contDiff_touchPath t (deriv_touchPath_ne_zero t)

/-- The touching arc is injective. -/
theorem injective_touchArc : Function.Injective touchArc := by
  intro s t hst
  have h : touchPath s 1 = touchPath t 1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) hst
  rw [touchPath_apply_one, touchPath_apply_one] at h
  exact Subtype.ext (by linarith)

/-- At the parameter `1 / 4` the touching arc is on the boundary line. -/
theorem touchArc_quarter_mem_boundary :
    touchArc ⟨1 / 4, by norm_num, by norm_num⟩ ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change touchPath (1 / 4) 0 = 0
  rw [touchPath_apply_zero]
  norm_num

/-- The points of the touching arc other than its two ends are none of `south`, `origin` and
`north`. -/
theorem touchArc_notMem_triple (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    touchArc t ∉ ({south, origin, north} : Set (EuclideanHalfSpace 2)) := by
  have hval : (touchArc t).val 1 = 2 * (t : ℝ) - 1 := touchPath_apply_one t
  have hval0 : (touchArc t).val 0 = (t : ℝ) * (1 - t) * (4 * t - 1) ^ 2 := touchPath_apply_zero t
  rintro (h | h | h)
  · rw [h] at hval
    simp [south] at hval
    linarith
  · rw [h] at hval hval0
    simp only [origin] at hval hval0
    have ht : (t : ℝ) = 1 / 2 := by
      have h2 : (0 : ℝ) = 2 * (t : ℝ) - 1 := by simpa using hval
      linarith
    rw [ht] at hval0
    norm_num at hval0
  · rw [mem_singleton_iff] at h
    rw [h] at hval
    simp [north] at hval
    linarith

/-- The path `t ↦ (2 t, 0)` into the closed half-plane. -/
noncomputable def radialPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * t) • EuclideanSpace.single 0 1

/-- The first coordinate of the radial path. -/
theorem radialPath_apply_zero (t : ℝ) : radialPath t 0 = 2 * t := by
  simp [radialPath]

/-- The velocity of the radial path. -/
theorem hasDerivAt_radialPath (t : ℝ) :
    HasDerivAt radialPath ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  exact h1.smul_const _

/-- The radial path is smooth. -/
theorem contDiff_radialPath : ContDiff ℝ ∞ radialPath :=
  (contDiff_const.mul contDiff_id).smul contDiff_const

/-- The velocity of the radial path is never zero. -/
theorem deriv_radialPath_ne_zero (t : ℝ) : deriv radialPath t ≠ 0 := by
  rw [(hasDerivAt_radialPath t).deriv]
  simp

/-- The segment from `origin` to the interior point `(2, 0)` of the closed half-plane. -/
noncomputable def radialSegment : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc radialPath fun t ht => by
    rw [radialPath_apply_zero]
    exact mul_nonneg zero_le_two ht.1

/-- The radial segment starts at `origin`. -/
theorem radialSegment_bot : radialSegment 0 = origin := by
  refine Subtype.ext ?_
  change radialPath 0 = 0
  simp [radialPath]

/-- The radial segment is a smooth map of the interval into the half-plane. -/
theorem contMDiff_radialSegment : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ radialSegment :=
  contMDiff_arc _ contDiff_radialPath

/-- The differential of the radial segment is injective at every point, end points included. -/
theorem injective_mfderiv_radialSegment (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) radialSegment t) :=
  injective_mfderiv_arc _ contDiff_radialPath t (deriv_radialPath_ne_zero t)

/-- The radial segment is injective. -/
theorem injective_radialSegment : Function.Injective radialSegment := by
  intro s t hst
  have h : radialPath s 0 = radialPath t 0 :=
    congrArg (fun p : EuclideanHalfSpace 2 => p.val 0) hst
  rw [radialPath_apply_zero, radialPath_apply_zero] at h
  exact Subtype.ext (by linarith)

/-- The points of the radial segment other than its first end are not on the boundary line. -/
theorem radialSegment_notMem_boundary (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) :
    radialSegment t ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change radialPath t 0 ≠ 0
  rw [radialPath_apply_zero]
  exact (mul_pos zero_lt_two h0).ne'

end Manifold.HalfPlane
