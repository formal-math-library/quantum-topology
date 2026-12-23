/-
The relative Kauffman skein module of the cylinder: outer systems exist.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedClass

/-!
# Outer systems of the cylinder

A matching of the framed points on the lateral surface of the cylinder that is realised by a
relative link of rectangles is also realised by rectangles outside the cylinder, radial near
their ends (`Skein.RelKauffmanCylinder.exists_isOuterSystem`).

The link is made coned near its ends, a point off the link near the centre is moved to the centre
by a small diffeomorphism supported near the centre, and the result is turned inside out by an
inversion about the centre.  The inversion is taken in a gauge that is smooth away from the
centre, homogeneous of degree two, and equal to the square of the horizontal radius on the
directions of the points of the lateral surface: it keeps every ray from the centre, fixes the
lateral surface pointwise and maps the segment to the centre over a point of the lateral surface
onto the ray beyond that point.  So the inverted rectangles begin and end at the framed points
and are cones continued outwards near their ends; only their length has to be reparametrised.

## Main results

* `outerGauge`, `outerInv`: the gauge and the inversion.
* `exists_pushOff`: the diffeomorphism moving a point near the centre to the centre.
* `exists_notMem_arcSet`: a link of rectangles misses points arbitrarily close to the centre.
* `isOuterSystem_outerInv`: the inverted rectangles are an outer system.
* `exists_isOuterSystem_of_isConedMatched`: a coned link of rectangles gives an outer system
  of its type.
* `exists_isOuterSystem`: outer systems exist.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The gauge and the inversion -/

/-- The square of a gauge about the origin: smooth away from the origin, homogeneous of degree
two, equal to the square of the horizontal radius on the directions that are closer to the
horizontal plane than to the axis. -/
def outerGauge (v : E3) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 +
    v 2 ^ 2 * Real.smoothTransition ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3)

/-- The square of the norm of a vector of Euclidean 3-space. -/
theorem norm_sq_eq_three (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The sum of the squares of the coordinates of a nonzero vector is positive. -/
theorem sum_sq_pos {v : E3} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← norm_sq_eq_three]
  positivity

/-- The gauge is the square of the horizontal radius or is at most four times the square of the
height. -/
theorem outerGauge_le (v : E3) :
    outerGauge v = v 0 ^ 2 + v 1 ^ 2 ∨ outerGauge v ≤ 4 * v 2 ^ 2 := by
  rcases le_or_gt (4 * v 2 ^ 2) (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) with h | h
  · left
    have : (4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3 ≤ 0 := by
      have h1 : 4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ 1 :=
        div_le_one_of_le₀ h (by positivity)
      linarith
    simp [outerGauge, Real.smoothTransition.zero_of_nonpos this]
  · right
    have h1 := Real.smoothTransition.le_one
      ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3)
    have h2 : v 2 ^ 2 * Real.smoothTransition
        ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3) ≤ v 2 ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    simp only [outerGauge]
    linarith

/-- On the directions close to the horizontal plane the gauge is the square of the horizontal
radius. -/
theorem outerGauge_eq {v : E3} (h : 4 * v 2 ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2) :
    outerGauge v = v 0 ^ 2 + v 1 ^ 2 := by
  have : (4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3 ≤ 0 := by
    have h1 : 4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [sq_nonneg (v 2)]) (by positivity)
    linarith
  simp [outerGauge, Real.smoothTransition.zero_of_nonpos this]

/-- The gauge is positive away from the origin. -/
theorem outerGauge_pos {v : E3} (hv : v ≠ 0) : 0 < outerGauge v := by
  have hpos := sum_sq_pos hv
  have h0 := Real.smoothTransition.nonneg
    ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3)
  by_cases h : v 0 ^ 2 + v 1 ^ 2 = 0
  · have h2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v 2 ^ 2 := by linarith
    have h3 : (4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3 = 1 := by
      rw [h2] at hpos ⊢
      rw [mul_div_assoc, div_self hpos.ne']
      norm_num
    have h5 : outerGauge v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 * 1 := by
      rw [outerGauge, h3, Real.smoothTransition.one]
    linarith
  · have : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have h4 : 0 ≤ v 2 ^ 2 * Real.smoothTransition
        ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3) := by
      positivity
    simp only [outerGauge]
    linarith

/-- The gauge is homogeneous of degree two. -/
theorem outerGauge_smul {r : ℝ} (hr : r ≠ 0) (v : E3) :
    outerGauge (r • v) = r ^ 2 * outerGauge v := by
  have h1 : 4 * (r * v 2) ^ 2 / ((r * v 0) ^ 2 + (r * v 1) ^ 2 + (r * v 2) ^ 2) =
      4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    have h2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have h3 : 4 * (r * v 2) ^ 2 = r ^ 2 * (4 * v 2 ^ 2) := by ring
    have h4 : (r * v 0) ^ 2 + (r * v 1) ^ 2 + (r * v 2) ^ 2 =
        r ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    rw [h3, h4, mul_div_mul_left _ _ h2]
  simp only [outerGauge, PiLp.smul_apply, smul_eq_mul, h1]
  ring

/-- The gauge is smooth away from the origin. -/
theorem contDiffOn_outerGauge : ContDiffOn ℝ ∞ outerGauge {0}ᶜ := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have hn : ContDiff ℝ ∞ fun v : E3 => v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  have hq : ContDiffOn ℝ ∞
      (fun v : E3 => 4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) {0}ᶜ :=
    ((contDiff_const.mul ((hc 2).pow 2)).contDiffOn).div hn.contDiffOn fun v hv =>
      (sum_sq_pos hv).ne'
  have hs : ContDiffOn ℝ ∞ (fun v : E3 => Real.smoothTransition
      ((4 * v 2 ^ 2 / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 1) / 3)) {0}ᶜ :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((hq.sub contDiffOn_const).div_const 3)
  exact ((((hc 0).pow 2).add ((hc 1).pow 2)).contDiffOn).add (((hc 2).pow 2).contDiffOn.mul hs)

/-- The inversion in the gauge about the centre of the cylinder: it keeps every ray from the
centre and turns the gauge of a point into its inverse. -/
def outerInv (x : E3) : E3 := ctr + (outerGauge (x - ctr))⁻¹ • (x - ctr)

/-- The inversion is smooth away from the centre. -/
theorem contDiffOn_outerInv : ContDiffOn ℝ ∞ outerInv {ctr}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fun x : E3 => x - ctr) {ctr}ᶜ :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun x : E3 => outerGauge (x - ctr)) {ctr}ᶜ :=
    contDiffOn_outerGauge.comp h1 fun x hx => sub_ne_zero.2 hx
  exact contDiffOn_const.add ((h2.inv fun x hx => (outerGauge_pos (sub_ne_zero.2 hx)).ne').smul h1)

/-- The inversion keeps the complement of the centre. -/
theorem outerInv_ne {x : E3} (hx : x ≠ ctr) : outerInv x ≠ ctr := by
  have hv : x - ctr ≠ 0 := sub_ne_zero.2 hx
  have hg := outerGauge_pos hv
  intro h
  have h1 : (outerGauge (x - ctr))⁻¹ • (x - ctr) = 0 := by
    simpa [outerInv] using h
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact (inv_ne_zero hg.ne') h2
  · exact hv h2

/-- The inversion is an involution of the complement of the centre. -/
theorem outerInv_outerInv {x : E3} (hx : x ≠ ctr) : outerInv (outerInv x) = x := by
  have hv : x - ctr ≠ 0 := sub_ne_zero.2 hx
  have hg := outerGauge_pos hv
  have h1 : outerInv x - ctr = (outerGauge (x - ctr))⁻¹ • (x - ctr) := by
    simp [outerInv]
  have h2 : outerGauge (outerInv x - ctr) = (outerGauge (x - ctr))⁻¹ := by
    rw [h1, outerGauge_smul (inv_ne_zero hg.ne')]
    field_simp
  rw [outerInv, h2, h1, inv_inv, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  abel

/-- The inversion is injective on the complement of the centre. -/
theorem outerInv_injOn : InjOn outerInv {ctr}ᶜ := fun x hx y hy h => by
  rw [← outerInv_outerInv hx, ← outerInv_outerInv hy, h]

/-- The differential of the inversion is injective away from the centre. -/
theorem injective_fderiv_outerInv {x : E3} (hx : x ≠ ctr) :
    Function.Injective (fderiv ℝ outerInv x) := by
  have hopen : IsOpen ({ctr}ᶜ : Set E3) := isOpen_compl_singleton
  have hd : ∀ y : E3, y ≠ ctr → DifferentiableAt ℝ outerInv y := fun y hy =>
    ((contDiffOn_outerInv.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp))
  have h1 : fderiv ℝ (outerInv ∘ outerInv) x =
      (fderiv ℝ outerInv (outerInv x)).comp (fderiv ℝ outerInv x) :=
    fderiv_comp x (hd _ (outerInv_ne hx)) (hd x hx)
  have h2 : outerInv ∘ outerInv =ᶠ[𝓝 x] id := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact outerInv_outerInv hy
  have h3 : fderiv ℝ (outerInv ∘ outerInv) x = ContinuousLinearMap.id ℝ E3 := by
    rw [h2.fderiv_eq, fderiv_id]
  intro u v huv
  have h4 := congrArg (fun L : E3 →L[ℝ] E3 => L u) (h1.symm.trans h3)
  have h5 := congrArg (fun L : E3 →L[ℝ] E3 => L v) (h1.symm.trans h3)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
  rw [← h4, ← h5, huv]

/-- On the ray from the centre through a point of the lateral surface the inversion turns the
ratio into its inverse; in particular it fixes the lateral surface. -/
theorem outerInv_cone {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) (hz0 : 0 ≤ p 2) (hz1 : p 2 ≤ 1)
    {r : ℝ} (hr : 0 < r) : outerInv (ctr + r • (p - ctr)) = ctr + r⁻¹ • (p - ctr) := by
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  have h1 : outerGauge (p - ctr) = 1 := by
    rw [outerGauge_eq, ← hp] <;> simp only [PiLp.sub_apply, c0, c1, c2, sub_zero]
    nlinarith
  have h2 : ctr + r • (p - ctr) - ctr = r • (p - ctr) := by abel
  rw [outerInv, h2, outerGauge_smul hr.ne', h1, mul_one, smul_smul]
  congr 2
  field_simp

/-- A point of the cylinder other than the centre whose image under the inversion lies in the
cylinder lies on the lateral surface, the bottom or the top. -/
theorem outerInv_mem_cyl {x : E3} (hx : x ∈ cyl) (hne : x ≠ ctr) (h : outerInv x ∈ cyl) :
    x 0 ^ 2 + x 1 ^ 2 = 1 ∨ x 2 = 0 ∨ x 2 = 1 := by
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  have hv : x - ctr ≠ 0 := sub_ne_zero.2 hne
  have hg := outerGauge_pos hv
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨h1, h2, h3⟩ := h
  set g := outerGauge (x - ctr) with hgdef
  have e0 : outerInv x 0 = g⁻¹ * x 0 := by simp [outerInv, c0, ← hgdef]
  have e1 : outerInv x 1 = g⁻¹ * x 1 := by simp [outerInv, c1, ← hgdef]
  have e2 : outerInv x 2 = 1 / 2 + g⁻¹ * (x 2 - 1 / 2) := by simp [outerInv, c2, ← hgdef]
  rw [e0, e1] at h1
  rw [e2] at h2 h3
  have hgi : 0 < g⁻¹ := inv_pos.2 hg
  have k1 : x 0 ^ 2 + x 1 ^ 2 ≤ g ^ 2 := by
    have : g ^ 2 * ((g⁻¹ * x 0) ^ 2 + (g⁻¹ * x 1) ^ 2) = x 0 ^ 2 + x 1 ^ 2 := by
      field_simp
    nlinarith [sq_nonneg g]
  have k2 : 4 * (x 2 - 1 / 2) ^ 2 ≤ g ^ 2 := by
    have a1 : -(g / 2) ≤ x 2 - 1 / 2 := by
      have : g * (g⁻¹ * (x 2 - 1 / 2)) = x 2 - 1 / 2 := by field_simp
      nlinarith
    have a2 : x 2 - 1 / 2 ≤ g / 2 := by
      have : g * (g⁻¹ * (x 2 - 1 / 2)) = x 2 - 1 / 2 := by field_simp
      nlinarith
    nlinarith
  rcases outerGauge_le (x - ctr) with h4 | h4
  · left
    simp only [PiLp.sub_apply, c0, c1, sub_zero] at h4
    rw [← hgdef] at h4
    have : 1 ≤ g := by nlinarith
    linarith
  · right
    simp only [PiLp.sub_apply, c2] at h4
    rw [← hgdef] at h4
    have h5 : 1 ≤ g := by nlinarith
    have h6 : 1 ≤ 4 * (x 2 - 1 / 2) ^ 2 := by linarith
    have h7 : (x 2 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have h8 : x 2 * (x 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact Or.inl h9
    · exact Or.inr (by linarith)

/-! ## The cylinder near its centre and at its frontier -/

/-- A point from which some ray leaves the cylinder at once is not an interior point of the
cylinder. -/
theorem notMem_interior_cyl_of_ray {x u : E3} (h : ∀ τ : ℝ, 0 < τ → x + τ • u ∉ cyl) :
    x ∉ interior cyl := by
  intro hx
  have h1 : Filter.Tendsto (fun τ : ℝ => x + τ • u) (𝓝 0) (𝓝 x) := by
    have h0 : Continuous fun τ : ℝ => x + τ • u := by fun_prop
    simpa using h0.tendsto 0
  have h2 : ∀ᶠ τ : ℝ in 𝓝 0, x + τ • u ∈ cyl :=
    h1.eventually (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)
  obtain ⟨τ, hτ, hτ'⟩ :=
    ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact h τ hτ' hτ

/-- The points of the lateral surface, the bottom and the top of the cylinder are frontier
points. -/
theorem mem_frontier_cyl {x : E3} (hx : x ∈ cyl)
    (h : x 0 ^ 2 + x 1 ^ 2 = 1 ∨ x 2 = 0 ∨ x 2 = 1) : x ∈ frontier cyl := by
  refine ⟨subset_closure hx, ?_⟩
  rcases h with h | h | h
  · refine notMem_interior_cyl_of_ray (u := !₂[x 0, x 1, 0]) fun τ hτ hmem => ?_
    have h1 := hmem.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp at h1
    have h2 : (x 0 + τ * x 0) ^ 2 + (x 1 + τ * x 1) ^ 2 = (1 + τ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring
    rw [h2, h] at h1
    nlinarith
  · refine notMem_interior_cyl_of_ray (u := !₂[0, 0, -1]) fun τ hτ hmem => ?_
    have h1 := hmem.2.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp at h1
    linarith
  · refine notMem_interior_cyl_of_ray (u := !₂[0, 0, 1]) fun τ hτ hmem => ?_
    have h1 := hmem.2.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp at h1
    linarith

/-- The points closer to the centre than `3 / 8` lie inside the cylinder, off its lateral
surface, its bottom and its top. -/
theorem mem_cyl_of_dist_lt {x : E3} (hx : dist x ctr < 3 / 8) :
    x ∈ cyl ∧ x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 0 < x 2 ∧ x 2 < 1 := by
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  have h1 : ‖x - ctr‖ ^ 2 < (3 / 8) ^ 2 := by
    rw [dist_eq_norm] at hx
    exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  rw [norm_sq_eq_three] at h1
  simp only [PiLp.sub_apply, c0, c1, c2, sub_zero] at h1
  have h2 : (x 2 - 1 / 2) ^ 2 < (3 / 8) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h3 := abs_lt_of_sq_lt_sq h2 (by norm_num)
  rw [abs_lt] at h3
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 2 - 1 / 2)]

/-- A point on the ray from the centre through a point of the lateral surface, at the ratio
`r`, has at least the distance `r` from the centre. -/
theorem le_dist_cone {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ dist (ctr + r • (p - ctr)) ctr := by
  obtain ⟨c0, c1, c2⟩ := ctr_apply
  have h1 : 1 ≤ ‖p - ctr‖ := by
    have h2 : (1 : ℝ) ^ 2 ≤ ‖p - ctr‖ ^ 2 := by
      rw [norm_sq_eq_three]
      simp only [PiLp.sub_apply, c0, c1, sub_zero]
      nlinarith [sq_nonneg (p 2 - ctr 2)]
    exact le_of_sq_le_sq h2 (norm_nonneg _) |> fun h => by simpa using h
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  nlinarith

/-- Some point as close to the centre as we please lies off a link of rectangles. -/
theorem exists_notMem_arcSet {m : ℕ} {a : Fin m → ℝ × ℝ → E3}
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' : E3, c' ∉ arcSet a ∧ dist c' ctr < δ := by
  have hsub : arcSet a ⊆ ⋃ j, a j '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩⟩
  have hj : ∀ j, dimH (a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ≤ 2 := fun j =>
    calc dimH (a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        ≤ dimH (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
          ((ha j).of_le (by simp)).dimH_image_le ((convex_Icc 0 1).prod (convex_Icc (-1) 1))
            subset_rfl
      _ ≤ dimH (univ : Set (ℝ × ℝ)) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ (ℝ × ℝ) := Real.dimH_univ_eq_finrank _
      _ = 2 := by simp
  have hdim : dimH (⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) < Module.finrank ℝ E3 := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le hj) ?_
    simp
    norm_num
  obtain ⟨c', hc', hc'δ⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    Metric.isOpen_ball ⟨ctr, Metric.mem_ball_self hδ⟩
  exact ⟨c', fun h => hc' (hsub h), hc'δ⟩

/-! ## The push-off and the reparametrisation -/

/-- A point near the centre of the cylinder is moved to the centre by a diffeomorphism of space
that is the identity outside the ball of radius `1 / 4` about the centre and keeps the ball of
radius `3 / 8`. -/
theorem exists_pushOff : ∃ δ : ℝ, 0 < δ ∧ ∀ c' : E3, dist c' ctr < δ →
    ∃ ψ : E3 → E3, ContDiff ℝ ∞ ψ ∧ Function.Injective ψ ∧
      (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ ψ c' = ctr ∧
      (∀ x, 1 / 4 ≤ dist x ctr → ψ x = x) ∧ ∀ x, dist x ctr < 1 / 4 → dist (ψ x) ctr < 3 / 8 := by
  let f : ContDiffBump (ctr : E3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) f.hasCompactSupport
    (f.contDiff (n := 1)) one_ne_zero
  have hCpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  refine ⟨min (1 / 8) (1 / (2 * ((C : ℝ) + 1))), by positivity, fun c' hc' => ?_⟩
  have hc1 : dist c' ctr < 1 / 8 := lt_of_lt_of_le hc' (min_le_left _ _)
  have hc2 : dist c' ctr < 1 / (2 * ((C : ℝ) + 1)) := lt_of_lt_of_le hc' (min_le_right _ _)
  set w : E3 := ctr - c' with hw
  have hw1 : ‖w‖ < 1 / 8 := by rwa [hw, ← dist_eq_norm, dist_comm]
  have hw2 : (C : ℝ) * ‖w‖ ≤ 1 / 2 := by
    have h1 : ‖w‖ < 1 / (2 * ((C : ℝ) + 1)) := by rwa [hw, ← dist_eq_norm, dist_comm]
    have h2 : (C : ℝ) * ‖w‖ ≤ ((C : ℝ) + 1) * (1 / (2 * ((C : ℝ) + 1))) :=
      mul_le_mul (by linarith) h1.le (norm_nonneg _) hCpos.le
    have h3 : ((C : ℝ) + 1) * (1 / (2 * ((C : ℝ) + 1))) = 1 / 2 := by field_simp
    linarith
  have hfd : ∀ x, DifferentiableAt ℝ (f : E3 → ℝ) x := fun x =>
    (f.contDiff (n := 1)).differentiable one_ne_zero x
  have hderiv : ∀ x, HasFDerivAt (fun y : E3 => y + f y • w)
      (ContinuousLinearMap.id ℝ E3 + (fderiv ℝ (f : E3 → ℝ) x).smulRight w) x := fun x =>
    (hasFDerivAt_id x).add ((hfd x).hasFDerivAt.smul_const w)
  refine ⟨fun x => x + f x • w, contDiff_id.add (f.contDiff.smul contDiff_const), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x y hxy
    have h1 : x - y = (f y - f x) • w := by
      have h2 : x + f x • w = y + f y • w := hxy
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, h2, add_comm]
    have h3 : ‖x - y‖ ≤ (C : ℝ) * ‖w‖ * ‖x - y‖ := by
      calc ‖x - y‖ = |f y - f x| * ‖w‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
        _ ≤ ((C : ℝ) * dist y x) * ‖w‖ := by
          have := hC.dist_le_mul y x
          rw [Real.dist_eq] at this
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = (C : ℝ) * ‖w‖ * ‖x - y‖ := by rw [dist_comm, dist_eq_norm]; ring
    have h4 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  · intro x
    rw [(hderiv x).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v = -((fderiv ℝ (f : E3 → ℝ) x) v • w) := by
      have h2 : v + (fderiv ℝ (f : E3 → ℝ) x) v • w = 0 := by simpa using hv
      exact eq_neg_of_add_eq_zero_left h2
    have h3 : ‖v‖ ≤ (C : ℝ) * ‖w‖ * ‖v‖ := by
      calc ‖v‖ = |(fderiv ℝ (f : E3 → ℝ) x) v| * ‖w‖ := by
            conv_lhs => rw [h1]
            rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ (‖fderiv ℝ (f : E3 → ℝ) x‖ * ‖v‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (f : E3 → ℝ) x).le_opNorm v) (norm_nonneg _)
        _ ≤ ((C : ℝ) * ‖v‖) * ‖w‖ := by
          have := norm_fderiv_le_of_lipschitz ℝ hC (x₀ := x)
          gcongr
        _ = (C : ℝ) * ‖w‖ * ‖v‖ := by ring
    have h4 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.1 h4
  · have h1 : f c' = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall.2 hc1.le)
    simp only [h1, one_smul, hw]
    abel
  · intro x hx
    have h1 : f x = 0 := f.zero_of_le_dist hx
    simp [h1]
  · intro x hx
    have h1 : dist (x + f x • w) ctr ≤ dist x ctr + ‖f x • w‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      have : x + f x • w - ctr = (x - ctr) + f x • w := by abel
      rw [this]
      exact norm_add_le _ _
    have h2 : ‖f x • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) f.le_one
    show dist (x + f x • w) ctr < 3 / 8
    linarith

/-- The reparametrisation of the length of an outer rectangle. -/
def outerParam (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (3 * s - 1)) * (s / (1 + s)) +
    Real.smoothTransition (3 * s - 1) / (2 - s)

/-- Near the first end. -/
theorem outerParam_of_le {s : ℝ} (hs : s ≤ 1 / 3) : outerParam s = s / (1 + s) := by
  have : Real.smoothTransition (3 * s - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [outerParam, this]

/-- Near the second end. -/
theorem outerParam_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : outerParam s = 1 / (2 - s) := by
  have : Real.smoothTransition (3 * s - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [outerParam, this]

/-- The derivative of the reparametrisation is positive on the unit interval. -/
theorem exists_hasDerivAt_outerParam {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt outerParam d s := by
  obtain ⟨hs0, hs1⟩ := hs
  set k : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1) with hk
  have hkd : DifferentiableAt ℝ k s :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.differentiableAt.comp s
      (by fun_prop)
  have hkm : Monotone k := Real.smoothTransition.monotone.comp fun a b hab => by
    show 3 * a - 1 ≤ 3 * b - 1
    linarith
  have hk' : 0 ≤ deriv k s := hkm.deriv_nonneg
  have hk0 : 0 ≤ k s := Real.smoothTransition.nonneg _
  have hk1 : k s ≤ 1 := Real.smoothTransition.le_one _
  have h1 : HasDerivAt (fun u : ℝ => u / (1 + u)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id s).div ((hasDerivAt_id s).const_add 1) (by linarith)
  have h2 : HasDerivAt (fun u : ℝ => k u / (2 - u))
      ((deriv k s * (2 - s) - k s * (-1)) / (2 - s) ^ 2) s :=
    hkd.hasDerivAt.div ((hasDerivAt_id s).const_sub 2) (by linarith)
  have h3 : HasDerivAt (fun u : ℝ => (1 - k u) * (u / (1 + u)))
      (-deriv k s * (s / (1 + s)) + (1 - k s) * ((1 * (1 + s) - s * 1) / (1 + s) ^ 2)) s :=
    (hkd.hasDerivAt.const_sub 1).mul h1
  refine ⟨_, ?_, h3.add h2⟩
  have e1 : (0 : ℝ) < 1 + s := by linarith
  have e2 : (0 : ℝ) < 2 - s := by linarith
  have e3 : -deriv k s * (s / (1 + s)) + (1 - k s) * ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) +
      (deriv k s * (2 - s) - k s * (-1)) / (2 - s) ^ 2 =
      deriv k s * ((1 - s + s ^ 2) / ((2 - s) * (1 + s))) + (1 - k s) / (1 + s) ^ 2 +
        k s / (2 - s) ^ 2 := by
    field_simp
    ring
  rw [e3]
  have e4 : 0 ≤ deriv k s * ((1 - s + s ^ 2) / ((2 - s) * (1 + s))) :=
    mul_nonneg hk' (div_nonneg (by nlinarith) (by positivity))
  have e5 : 0 ≤ (1 - k s) / (1 + s) ^ 2 := div_nonneg (by linarith) (by positivity)
  have e6 : 0 ≤ k s / (2 - s) ^ 2 := div_nonneg hk0 (by positivity)
  by_cases h : k s = 0
  · have : 0 < (1 - k s) / (1 + s) ^ 2 := by
      rw [h]
      positivity
    linarith
  · have : 0 < k s / (2 - s) ^ 2 := div_pos (lt_of_le_of_ne hk0 (Ne.symm h)) (by positivity)
    linarith

/-- The reparametrisation is smooth on the unit interval. -/
theorem contDiffOn_outerParam : ContDiffOn ℝ ∞ outerParam (Icc 0 1) := by
  have hk : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 : ContDiffOn ℝ ∞ (fun u : ℝ => u / (1 + u)) (Icc 0 1) :=
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun u hu => by
      have := hu.1
      show (1 : ℝ) + u ≠ 0
      linarith
  have h2 : ContDiffOn ℝ ∞ (fun u : ℝ => Real.smoothTransition (3 * u - 1) / (2 - u))
      (Icc 0 1) :=
    hk.contDiffOn.div (contDiffOn_const.sub contDiffOn_id) fun u hu => by
      have := hu.2
      show (2 : ℝ) - u ≠ 0
      linarith
  exact ((contDiffOn_const.sub hk.contDiffOn).mul h1).add h2

/-- The reparametrisation is increasing on the unit interval. -/
theorem strictMonoOn_outerParam : StrictMonoOn outerParam (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiffOn_outerParam.continuousOn
    fun s hs => ?_
  rw [interior_Icc] at hs
  obtain ⟨d, hd, hds⟩ := exists_hasDerivAt_outerParam (Ioo_subset_Icc_self hs)
  rwa [hds.deriv]

/-- The reparametrisation begins at `0`. -/
theorem outerParam_zero : outerParam 0 = 0 := by
  rw [outerParam_of_le (by norm_num)]
  norm_num

/-- The reparametrisation ends at `1`. -/
theorem outerParam_one : outerParam 1 = 1 := by
  rw [outerParam_of_ge (by norm_num)]
  norm_num

/-- The reparametrisation keeps the unit interval. -/
theorem outerParam_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : outerParam s ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← outerParam_zero]
    exact strictMonoOn_outerParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  · rw [← outerParam_one]
    exact strictMonoOn_outerParam.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2

/-- The reparametrisation of an outer rectangle: the length by `outerParam`, the width turned
over. -/
def outerFlip (p : ℝ × ℝ) : ℝ × ℝ := (outerParam p.1, -p.2)

/-- The reparametrisation keeps the rectangle. -/
theorem outerFlip_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    outerFlip p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨outerParam_mem hp.1, by
    have h1 := hp.2.1
    have h2 := hp.2.2
    show -p.2 ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith⟩

/-- The reparametrisation is injective on the rectangle. -/
theorem outerFlip_injOn : InjOn outerFlip (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  intro p hp q hq h
  have h1 : outerParam p.1 = outerParam q.1 := congrArg Prod.fst h
  have h2 : -p.2 = -q.2 := congrArg Prod.snd h
  exact Prod.ext (strictMonoOn_outerParam.injOn hp.1 hq.1 h1) (neg_injective h2)

/-- The reparametrisation is smooth on the rectangle. -/
theorem contDiffOn_outerFlip : ContDiffOn ℝ ∞ outerFlip (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  (contDiffOn_outerParam.comp contDiff_fst.contDiffOn fun _ hp => hp.1).prodMk
    contDiff_snd.neg.contDiffOn

/-- The differential of the reparametrisation is injective on the rectangle. -/
theorem exists_hasFDerivAt_outerFlip {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ T : ℝ × ℝ →L[ℝ] ℝ × ℝ, Function.Injective T ∧ HasFDerivAt outerFlip T p := by
  obtain ⟨d, hd, hds⟩ := exists_hasDerivAt_outerParam hp.1
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => outerParam q.1)
      (d • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hds.comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.neg
  refine ⟨_, ?_, h1.prodMk h2⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 : d * v.1 = 0 := by simpa using congrArg Prod.fst hv
  have h4 : -v.2 = 0 := by simpa using congrArg Prod.snd hv
  exact Prod.ext ((mul_eq_zero.1 h3).resolve_left hd.ne') (neg_eq_zero.1 h4)

/-! ## The outer rectangles -/

/-- The push-off followed by the inversion acts on the cones over the points of the lateral
surface as the inversion does: the point at the depth `s / (1 + s)` goes to the point at the
depth `-s`. -/
theorem outerInv_coneArc {ψ : E3 → E3} (hψid : ∀ x, 1 / 4 ≤ dist x ctr → ψ x = x) {p : E3}
    (hp : p ∈ cyl) (hp1 : p 0 ^ 2 + p 1 ^ 2 = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    outerInv (ψ (coneArc p (s / (1 + s)))) = coneArc p (-s) := by
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : (1 : ℝ) - s / (1 + s) = (1 + s)⁻¹ := by
    field_simp
    ring
  have h2 : (0 : ℝ) < (1 + s)⁻¹ := by positivity
  have h3 : (1 : ℝ) / 4 ≤ (1 + s)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [coneArc, coneArc, h1, hψid _ (h3.trans (le_dist_cone hp1 h2.le)),
    outerInv_cone hp1 hp.2.1 hp.2.2 h2, inv_inv, sub_neg_eq_add]

/-- **The outer rectangles.**  A coned link of rectangles that avoids a point `c'`, pushed off
the centre and inverted in the gauge, with its rectangles reparametrised, is an outer system of
the same type. -/
theorem isOuterSystem_outerInv {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {m' : Equiv.Perm (Fin (2 * n))} {a : Fin n → ℝ × ℝ → E3} {ε : ℝ}
    (ha : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) a) (hcone : IsConed ε a)
    (hmatch : ∀ j, ∃ i, a j (0, 0) = ξ i 0 ∧ a j (1, 0) = ξ (m' i) 0)
    {c' : E3} (hc' : c' ∉ arcSet a) {ψ : E3 → E3} (hψs : ContDiff ℝ ∞ ψ)
    (hψi : Function.Injective ψ) (hψd : ∀ x, Function.Injective (fderiv ℝ ψ x))
    (hψc : ψ c' = ctr) (hψid : ∀ x, 1 / 4 ≤ dist x ctr → ψ x = x)
    (hψball : ∀ x, dist x ctr < 1 / 4 → dist (ψ x) ctr < 3 / 8) :
    IsOuterSystem (min ε (1 / 3)) ξ m' fun j p => outerInv (ψ (a j (outerFlip p))) := by
  obtain ⟨-, -, hsm, himm, hinj, -, hcyl, hends, hall⟩ := ha
  have hsm' : ∀ j, ContDiffOn ℝ ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1) := fun j =>
    contMDiffOn_iff_contDiffOn.1 (hsm j)
  have hne : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ψ (a j q) ≠ ctr := by
    intro j q hq h
    have h1 : a j q = c' := hψi (h.trans hψc.symm)
    exact hc' ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, h1⟩
  have hend : ∀ j, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ (m' i) t := by
    intro j
    obtain ⟨i, i', hii'⟩ := hends j
    obtain ⟨i₀, h0, h1⟩ := hmatch j
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 : i = i₀ := by
      have := (hii' 0 hz).1
      rw [h0, neg_zero] at this
      exact ((hξ.2.2.1 i₀ i 0 hz 0 hz this).1).symm
    have e2 : i' = m' i₀ := by
      have := (hii' 0 hz).2
      rw [h1] at this
      exact ((hξ.2.2.1 (m' i₀) i' 0 hz 0 hz this).1).symm
    subst e1
    subst e2
    exact ⟨i, hii'⟩
  have hlat0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) 0 ^ 2 + a j (0, t) 1 ^ 2 = 1 := by
    intro j t ht
    obtain ⟨i, hi⟩ := hend j
    rw [(hi t ht).1]
    exact hside i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlat1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, t) 0 ^ 2 + a j (1, t) 1 ^ 2 = 1 := by
    intro j t ht
    obtain ⟨i, hi⟩ := hend j
    rw [(hi t ht).2]
    exact hside (m' i) t ht
  have hmem0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) ∈ cyl := fun j t ht =>
    (hcyl j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).1
  have hmem1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, t) ∈ cyl := fun j t ht =>
    (hcyl j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩).1
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hz1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfix : ∀ p : E3, p ∈ cyl → p 0 ^ 2 + p 1 ^ 2 = 1 → outerInv (ψ p) = p := by
    intro p hp hp1
    have := outerInv_coneArc hψid hp hp1 hz1
    simpa [coneArc] using this
  have hopen : IsOpen ({ctr}ᶜ : Set E3) := isOpen_compl_singleton
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact contDiffOn_outerInv.comp (hψs.comp_contDiffOn
      ((hsm' j).comp contDiffOn_outerFlip fun p hp => outerFlip_mem hp))
      fun p hp => hne j _ (outerFlip_mem hp)
  · intro j p hp
    obtain ⟨T, hT, hTd⟩ := exists_hasFDerivAt_outerFlip hp
    have hq := outerFlip_mem hp
    have hA : HasFDerivWithinAt (a j)
        (fderivWithin ℝ (a j) (Icc 0 1 ×ˢ Icc (-1) 1) (outerFlip p)) (Icc 0 1 ×ˢ Icc (-1) 1)
        (outerFlip p) :=
      ((hsm' j).differentiableOn (by simp) _ hq).hasFDerivWithinAt
    have hψd' : HasFDerivAt ψ (fderiv ℝ ψ (a j (outerFlip p))) (a j (outerFlip p)) :=
      (hψs.differentiable (by simp) _).hasFDerivAt
    have hJ : HasFDerivAt outerInv (fderiv ℝ outerInv (ψ (a j (outerFlip p))))
        (ψ (a j (outerFlip p))) :=
      ((contDiffOn_outerInv.contDiffAt (hopen.mem_nhds (hne j _ hq))).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp := hJ.comp_hasFDerivWithinAt p (hψd'.comp_hasFDerivWithinAt p
      (hA.comp p hTd.hasFDerivWithinAt fun p hp => outerFlip_mem hp))
    have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have hA' := himm j _ hq
    rw [mfderivWithin_eq_fderivWithin] at hA'
    have e : fderivWithin ℝ (fun p => outerInv (ψ (a j (outerFlip p))))
        (Icc 0 1 ×ˢ Icc (-1) 1) p = _ := hcomp.fderivWithin huniq
    rw [e]
    exact (injective_fderiv_outerInv (hne j _ hq)).comp ((hψd _).comp (hA'.comp hT))
  · intro j j' p hp p' hp' h
    have hq := outerFlip_mem hp
    have hq' := outerFlip_mem hp'
    have h1 : a j (outerFlip p) = a j' (outerFlip p') :=
      hψi (outerInv_injOn (hne j _ hq) (hne j' _ hq') h)
    obtain ⟨h2, h3⟩ := hinj j j' _ hq _ hq' h1
    exact ⟨h2, outerFlip_injOn hp hp' h3⟩
  · intro j p hp h
    replace h : outerInv (ψ (a j (outerFlip p))) ∈ cyl := h
    have hq := outerFlip_mem hp
    obtain ⟨h1, h2⟩ := hcyl j _ hq
    have h3 : outerParam p.1 = 0 ∨ outerParam p.1 = 1 := by
      rcases lt_or_ge (dist (a j (outerFlip p)) ctr) (1 / 4) with hd | hd
      · obtain ⟨k1, k2, k3, k4⟩ := mem_cyl_of_dist_lt (hψball _ hd)
        rcases outerInv_mem_cyl k1 (hne j _ hq) h with k | k | k <;> linarith
      · rw [hψid _ hd] at h
        have h4 : a j (outerFlip p) ≠ ctr := by
          have := hne j _ hq
          rwa [hψid _ hd] at this
        exact h2.1 (Or.inl (mem_frontier_cyl h1 (outerInv_mem_cyl h1 h4 h)))
    rcases h3 with h3 | h3
    · left
      rw [← outerParam_zero] at h3
      exact strictMonoOn_outerParam.injOn hp.1 hz1 h3
    · right
      rw [← outerParam_one] at h3
      exact strictMonoOn_outerParam.injOn hp.1 ⟨zero_le_one, le_rfl⟩ h3
  · intro j
    obtain ⟨i, hi⟩ := hend j
    refine ⟨i, fun t ht => ?_⟩
    have e0 : outerFlip (0, t) = (0, -t) := by simp [outerFlip, outerParam_zero]
    have e1 : outerFlip (1, t) = (1, -t) := by simp [outerFlip, outerParam_one]
    constructor
    · show outerInv (ψ (a j (outerFlip (0, t)))) = ξ i t
      rw [e0, hfix _ (hmem0 j _ (hneg t ht)) (hlat0 j _ (hneg t ht)), (hi _ (hneg t ht)).1,
        neg_neg]
    · show outerInv (ψ (a j (outerFlip (1, t)))) = ξ (m' i) (-t)
      rw [e1, hfix _ (hmem1 j _ (hneg t ht)) (hlat1 j _ (hneg t ht)), (hi _ (hneg t ht)).2]
  · intro i
    obtain ⟨j, hj⟩ := hall i
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e0 : outerFlip (0, 0) = (0, 0) := by simp [outerFlip, outerParam_zero]
    have e1 : outerFlip (1, 0) = (1, 0) := by simp [outerFlip, outerParam_one]
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · left
      show outerInv (ψ (a j (outerFlip (0, 0)))) = ξ i 0
      rw [e0, hfix _ (hmem0 j _ hz) (hlat0 j _ hz), hj]
    · right
      show outerInv (ψ (a j (outerFlip (1, 0)))) = ξ i 0
      rw [e1, hfix _ (hmem1 j _ hz) (hlat1 j _ hz), hj]
  · intro j s hs t ht
    have hs0 : 0 ≤ s := hs.1
    have hsε : s ≤ ε := hs.2.trans (min_le_left _ _)
    have hs3 : s ≤ 1 / 3 := hs.2.trans (min_le_right _ _)
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
    have hσ : s / (1 + s) ∈ Icc (0 : ℝ) ε := by
      refine ⟨by positivity, le_trans ?_ hsε⟩
      exact div_le_self hs0 (by linarith)
    obtain ⟨k0, k1⟩ := hcone j _ hσ _ (hneg t ht)
    have e0 : outerFlip (0, t) = (0, -t) := by simp [outerFlip, outerParam_zero]
    have e1 : outerFlip (1, t) = (1, -t) := by simp [outerFlip, outerParam_one]
    have es : outerFlip (s, t) = (s / (1 + s), -t) := by
      simp [outerFlip, outerParam_of_le hs3]
    have es' : outerFlip (1 - s, t) = (1 - s / (1 + s), -t) := by
      have : outerParam (1 - s) = 1 - s / (1 + s) := by
        have e2 : (2 : ℝ) - (1 - s) = 1 + s := by ring
        have e3 : (1 : ℝ) + s ≠ 0 := by positivity
        rw [outerParam_of_ge (by linarith), e2]
        field_simp
        ring
      simp [outerFlip, this]
    constructor
    · show outerInv (ψ (a j (outerFlip (s, t)))) =
        coneArc (outerInv (ψ (a j (outerFlip (0, t))))) (-s)
      rw [e0, es, hfix _ (hmem0 j _ (hneg t ht)) (hlat0 j _ (hneg t ht)), k0,
        outerInv_coneArc hψid (hmem0 j _ (hneg t ht)) (hlat0 j _ (hneg t ht)) hs1]
    · show outerInv (ψ (a j (outerFlip (1 - s, t)))) =
        coneArc (outerInv (ψ (a j (outerFlip (1, t))))) (-s)
      rw [e1, es', hfix _ (hmem1 j _ (hneg t ht)) (hlat1 j _ (hneg t ht)), k1,
        outerInv_coneArc hψid (hmem1 j _ (hneg t ht)) (hlat1 j _ (hneg t ht)) hs1]

/-- A coned link of rectangles of type `m'` gives an outer system of type `m'`. -/
theorem exists_isOuterSystem_of_isConedMatched {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    {m' : Equiv.Perm (Fin (2 * n))} {ε : ℝ} (hε : 0 < ε) {L : Set E3}
    (hL : IsConedMatched ξ ε m' L) :
    ∃ (ε' : ℝ) (c : Fin n → ℝ × ℝ → E3), 0 < ε' ∧ IsOuterSystem ε' ξ m' c := by
  obtain ⟨a, ha, hcone, -, hmatch⟩ := hL
  have hsm : ∀ j, ContDiffOn ℝ ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1) := fun j =>
    contMDiffOn_iff_contDiffOn.1 (ha.2.2.1 j)
  obtain ⟨δ, hδ, hpush⟩ := exists_pushOff
  obtain ⟨c', hc', hc'δ⟩ := exists_notMem_arcSet hsm hδ
  obtain ⟨ψ, hψs, hψi, hψd, hψc, hψid, hψball⟩ := hpush c' hc'δ
  exact ⟨min ε (1 / 3), _, lt_min hε (by norm_num),
    isOuterSystem_outerInv hξ hside ha hcone hmatch hc' hψs hψi hψd hψc hψid hψball⟩

/-- **Outer systems exist**, for every matching realised by a relative link. -/
theorem exists_isOuterSystem {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) (m' : Matching n)
    (hex : ∃ L : Set E3, IsMatched ξ m'.1 L) :
    ∃ (ε : ℝ) (c : Fin n → ℝ × ℝ → E3), 0 < ε ∧ IsOuterSystem ε ξ m'.1 c := by
  obtain ⟨L, hL⟩ := hex
  obtain ⟨ε, L', hε, hL', -⟩ := exists_isConedMatched ξ hξ hside hL
  exact exists_isOuterSystem_of_isConedMatched hξ hside hε hL'

end RelKauffmanCylinder

end Skein
