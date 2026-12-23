/-
The index of the plane over a closed orbit of the ellipsoid.
-/
import Canon.Lemmas.EmbeddedContact.ECHIndex.Exists
import Canon.Lemmas.EmbeddedContact.FramedFlow
import Canon.Manifold3.ConleyZehnder.Sanity
import Canon.Models.FurtherNotions.EllipsoidCrossing

/-!
# The index of the plane of the ellipsoid

In the frame `(z, w) ↦ (-w̄, z̄)` of the contact planes the linearised flow along the first circle
is a rotation, the relative Chern number of the plane over this circle is `0` and its relative
self-intersection number `-1`.  So the plane taken `d` times has the index
`2 ∑ k ∈ {1, …, d}, (⌊k c⌋ + 1)`.

## Main results

* `ComplementaryLemmas.EllipsoidPlane.hasOrbitIndex_firstCircle`: the indices of the covers of the circle.
* `ComplementaryLemmas.EllipsoidPlane.hasECHIndex_plane_iff`: the index of the plane taken `d` times.
-/

noncomputable section

namespace ComplementaryLemmas.EllipsoidPlane

open scoped Manifold ContDiff Topology
open Complex EmbeddedContact Filter Supplements.EllipsoidSphere Manifold Manifold3
open Manifold3.ContactSanity Set

variable {c : ℝ}

/-- The structure turns the first field to the second. -/
theorem structureMap_field (hc : 0 < c) (x : S3) : structureMap c x (field x) = field' x := by
  simpa using structureMap_combination hc x 0 1 0

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- In this frame the plane has the relative Chern number zero. -/
theorem hasRelativeChernNumber_plane (hc : 1 < c) :
    HasRelativeChernNumber (form c) field (plane hc) 0 := by
  refine ⟨isFramedSurface_plane hc, fun z => field ((plane hc).map z).2, ∅, isCompact_empty,
    empty_subset _, contMDiff_field.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
      (contMDiffOn_map hc)), fun z _ => (frame_spec (zero_lt_one.trans hc) _).1, fun z _ => rfl,
    ∅, ?_, by simp, by simp⟩
  rw [Finset.coe_empty]
  exact (Set.eq_empty_iff_forall_notMem.2 fun z hz => field_ne_zero _ hz.2).symm

end Sphere

/-! ### The covers of the orbit -/

/-- The field and its turn are a positive frame. -/
theorem isPositiveFrame_field (hc : 0 < c) (x : S3) :
    IsPositiveFrame (form c) (structureMap c) field x := by
  obtain ⟨h1, h2, h3⟩ := frame_spec hc x
  have h4 := structureMap_field hc x
  refine ⟨(GaugeAnalysis.covector_apply _ _).trans h1, ?_, ?_⟩
  · rw [h4]
    exact (GaugeAnalysis.covector_apply _ _).trans h2
  · rw [h4]
    exact (div_pos two_pos (weight_pos hc x)).trans_eq
      (h3.symm.trans (GaugeAnalysis.bilinear_apply _ _ _).symm)

/-- A vector of the contact plane in four-space. -/
theorem img_frameVector (hc : 0 < c) (x : S3) (z : ℂ) :
    img x (frameVector (structureMap c) field x z) = z.re • turned x + z.im • turned' x := by
  have h : frameVector (structureMap c) field x z =
      (0 : ℝ) • reebField c x + (z.re • field x + z.im • field' x) := by
    rw [zero_smul, zero_add, ← structureMap_field hc]
    rfl
  rw [h, img_combination, zero_smul, zero_add]

/-- **The linearised flow** along the first circle turns the frame with the speed `c + 1`. -/
theorem framedFlow_firstCircle (hc : 0 < c) {x : S3} (hx : x ∈ firstCircle) (t : ℝ) :
    framedFlow (form c) (structureMap c) field (flow c) x t =
      exp (((c + 1) * t : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ := by
  ext z
  refine injective_frameVector (isContactForm_form hc) (isPositiveFrame_field hc (flow c t x))
    ((flowDifferential_frameVector (isContactForm_form hc) (isReebFlow_flow hc)
      (isPositiveFrame_field hc x) (isPositiveFrame_field hc _) z).symm.trans
      (img_injective (flow c t x) ((img_flowDifferential c t x _).trans ?_)))
  rw [img_frameVector hc, img_frameVector hc]
  show _ = _ • turned (rotatePlanes t (c * t) x) + _ • turned' (rotatePlanes t (c * t) x)
  have h1 := Real.cos_sq_add_sin_sq t
  have e : (c + 1) * t = c * t + t := by ring
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_re, mul_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, e, Real.cos_add, Real.sin_add]
  ext i
  fin_cases i
  · simp [turned, turned', rotatePlanes, hx.1, hx.2]
  · simp [turned, turned', rotatePlanes, hx.1, hx.2]
  · simp [turned, turned', rotatePlanes, hx.1, hx.2]
    linear_combination -(Real.cos (c * t) * (z.re * (x : E4) 0 + z.im * (x : E4) 1) -
      Real.sin (c * t) * (-(z.re * (x : E4) 1) + z.im * (x : E4) 0)) * h1
  · simp [turned, turned', rotatePlanes, hx.1, hx.2]
    linear_combination -(Real.sin (c * t) * (z.re * (x : E4) 0 + z.im * (x : E4) 1) +
      Real.cos (c * t) * (-(z.re * (x : E4) 1) + z.im * (x : E4) 0)) * h1

/-- **The covers of the first circle**: in this frame the `k`-fold cover has the index
`2⌊k(c + 1)⌋ + 1`. -/
theorem hasOrbitIndex_firstCircle (hc : 0 < c) (hi : Irrational c) {k : ℕ} (hk : 0 < k) :
    HasOrbitIndex (form c) (structureMap c) field firstCircle k (2 * ⌊k * (c + 1)⌋ + 1) := by
  have hT : 0 < k * (2 * Real.pi) := by positivity
  have e : (c + 1) / (2 * Real.pi) * (k * (2 * Real.pi)) = k * (c + 1) := by field_simp
  have hn (n : ℤ) : k * (c + 1) ≠ n := fun h => by
    have h1 : Irrational (k * (c + 1)) := by
      exact_mod_cast (hi.add_natCast 1).natCast_mul hk.ne'
    exact h1.ne_int n h
  have hf : framedFlow (form c) (structureMap c) field (flow c) (flow c 0 firstPoint) =
      fun t => exp ((2 * Real.pi * ((c + 1) / (2 * Real.pi)) * t : ℝ) * I) •
        ContinuousLinearMap.id ℝ ℂ := funext fun t => by
    rw [flow_zero, framedFlow_firstCircle hc firstPoint_mem, mul_div_cancel₀ _ (by positivity)]
  refine ⟨hk, fun y _ => ⟨(frame_spec hc y).1, field_ne_zero y⟩, fun y _ => ?_,
    contMDiff_field.continuous.continuousOn, ?_, flow c, fun t => flow c t firstPoint,
    2 * Real.pi, isReebFlow_flow hc, isReebOrbit_first hc firstPoint_mem,
    range_flow_first firstPoint_mem, fun v hv => ?_, ?_⟩
  · rw [structureMap_field hc]
    exact (div_pos two_pos (weight_pos hc y)).trans_eq (frame_spec hc y).2.2.symm
  · simp only [structureMap_field hc]
    exact contMDiff_field'.continuous.continuousOn
  · by_contra h0
    rw [hf, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_eq_right₀ h0,
      exp_eq_one_iff] at hv
    obtain ⟨n, h⟩ := hv
    refine hn n (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
    have h1 := congrArg im h
    rw [mul_assoc (2 * Real.pi), e] at h1
    simp at h1
    linear_combination h1
  · rw [hf, ConleyZehnderTests.conleyZehnderIndex_elliptic hT (e ▸ hn), e]

/-! ### The index of the current -/

/-- The first odd numbers add up to a square. -/
theorem sum_odd (d : ℕ) : ∑ k ∈ Finset.Icc 1 d, (2 * (k : ℤ) - 1) = d * d := by
  induction d with
  | zero => simp
  | succ d h =>
    rw [Finset.sum_Icc_succ_top (by omega), h]
    push_cast
    ring

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The plane taken `d` times is a current from the first circle taken `d` times to nothing. -/
theorem parametrises_plane (hc : 1 < c) {d : ℕ} (hd : d ≠ 0) :
    Parametrises (form c) (structureMap c) (Finsupp.single firstCircle d) 0
      (Finsupp.single (plane hc).image d) fun _ => plane hc := by
  have hs : (Finsupp.single (plane hc).image d).support = {(plane hc).image} :=
    Finsupp.support_single _ hd
  refine ⟨fun _ => isCurve_plane hc, fun k => (Finset.mem_singleton.1 (hs ▸ k.2)).symm,
    fun _ => Finsupp.single firstCircle 1, fun _ => 0, fun _ => hasEnds_plane hc, ?_, by simp⟩
  refine ((Finset.sum_coe_sort (Finsupp.single (plane hc).image d).support
    fun S => (Finsupp.single (plane hc).image d) S • _).trans ?_).symm
  rw [hs, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The index of the plane** taken `d` times is `2 ∑ k ∈ {1, …, d}, (⌊k c⌋ + 1)`, whatever frame,
parametrisation and motion are used. -/
theorem hasECHIndex_plane_iff (hc : 1 < c) (hi : Irrational c) {d : ℕ} (hd : d ≠ 0) (n : ℤ) :
    HasECHIndex (form c) (structureMap c) (Finsupp.single firstCircle d) 0
      (Finsupp.single (plane hc).image d) n ↔ n = 2 * ∑ k ∈ Finset.Icc 1 d, (⌊k * c⌋ + 1) := by
  have h0 : 0 < c := zero_lt_one.trans hc
  have h : HasECHIndex (form c) (structureMap c) (Finsupp.single firstCircle d) 0
      (Finsupp.single (plane hc).image d) (2 * ∑ k ∈ Finset.Icc 1 d, (⌊k * c⌋ + 1)) := by
    refine ⟨isCompatibleStructure_structureMap h0, field, contMDiff_field,
      fun x => (frame_spec h0 x).1, fun _ => plane hc, parametrises_plane hc hd, fun _ => 0,
      fun _ _ => -1, fun _ k => 2 * ⌊k * (c + 1)⌋ + 1, fun _ => hasRelativeChernNumber_plane hc,
      fun _ _ => hasRelativeIntersection_plane hc, fun C hC k hk => ?_, ?_⟩
    · obtain rfl : C = firstCircle := by simpa [Finsupp.support_single _ hd] using hC
      exact hasOrbitIndex_firstCircle h0 hi (Finset.mem_Icc.1 hk).1
    · have hs : (Finsupp.single (plane hc).image d).support = {(plane hc).image} :=
        Finsupp.support_single _ hd
      have h1 : ∑ i : ↥(Finsupp.single (plane hc).image d).support,
          (Finsupp.single (plane hc).image d (i : Set (ℝ × S3)) : ℤ) = d := by
        rw [Finset.sum_coe_sort _ fun S => (Finsupp.single (plane hc).image d S : ℤ), hs]
        simp
      have h2 (k : ℕ) : 2 * ⌊(k : ℝ) * (c + 1)⌋ + 1 =
          2 * (⌊(k : ℝ) * c⌋ + 1) + (2 * (k : ℤ) - 1) := by
        rw [mul_add, mul_one, Int.floor_add_natCast]
        ring
      simp only [indexValue, coverSum, mul_zero, Finset.sum_const_zero, zero_add,
        Finsupp.support_single _ hd, Finset.sum_singleton, Finsupp.single_eq_same,
        Finsupp.support_zero, Finset.sum_empty, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum, h1,
        h2, Finset.sum_add_distrib, sum_odd]
      ring
  obtain ⟨m, -, hm⟩ := existsUnique_hasECHIndex (isContactForm_form h0)
    (isNondegenerateReeb_form h0 hi) (isCompatibleStructure_structureMap h0)
    ⟨_, parametrises_plane hc hd⟩
  exact ⟨fun h' => (hm n h').trans (hm _ h).symm, fun e => e ▸ h⟩

end Sphere

end ComplementaryLemmas.EllipsoidPlane
