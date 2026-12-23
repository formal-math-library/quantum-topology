/-
The relative Kauffman skein module of the cylinder: homotheties about the centre of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Homotheties about the centre of the cylinder

The homothety of ratio `c` about the centre of the cylinder `D² × I` multiplies the distance to
the axis by `c`.  This file gives its coordinates, its composition law, its derivative, and its
effect on the cylinder, on orientations and on coordinate balls.

## Main results

* `Skein.RelKauffmanCylinder.homothety_apply`, `Skein.RelKauffmanCylinder.homothety_radius`: the
  coordinates of a homothetic image and its distance to the axis.
* `Skein.RelKauffmanCylinder.homothety_homothety`, `Skein.RelKauffmanCylinder.homothety_injective`:
  homotheties compose by multiplying their ratios; a homothety of nonzero ratio is injective.
* `Skein.RelKauffmanCylinder.contDiff_homothety`, `Skein.RelKauffmanCylinder.hasFDerivAt_homothety`:
  homotheties are smooth, with derivative the multiplication by the ratio.
* `Skein.RelKauffmanCylinder.mem_interior_cyl_of_lt`,
  `Skein.RelKauffmanCylinder.sq_add_sq_lt_one_of_mem_interior_cyl`: the open cylinder lies in the
  interior of the cylinder, and interior points lie at distance less than `1` from the axis.
* `Skein.RelKauffmanCylinder.homothety_mem_interior_cyl`,
  `Skein.RelKauffmanCylinder.homothety_mem_interior_cyl_of_mem_interior`,
  `Skein.RelKauffmanCylinder.homothety_notMem_cyl`: homotheties and the cylinder.
* `Skein.RelKauffmanCylinder.mem_regionBoundary_cyl_iff_frontier`: the boundary of the cylinder as
  a region is its frontier.
* `Skein.RelKauffmanCylinder.preserves_homothety`: a homothety of positive ratio preserves every
  orientation of space.
* `Skein.RelKauffmanCylinder.isOrientedBall_homothety_comp`: an oriented coordinate ball followed
  by a homothety of positive ratio is an oriented coordinate ball.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Coordinates, composition, injectivity -/

/-- The coordinates of the image of a point under a homothety about the centre. -/
theorem homothety_apply (c : ℝ) (p : E3) :
    homothety c p 0 = c * p 0 ∧ homothety c p 1 = c * p 1 ∧
      homothety c p 2 = 1 / 2 + c * (p 2 - 1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := ctr_apply
  simp [homothety, h0, h1, h2]

/-- The homothety of ratio `1` is the identity. -/
theorem homothety_one (p : E3) : homothety 1 p = p := by
  simp [homothety]

/-- Homotheties about the centre compose by multiplying their ratios. -/
theorem homothety_homothety (c d : ℝ) (p : E3) :
    homothety c (homothety d p) = homothety (c * d) p := by
  simp [homothety, mul_smul]

/-- A cone arc is a homothety. -/
theorem coneArc_eq_homothety (p : E3) (s : ℝ) : coneArc p s = homothety (1 - s) p := rfl

/-- A homothety of non-zero ratio is injective. -/
theorem homothety_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (homothety c) := by
  intro p q h
  have h1 := congrArg (homothety c⁻¹) h
  rwa [homothety_homothety, homothety_homothety, inv_mul_cancel₀ hc, homothety_one,
    homothety_one] at h1

/-- The square of the distance to the axis is multiplied by the square of the ratio. -/
theorem homothety_radius (c : ℝ) (p : E3) :
    homothety c p 0 ^ 2 + homothety c p 1 ^ 2 = c ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
  obtain ⟨h0, h1, -⟩ := homothety_apply c p
  rw [h0, h1]
  ring

/-! ## Homotheties and the cylinder -/

/-- The open cylinder lies in the interior of the cylinder. -/
theorem mem_interior_cyl_of_lt {p : E3} (hr : p 0 ^ 2 + p 1 ^ 2 < 1) (h0 : 0 < p 2) (h1 : p 2 < 1) :
    p ∈ interior cyl := by
  have hopen : IsOpen {q : E3 | q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 2 ∧ q 2 < 1} := by
    have cr : Continuous fun q : E3 => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
    have c2 : Continuous fun q : E3 => q 2 := by fun_prop
    exact (isOpen_lt cr continuous_const).inter
      ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))
  have hsub : {q : E3 | q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 2 ∧ q 2 < 1} ⊆ cyl :=
    fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  exact interior_maximal hsub hopen ⟨hr, h0, h1⟩

/-- A homothety of ratio in `[0, 1)` maps the cylinder into its interior. -/
theorem homothety_mem_interior_cyl {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) {p : E3} (hp : p ∈ cyl) :
    homothety c p ∈ interior cyl := by
  obtain ⟨hr, hz0, hz1⟩ := hp
  refine mem_interior_cyl_of_lt ?_ ?_ ?_
  · rw [homothety_radius]
    have : c ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · rw [(homothety_apply c p).2.2]
    nlinarith
  · rw [(homothety_apply c p).2.2]
    nlinarith

/-- A homothety of ratio in `(0, 1]` maps the interior of the cylinder into itself. -/
theorem homothety_mem_interior_cyl_of_mem_interior {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) {p : E3}
    (hp : p ∈ interior cyl) : homothety c p ∈ interior cyl := by
  rcases h1.lt_or_eq with h | rfl
  · exact homothety_mem_interior_cyl h0.le h (interior_subset hp)
  · rwa [homothety_one]

/-- A point at distance `1` from the axis is moved out of the cylinder by a homothety of ratio
greater than `1`. -/
theorem homothety_notMem_cyl {c : ℝ} (hc : 1 < c) {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    homothety c p ∉ cyl := by
  intro h
  have h1 := h.1
  rw [homothety_radius, hp] at h1
  nlinarith

/-- The image of a set under a map into the interior of the cylinder followed by a homothety of
ratio in `(0, 1]` lies in the interior of the cylinder. -/
theorem image_homothety_comp_subset_interior_cyl {φ : E3 → E3} {S : Set E3}
    (h : φ '' S ⊆ interior cyl) {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    (homothety c ∘ φ) '' S ⊆ interior cyl := by
  rintro x ⟨y, hy, rfl⟩
  exact homothety_mem_interior_cyl_of_mem_interior h0 h1 (h (mem_image_of_mem φ hy))

/-- An interior point of the cylinder lies at distance less than `1` from its axis. -/
theorem sq_add_sq_lt_one_of_mem_interior_cyl {p : E3} (hp : p ∈ interior cyl) :
    p 0 ^ 2 + p 1 ^ 2 < 1 := by
  have hc : Continuous fun δ : ℝ => homothety (1 + δ) p := by
    unfold homothety
    fun_prop
  have hmem : (fun δ : ℝ => homothety (1 + δ) p) ⁻¹' cyl ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds
      (by rw [add_zero, homothety_one]; exact mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hδ : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 : homothety (1 + ε / 2) p 0 ^ 2 + homothety (1 + ε / 2) p 1 ^ 2 ≤ 1 := (hball hδ).1
  rw [homothety_radius] at h1
  by_contra hcon
  rw [not_lt] at hcon
  have h3 : 1 < (1 + ε / 2) ^ 2 := by nlinarith [half_pos hε]
  have h4 := mul_le_mul_of_nonneg_left hcon (sq_nonneg (1 + ε / 2))
  linarith

/-- The boundary of the cylinder as a region of Euclidean space is its frontier. -/
theorem mem_regionBoundary_cyl_iff_frontier (p : E3) :
    p ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ p ∈ frontier cyl := by
  simp [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- An interior point of the cylinder is not on its boundary. -/
theorem notMem_regionBoundary_of_mem_interior {p : E3} (hp : p ∈ interior cyl) :
    p ∉ regionBoundary 𝓘(ℝ, E3) cyl := by
  rw [mem_regionBoundary_cyl_iff_frontier]
  exact fun h => h.2 hp

/-- A point of the cylinder off its boundary is an interior point. -/
theorem mem_interior_of_notMem_regionBoundary {p : E3} (hp : p ∈ cyl)
    (h : p ∉ regionBoundary 𝓘(ℝ, E3) cyl) : p ∈ interior cyl := by
  rw [mem_regionBoundary_cyl_iff_frontier] at h
  by_contra hi
  exact h ⟨subset_closure hp, hi⟩

/-! ## Smoothness and orientation -/

/-- Homotheties are smooth. -/
theorem contDiff_homothety (c : ℝ) : ContDiff ℝ ∞ (homothety c) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul c)

/-- The derivative of a homothety is the multiplication by its ratio. -/
theorem hasFDerivAt_homothety (c : ℝ) (x : E3) :
    HasFDerivAt (homothety c) (c • ContinuousLinearMap.id ℝ E3) x :=
  (((hasFDerivAt_id x).sub_const ctr).const_smul c).const_add ctr

/-- A homothety of positive ratio preserves every orientation of space. -/
theorem preserves_homothety (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {c : ℝ} (hc : 0 < c) :
    o.Preserves o (homothety c) := by
  intro x
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff (homothety c) x (o.toFun x)
    (o.toFun (homothety c x))).2 (Or.inl ⟨?_, ?_⟩)
  · rw [(hasFDerivAt_homothety c x).fderiv]
    have hlin : ((c • ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
        c • LinearMap.id := rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hc _
  · exact Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace 𝓘(ℝ, E3) o.toFun
      o.locally_const _ _

/-- An oriented coordinate ball followed by a homothety of positive ratio is an oriented
coordinate ball. -/
theorem isOrientedBall_homothety_comp {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) {c : ℝ} (hc : 0 < c) : IsOrientedBall o (homothety c ∘ φ) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  refine ⟨(contDiff_homothety c).contMDiff.comp h1, fun x => ?_, ?_⟩
  · exact (preserves_homothety o hc (φ x)).comp (h2 x)
      ((contDiff_homothety c).contMDiff.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
  · intro p hp q hq hpq
    exact h3 hp hq (homothety_injective hc.ne' hpq)

end RelKauffmanCylinder

end Skein
