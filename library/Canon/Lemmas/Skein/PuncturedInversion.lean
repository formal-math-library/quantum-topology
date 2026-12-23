/-
The point at infinity of the half-plane without the origin as a second boundary puncture.
-/
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.HalfPlaneCircleArcs
import Canon.Lemmas.Skein.VerticalArcLift
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The point at infinity of the half-plane without the origin

The closed half-plane `{x₀ ≥ 0}` without the origin is a closed disc without two points of its
boundary, the origin and the point at infinity: it is the bigon.  The origin is a boundary
puncture of it (`Skein.PuncturedBoundary.isOrientedCorner_incl`), and so is the point at
infinity: the inversion `z ↦ 1 / z`, in real coordinates
`(x₀, x₁) ↦ (x₀, -x₁) / (x₀² + x₁²)`, is an orientation-preserving map of the half-plane without
the origin that exchanges its two ends, so it is a chart at the point at infinity.

The arc of parabola `4 x₀ = 1 - x₁²` around the origin and its image under the inversion are
isotopic arcs: both join the two boundary half-lines, over which the heights of the ends can be
exchanged freely, and the arc of parabola is pushed to its image along the rays from the origin.
So one and the same isotopy class is a corner arc at the origin, read from the half-line
`x₁ < 0` to the half-line `x₁ > 0`, and a corner arc at the point at infinity, read in the
opposite direction.

## Main definitions and statements

* `Skein.PuncturedInversion.inv`: the inversion of the closed half-plane; it is smooth away from
  the origin (`contMDiffOn_inv`), preserves the orientation (`preservesAt_inv`) and is an
  involution (`inv_inv`).
* `Skein.PuncturedInversion.isOrientedCorner_incl_comp_inv`: the inversion is an
  orientation-preserving chart at a boundary puncture, the point at infinity.
* `Skein.farTangle μ ν`: the vertical ribbon over the image of the arc of parabola, rising from
  height `0` over `(0, 1)` to height `1` over `(0, -1)`, as a stated tangle; its bands and ends
  (`farTangle_bands`, `farTangle_ends`) are the images of the standard corner arc and of its
  ends under the inversion.
* `Skein.PuncturedInversion.connectedComponentIn_boundary_ne`: the points `(0, -1)` and `(0, 1)`
  lie on different boundary edges.
* `Skein.PuncturedInversion.class_farTangle_eq`: the arc around the point at infinity with the
  labels `μ`, `ν` is isotopic to the arc around the origin with the labels `ν`, `μ`.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Skein.PuncturedInversion

open Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary Skein.PuncturedBoundary

/-! ### The inversion of the plane -/

/-- The square of the norm of a point of the plane. -/
theorem norm_sq_eq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The map `z ↦ 1 / z` of the plane in real coordinates,
`(z₀, z₁) ↦ (z₀, -z₁) / (z₀² + z₁²)`: the inversion in the unit circle followed by the reflection
in the first axis.  The origin is sent to itself. -/
def invPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stretchLin (-1) (EuclideanGeometry.inversion 0 1 z)

/-- The inversion in the unit circle in coordinates. -/
theorem inversion_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    EuclideanGeometry.inversion 0 1 z i = z i / (z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    PiLp.smul_apply, smul_eq_mul, div_pow, one_pow, norm_sq_eq]
  ring

/-- The first coordinate of `1 / z`. -/
theorem invPlane_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    invPlane z 0 = z 0 / (z 0 ^ 2 + z 1 ^ 2) := by
  rw [invPlane, stretchLin_apply_zero, inversion_apply]

/-- The second coordinate of `1 / z`. -/
theorem invPlane_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    invPlane z 1 = -z 1 / (z 0 ^ 2 + z 1 ^ 2) := by
  rw [invPlane, stretchLin_apply_one, inversion_apply]
  ring

/-- Away from the origin the map `z ↦ 1 / z` of the plane is smooth. -/
theorem contDiffAt_invPlane {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ invPlane z :=
  (stretchLin (-1)).contDiff.contDiffAt.comp z
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hz)

/-- Away from the origin the derivative of `z ↦ 1 / z` has positive determinant. -/
theorem det_fderiv_invPlane_pos {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    0 < LinearMap.det (fderiv ℝ invPlane z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : EuclideanSpace ℝ (Fin 2)))
    (R := 1) hz
  have h1 : HasFDerivAt invPlane ((stretchLin (-1)).comp ((1 / dist z 0) ^ 2 •
      ((ℝ ∙ (z - 0))ᗮ.reflection : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))) z :=
    (stretchLin (-1)).hasFDerivAt.comp z hd
  have hz' : z - 0 ≠ 0 := by simpa using hz
  have hc : (0 : ℝ) < (1 / dist z 0) ^ 2 := by
    have : 0 < dist z 0 := dist_pos.2 hz
    positivity
  rw [h1.fderiv]
  have e : (((stretchLin (-1)).comp ((1 / dist z 0) ^ 2 •
      ((ℝ ∙ (z - 0))ᗮ.reflection : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (stretchLin (-1) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((1 / dist z 0) ^ 2 • ((ℝ ∙ (z - 0))ᗮ.reflection).toLinearMap) := by
    ext v
    simp
  rw [e, LinearMap.det_comp, det_stretchLin, LinearMap.det_smul, Submodule.det_reflection,
    Submodule.orthogonal_orthogonal, finrank_span_singleton hz']
  have : 0 < ((1 / dist z 0) ^ 2) ^ finrank ℝ (EuclideanSpace ℝ (Fin 2)) := pow_pos hc _
  linarith

/-! ### The inversion of the half-plane -/

/-- The map `z ↦ 1 / z` of the closed half-plane `{x₀ ≥ 0}`, in real coordinates
`(x₀, x₁) ↦ (x₀, -x₁) / (x₀² + x₁²)`.  It exchanges the two ends of the half-plane without the
origin, the origin and the point at infinity; the origin itself is sent to the origin. -/
def inv (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨invPlane x.1, by
    rw [invPlane_apply_zero]
    exact div_nonneg x.2 (by positivity)⟩

/-- The first coordinate of the image of a point under the inversion. -/
theorem inv_val_zero (x : EuclideanHalfSpace 2) :
    (inv x).val 0 = x.val 0 / (x.val 0 ^ 2 + x.val 1 ^ 2) :=
  invPlane_apply_zero x.1

/-- The second coordinate of the image of a point under the inversion. -/
theorem inv_val_one (x : EuclideanHalfSpace 2) :
    (inv x).val 1 = -x.val 1 / (x.val 0 ^ 2 + x.val 1 ^ 2) :=
  invPlane_apply_one x.1

/-- The square of the distance to the origin of a point other than the origin is positive. -/
theorem sq_add_sq_pos {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    0 < x.val 0 ^ 2 + x.val 1 ^ 2 := by
  rcases val_ne_zero_of_ne hx with h | h <;> positivity

/-- The inversion sends no point other than the origin to the origin. -/
theorem inv_ne_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : inv x ≠ 0 := by
  have hpos := sq_add_sq_pos hx
  rcases val_ne_zero_of_ne hx with h | h
  · exact ne_zero_of_val (Or.inl (by rw [inv_val_zero]; exact div_ne_zero h hpos.ne'))
  · refine ne_zero_of_val (Or.inr ?_)
    rw [inv_val_one]
    exact div_ne_zero (neg_ne_zero.2 h) hpos.ne'

/-- The inversion is an involution of the half-plane without the origin. -/
theorem inv_inv {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : inv (inv x) = x := by
  have hpos := sq_add_sq_pos hx
  refine ext_val ?_ ?_
  · rw [inv_val_zero, inv_val_zero, inv_val_one]
    field_simp
  · rw [inv_val_one, inv_val_zero, inv_val_one]
    field_simp

/-- Read through the model, the inversion of the half-plane is the inversion of the plane. -/
theorem model_inv {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (inv ((𝓡∂ 2).symm y)) = invPlane y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- A point of the half-plane other than the origin is not the origin of the plane. -/
theorem val_ne_zero {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : x.1 ≠ 0 :=
  fun h => hx (Subtype.ext h)

/-- Away from the origin the inversion of the half-plane is continuous. -/
theorem continuousAt_inv {x : EuclideanHalfSpace 2} (hx : x ≠ 0) : ContinuousAt inv x := by
  refine Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 ?_
  exact (contDiffAt_invPlane (val_ne_zero hx)).continuousAt.comp continuous_subtype_val.continuousAt

/-- Away from the origin the inversion of the half-plane is smooth. -/
theorem contMDiffOn_inv : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ inv {0}ᶜ := by
  have he : OpenPartialHomeomorph.refl (EuclideanHalfSpace 2) ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) (H := EuclideanHalfSpace 2)
      (M := EuclideanHalfSpace 2) (x := 0)
    rwa [chartAt_self_eq] at this
  rw [contMDiffOn_iff_of_mem_maximalAtlas' he he (by simp) (by simp [MapsTo])]
  rintro y ⟨x, hx, rfl⟩
  have hy : (OpenPartialHomeomorph.refl (EuclideanHalfSpace 2)).extend (𝓡∂ 2) x = x.1 := rfl
  rw [hy]
  refine (contDiffAt_invPlane (val_ne_zero hx)).contDiffWithinAt.congr (fun z hz => ?_) ?_
  · obtain ⟨w, -, rfl⟩ := hz
    exact model_inv (mem_range_self w)
  · exact model_inv (mem_range_self x)

/-- Away from the origin the inversion of the half-plane preserves the standard orientation. -/
theorem preservesAt_inv {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation inv x := by
  obtain ⟨-, hD⟩ := Manifold.mfderiv_modelSpace_of_eqOn (I := 𝓡∂ 2) (continuousAt_inv hx)
    ((contDiffAt_invPlane (val_ne_zero hx)).differentiableAt (by simp)) fun y hy => model_inv hy
  have hpos := det_fderiv_invPlane_pos (val_ne_zero hx)
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Fintype.card_fin _
  have hu : IsUnit (LinearMap.det (fderiv ℝ invPlane x.1 :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) := hpos.ne'.isUnit
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.equivOfIsUnitDet hu
  refine ⟨A, fun v => ?_, ?_⟩
  · exact (LinearMap.equivOfIsUnitDet_apply hu v).trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    refine (_root_.Orientation.map_eq_iff_det_pos _ A hcard).2 ?_
    rw [LinearMap.coe_equivOfIsUnitDet]
    exact hpos

/-! ### The inversion as a chart at the point at infinity -/

/-- The coordinates of the image of the boundary point `(0, b)`, `b ≠ 0`, under the inversion:
it is the boundary point `(0, -1 / b)`. -/
theorem inv_bd {b : ℝ} (hb : b ≠ 0) : inv (bd b) = bd (-1 / b) := by
  refine ext_val ?_ ?_
  · rw [inv_val_zero]
    simp [bd]
  · rw [inv_val_one]
    simp only [bd, pt_val_zero, pt_val_one]
    field_simp
    ring

/-- **The point at infinity is a boundary puncture of the half-plane without the origin.**  The
inversion `z ↦ 1 / z`, as a map to the half-plane without the origin, is an
orientation-preserving chart at this puncture: a point that tends to the origin is sent to a
point that leaves every compact part, and the image of the standard curve joins the two
half-lines of the boundary, so it cuts off no half-disc. -/
theorem isOrientedCorner_incl_comp_inv :
    IsOrientedCorner (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (incl ∘ inv) := by
  refine ⟨?_, fun x hx => ?_, ?_, fun x hx => ?_, ?_⟩
  · exact contMDiffOn_incl.comp contMDiffOn_inv fun x hx => inv_ne_zero hx
  · have h1 := preservesAt_incl halfPlaneOrientation (inv_ne_zero hx)
    have h2 := preservesAt_inv hx
    exact Manifold.Orientation.PreservesAt.comp h1 h2
      (((contMDiffOn_incl _ (inv_ne_zero hx)).contMDiffAt
        (isOpen_compl_zero.mem_nhds (inv_ne_zero hx))).mdifferentiableAt (by simp))
      (((contMDiffOn_inv _ hx).contMDiffAt (isOpen_compl_zero.mem_nhds hx)).mdifferentiableAt
        (by simp))
  · have hk : Continuous fun y : puncturedHalfPlane => inv (y : EuclideanHalfSpace 2) :=
      continuous_iff_continuousAt.2 fun y =>
        (continuousAt_inv y.2).comp continuous_subtype_val.continuousAt
    have hkg : (fun y : puncturedHalfPlane => inv (y : EuclideanHalfSpace 2)) ∘
        (standardHalfDisc \ {0}).domRestrict (incl ∘ inv) = Subtype.val := by
      funext x
      change inv ((incl (inv x.1) : puncturedHalfPlane) : EuclideanHalfSpace 2) = x.1
      rw [coe_incl (inv_ne_zero x.2.2), inv_inv x.2.2]
    have hval : (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) ∘
        (standardHalfDisc \ {0}).domRestrict (incl ∘ inv) = fun x => inv x.1 := by
      funext x
      exact coe_incl (inv_ne_zero x.2.2)
    have hcont : Continuous ((standardHalfDisc \ {0}).domRestrict (incl ∘ inv)) := by
      refine continuous_induced_rng.2 ?_
      rw [hval]
      exact continuous_iff_continuousAt.2 fun x =>
        (continuousAt_inv x.2.2).comp continuous_subtype_val.continuousAt
    refine ⟨Topology.IsEmbedding.of_comp hcont hk ?_, ?_⟩
    · rw [hkg]
      exact Topology.IsEmbedding.subtypeVal
    · have hr : range ((standardHalfDisc \ {0}).domRestrict (incl ∘ inv)) =
          (fun y : puncturedHalfPlane => inv (y : EuclideanHalfSpace 2)) ⁻¹' standardHalfDisc := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          change inv ((incl (inv x.1) : puncturedHalfPlane) : EuclideanHalfSpace 2) ∈
            standardHalfDisc
          rw [coe_incl (inv_ne_zero x.2.2), inv_inv x.2.2]
          exact x.2.1
        · intro hy
          refine ⟨⟨inv (y : EuclideanHalfSpace 2), hy, inv_ne_zero y.2⟩, ?_⟩
          change incl (inv (inv (y : EuclideanHalfSpace 2))) = y
          rw [inv_inv y.2, incl_coe]
      rw [hr]
      exact isClosed_standardHalfDisc.preimage hk
  · change incl (inv x) ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0
    rw [incl_mem_boundary_iff (inv_ne_zero hx), inv_val_zero, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right (sq_add_sq_pos hx).ne', Or.inl⟩
  · rintro ⟨ψ', hψ', he⟩
    have hmem : ∀ b : ℝ, b ^ 2 = 1 → incl (inv (bd b)) ∈ (incl ∘ inv) '' cornerCurve := by
      intro b hb
      refine mem_image_of_mem (incl ∘ inv) ?_
      change 4 * (bd b).val 0 = 1 - (bd b).val 1 ^ 2
      simp only [bd, pt_val_zero, pt_val_one, hb]
      norm_num
    have hcoe : ∀ b : ℝ, b ≠ 0 → (incl (inv (bd b)) : EuclideanHalfSpace 2) = bd (-1 / b) :=
      fun b hb => (coe_incl (inv_ne_zero (ne_zero_of_val (Or.inr (by simpa [bd] using hb))))).trans
        (inv_bd hb)
    refine image_ne_of_mul_neg hψ'.1.continuous hψ'.2.2.2 cornerCurve (hmem 1 (by norm_num))
      (hmem (-1) (by norm_num)) ?_ ?_ ?_ he
    · rw [hcoe 1 one_ne_zero]
      simp [bd]
    · rw [hcoe (-1) (by norm_num)]
      simp [bd]
    · rw [hcoe 1 one_ne_zero, hcoe (-1) (by norm_num)]
      simp [bd]

/-! ### The arc around the point at infinity as a stated tangle -/

/-- The image under the inversion of the arc of parabola `t ↦ (t (1 - t), 2 t - 1)`, as a curve
of the half-plane without the origin: it runs from the boundary point `(0, 1)` through the point
`(4, 0)` to the boundary point `(0, -1)`, counterclockwise around the point at infinity. -/
def far (t : ℝ) : puncturedHalfPlane :=
  (incl ∘ inv) (arch (fun t => 2 * t - 1) t)

/-- The underlying point of the curve around the point at infinity. -/
theorem coe_far (t : ℝ) : (far t : EuclideanHalfSpace 2) = inv (arch (fun t => 2 * t - 1) t) :=
  coe_incl (inv_ne_zero (arch_ne_zero t))

/-- The inversion brings the curve around the point at infinity back to the arc of parabola. -/
theorem inv_coe_far (t : ℝ) : inv (far t : EuclideanHalfSpace 2) = arch (fun t => 2 * t - 1) t := by
  rw [coe_far, inv_inv (arch_ne_zero t)]

/-- The vertical band over the curve around the point at infinity, with heights going from `0`
to `1` and half-width `1/4`, is a boundary tangle of the thickened half-plane without the
origin. -/
theorem isTangleParam_farArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand far (fun t => t) (1 / 4)) := by
  have hg : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ far (Icc 0 1) :=
    (contMDiffOn_incl.comp contMDiffOn_inv fun x hx => inv_ne_zero hx).comp (contMDiffOn_arch hg)
      fun t _ => arch_ne_zero t
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (far t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rw [mem_boundary_iff, coe_far, inv_val_zero, div_eq_zero_iff,
      ← arch_mem_boundary_iff (fun t => 2 * t - 1) ht, Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact ⟨fun h => h.resolve_right (sq_add_sq_pos (arch_ne_zero t)).ne', Or.inl⟩
  refine isTangleParam_verticalArc _ hsm ?_ contDiffOn_id (by norm_num) ?_ hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => by norm_num)
  · intro t ht
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : puncturedHalfPlane => (inv (y : EuclideanHalfSpace 2)).val 1) (far t) := by
      have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) inv ((far t : puncturedHalfPlane) :
          EuclideanHalfSpace 2) :=
        ((contMDiffOn_inv _ (far t).2).contMDiffAt
          (isOpen_compl_zero.mem_nhds (far t).2)).mdifferentiableAt (by simp)
      exact (Manifold.mdifferentiableAt_halfSpace_coord 1 _).comp _
        (h1.comp _ ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 2) hπ
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ two_ne_zero
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const 1
    rw [mul_one] at h1
    have e : (fun y : puncturedHalfPlane => (inv (y : EuclideanHalfSpace 2)).val 1) ∘ far =
        fun s : ℝ => 2 * s - 1 := by
      funext s
      change (inv (far s : EuclideanHalfSpace 2)).val 1 = 2 * s - 1
      rw [inv_coe_far, arch_val_one]
    rw [e]
    exact h1.hasDerivWithinAt
  · intro t _ t' _ e
    have h1 := congrArg (fun y : puncturedHalfPlane => (inv (y : EuclideanHalfSpace 2)).val 1) e
    simp only [inv_coe_far, arch_val_one] at h1
    linarith

end Skein.PuncturedInversion

namespace Skein

variable {L : Type*}

open PuncturedHalfPlane PuncturedInversion in
/-- The arc around the point at infinity of the half-plane without the origin, as a stated
tangle: the vertical ribbon of half-width `1/4` over the image of the arc of parabola
`4 x₀ = 1 - x₁²` under the inversion `z ↦ 1 / z`, with the label `μ` on its end over the
boundary point `(0, 1)`, at height `0`, and the label `ν` on its end over the boundary point
`(0, -1)`, at height `1`. -/
def farTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L :=
  arcTangle isTangleParam_farArc μ ν

namespace PuncturedInversion

open PuncturedHalfPlane

/-- The bands of the arc around the point at infinity: the image under the inversion of the
set of points over the parabola `4 x₀ = 1 - x₁²` whose height differs from `(1 + x₁) / 2` by at
most `1/4`. -/
theorem farTangle_bands (μ ν : L) :
    (farTangle μ ν).1.1 = Prod.map (incl ∘ inv) id ''
      {p | 4 * p.1.1 0 = 1 - p.1.1 1 ^ 2 ∧ |p.2 - (1 + p.1.1 1) / 2| ≤ 1 / 4} := by
  rw [farTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨(arch (fun t => 2 * t - 1) t, p.2), ⟨?_, ?_⟩, ?_⟩
    · change 4 * (arch (fun t => 2 * t - 1) t).val 0 =
        1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
      rw [arch_val_zero, arch_val_one, max_eq_left h0]
      ring
    · change |p.2 - (1 + (arch (fun t => 2 * t - 1) t).val 1) / 2| ≤ 1 / 4
      rw [arch_val_one]
      have e2 : (1 + (2 * t - 1)) / 2 = t := by ring
      rw [e2]
      exact hp
    · exact Prod.ext e.symm rfl
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    have hx : 0 ≤ q.1.1 0 := q.1.2
    have hb := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : q.1.1 1 * q.1.1 1 ≤ 1)
    rw [abs_le] at hb
    have ht : (q.1.1 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h0 : 0 ≤ (q.1.1 1 + 1) / 2 * (1 - (q.1.1 1 + 1) / 2) :=
      mul_nonneg ht.1 (by linarith [ht.2])
    have hq : q.1 = arch (fun t => 2 * t - 1) ((q.1.1 1 + 1) / 2) := by
      refine ext_val ?_ ?_
      · rw [arch_val_zero, max_eq_left h0]
        linarith
      · rw [arch_val_one]
        ring
    refine ⟨(q.1.1 1 + 1) / 2, ht, ?_, ?_⟩
    · change (incl ∘ inv) q.1 = far ((q.1.1 1 + 1) / 2)
      rw [far, ← hq]
    · have e2 : (q.1.1 1 + 1) / 2 = (1 + q.1.1 1) / 2 := by ring
      rw [e2]
      exact h2

/-- The ends of the arc around the point at infinity: the image under the inversion of the
vertical segment of heights `[-1/4, 1/4]` over the boundary point `(0, -1)` has the label `μ`,
and the image of the vertical segment of heights `[3/4, 5/4]` over the boundary point `(0, 1)`
has the label `ν`. -/
theorem farTangle_ends (μ ν : L) :
    (farTangle μ ν).1.2 = addEnds (fun _ => ∅)
      (Prod.map (incl ∘ inv) id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4})
      (Prod.map (incl ∘ inv) id '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4}) μ ν := by
  have a0 : (arch (fun t => 2 * t - 1) 0).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have a1 : (arch (fun t => 2 * t - 1) 0).val 1 = -1 := by
    rw [arch_val_one]
    norm_num
  have b0 : (arch (fun t => 2 * t - 1) 1).val 0 = 0 := by
    rw [arch_val_zero]
    norm_num
  have b1 : (arch (fun t => 2 * t - 1) 1).val 1 = 1 := by
    rw [arch_val_one]
    norm_num
  funext l
  ext p
  rw [farTangle, mem_arcTangle_ends]
  simp only [addEnds, mem_union, mem_empty_iff_false, false_or, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · refine Or.inl ⟨⟨(arch (fun t => 2 * t - 1) 0, 0 + 1 / 4 * s), ⟨a0, a1, ?_⟩, ?_⟩, hl⟩
      · change |0 + 1 / 4 * s| ≤ 1 / 4
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      · rfl
    · refine Or.inr ⟨⟨(arch (fun t => 2 * t - 1) 1, 1 + 1 / 4 * s), ⟨b0, b1, ?_⟩, ?_⟩, hl⟩
      · change |1 + 1 / 4 * s - 1| ≤ 1 / 4
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      · rfl
  · rintro (⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩ | ⟨⟨q, ⟨h0, h1, h2⟩, rfl⟩, hl⟩)
    · rw [abs_le] at h2
      refine ⟨4 * q.2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inl ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 0 := ext_val (h0.trans a0.symm) (h1.trans a1.symm)
      refine Prod.ext ?_ ?_
      · change far 0 = (incl ∘ inv) q.1
        rw [far, hq]
      · change 0 + 1 / 4 * (4 * q.2) = q.2
        ring
    · rw [abs_le] at h2
      refine ⟨4 * (q.2 - 1), ⟨by linarith [h2.1], by linarith [h2.2]⟩, Or.inr ⟨hl, ?_⟩⟩
      have hq : q.1 = arch (fun t => 2 * t - 1) 1 := ext_val (h0.trans b0.symm) (h1.trans b1.symm)
      refine Prod.ext ?_ ?_
      · change far 1 = (incl ∘ inv) q.1
        rw [far, hq]
      · change 1 + 1 / 4 * (4 * (q.2 - 1)) = q.2
        ring

/-! ### The two ends of the arcs lie on different boundary edges -/

/-- The two end points `(0, -1)` and `(0, 1)` of the arc of parabola lie on different connected
components of the boundary of the half-plane without the origin, its two open half-lines. -/
theorem connectedComponentIn_boundary_ne :
    connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 1) := by
  intro h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := (PuncturedBoundary.curve_mem_boundary_iff z0).2 (Or.inl rfl)
  have h1 := (PuncturedBoundary.curve_mem_boundary_iff z1).2 (Or.inr rfl)
  have hmem : curve 1 ∈
      connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) (curve 0) := by
    rw [h]
    exact mem_connectedComponentIn h1
  have hf : Continuous fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1 :=
    continuous_val_one.comp continuous_subtype_val
  have himg := (isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary puncturedHalfPlane)
    (x := curve 0)).image _ hf.continuousOn
  have hsub := himg.Icc_subset
    ⟨curve 0, mem_connectedComponentIn h0, PuncturedBoundary.curve_val_one 0⟩
    ⟨curve 1, hmem, PuncturedBoundary.curve_val_one 1⟩
  obtain ⟨z, hz, e⟩ := hsub
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (2 * 0 - 1 : ℝ) (2 * 1 - 1))
  have hb := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
  exact z.2 (ext_val hb e)

/-! ### A radial isotopy from the arc of parabola to its image under the inversion -/

/-- The square of the distance to the origin of the point `(t (1 - t), 2 t - 1)` of the arc of
parabola. -/
def dsq (t : ℝ) : ℝ :=
  (t * (1 - t)) ^ 2 + (2 * t - 1) ^ 2

/-- The arc of parabola does not pass through the origin. -/
theorem dsq_pos (t : ℝ) : 0 < dsq t := by
  unfold dsq
  by_contra h
  have h1 : (t * (1 - t)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (t * (1 - t)), sq_nonneg (2 * t - 1)]
  have h2 : (2 * t - 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (t * (1 - t)), sq_nonneg (2 * t - 1)]
  have h3 : 2 * t - 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
  have h4 : t * (1 - t) = 0 := (pow_eq_zero_iff two_ne_zero).1 h1
  have h5 : t = 1 / 2 := by linarith
  rw [h5] at h4
  norm_num at h4

/-- The factor `|c t| ^ (-2 u)` by which the point `c t = (t (1 - t), 2 t - 1)` of the arc of
parabola is multiplied at the time `u`: it is `1` at the time `0` and the inverse of the square
of the distance to the origin at the time `1`. -/
def scale (u t : ℝ) : ℝ :=
  Real.exp (-u * Real.log (dsq t))

/-- The factor is positive. -/
theorem scale_pos (u t : ℝ) : 0 < scale u t :=
  Real.exp_pos _

/-- At the time `0` the factor is `1`. -/
theorem scale_zero (t : ℝ) : scale 0 t = 1 := by
  simp [scale]

/-- At the time `1` the factor is the inverse of the square of the distance to the origin. -/
theorem scale_one (t : ℝ) : scale 1 t = (dsq t)⁻¹ := by
  rw [scale, neg_mul, one_mul, Real.exp_neg, Real.exp_log (dsq_pos t)]

/-- At the first end point of the arc the factor is `1`. -/
theorem scale_left (u : ℝ) : scale u 0 = 1 := by
  have h : dsq 0 = 1 := by
    unfold dsq
    norm_num
  rw [scale, h, Real.log_one, mul_zero, Real.exp_zero]

/-- At the second end point of the arc the factor is `1`. -/
theorem scale_right (u : ℝ) : scale u 1 = 1 := by
  have h : dsq 1 = 1 := by
    unfold dsq
    norm_num
  rw [scale, h, Real.log_one, mul_zero, Real.exp_zero]

/-- The factor is a smooth function of the time and of the parameter of the arc. -/
theorem contDiff_scale : ContDiff ℝ ∞ fun p : ℝ × ℝ => scale p.1 p.2 := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => dsq p.2 := by
    unfold dsq
    fun_prop
  exact Real.contDiff_exp.comp (contDiff_fst.neg.mul (hd.log fun p => (dsq_pos p.2).ne'))

/-- The point `scale u t • (t (1 - t), 2 t - 1)` of the half-plane is not the origin. -/
theorem pt_scale_ne_zero (u t : ℝ) :
    HalfPlaneBand.pt (scale u t * (t * (1 - t))) (scale u t * (2 * t - 1)) ≠ 0 := by
  by_cases ht : t = 1 / 2
  · refine ne_zero_of_val (Or.inl ?_)
    have h : 0 < scale u t * (t * (1 - t)) := by
      have := scale_pos u t
      rw [ht] at this ⊢
      positivity
    rw [HalfPlaneBand.pt_val_zero, max_eq_left h.le]
    exact h.ne'
  · refine ne_zero_of_val (Or.inr ?_)
    rw [HalfPlaneBand.pt_val_one]
    exact mul_ne_zero (scale_pos u t).ne' fun h => ht (by linarith)

/-- The arc of parabola pushed along the rays from the origin: at the time `u` the point
`(t (1 - t), 2 t - 1)` is multiplied by `scale u t`.  At the time `0` this is the arc of
parabola around the origin, at the time `1` its image under the inversion, run through in the
opposite direction. -/
def radial (u t : ℝ) : puncturedHalfPlane :=
  incl (HalfPlaneBand.pt (scale u t * (t * (1 - t))) (scale u t * (2 * t - 1)))

/-- The underlying point of a point of the pushed arc. -/
theorem coe_radial (u t : ℝ) : (radial u t : EuclideanHalfSpace 2) =
    HalfPlaneBand.pt (scale u t * (t * (1 - t))) (scale u t * (2 * t - 1)) :=
  coe_incl (pt_scale_ne_zero u t)

/-- The first coordinate of a point of the pushed arc. -/
theorem radial_val_zero (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (radial u t : EuclideanHalfSpace 2).val 0 = scale u t * (t * (1 - t)) := by
  rw [coe_radial, HalfPlaneBand.pt_val_zero, max_eq_left
    (mul_nonneg (scale_pos u t).le (mul_nonneg ht.1 (by linarith [ht.2])))]

/-- The second coordinate of a point of the pushed arc. -/
theorem radial_val_one (u t : ℝ) :
    (radial u t : EuclideanHalfSpace 2).val 1 = scale u t * (2 * t - 1) := by
  rw [coe_radial, HalfPlaneBand.pt_val_one]

/-- At the time `0` the pushed arc is the arc of parabola around the origin. -/
theorem radial_zero : radial 0 = curve := by
  funext t
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [coe_radial, HalfPlaneBand.pt_val_zero, scale_zero, one_mul]
    rfl
  · rw [radial_val_one, scale_zero, one_mul]
    rfl

/-- At the time `1` the pushed arc is the curve around the point at infinity, run through in
the opposite direction. -/
theorem radial_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : radial 1 t = far (1 - t) := by
  have h0 : 0 ≤ (1 - t) * (1 - (1 - t)) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  have hd : ((1 - t) * (1 - (1 - t))) ^ 2 + (2 * (1 - t) - 1) ^ 2 = dsq t := by
    unfold dsq
    ring
  have hpos := dsq_pos t
  refine Subtype.ext (ext_val ?_ ?_)
  · rw [radial_val_zero 1 ht, coe_far, inv_val_zero, arch_val_zero, arch_val_one,
      max_eq_left h0, hd, scale_one]
    field_simp
    ring
  · rw [radial_val_one, coe_far, inv_val_one, arch_val_zero, arch_val_one, max_eq_left h0, hd,
      scale_one]
    field_simp
    ring

/-- The pushed arc depends smoothly on the time and on its parameter. -/
theorem contMDiffOn_radial :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => radial p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => scale p.1 p.2 * (p.2 * (1 - p.2)) :=
    contDiff_scale.mul (by fun_prop)
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => scale p.1 p.2 * (2 * p.2 - 1) :=
    contDiff_scale.mul (by fun_prop)
  have h1 := HalfPlaneBand.contMDiffOn_pt (T := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) hx.contDiffOn
    hy.contDiffOn fun p hp =>
      mul_nonneg (scale_pos _ _).le (mul_nonneg hp.2.1 (by linarith [hp.2.2]))
  exact contMDiffOn_incl.comp h1 fun p _ => pt_scale_ne_zero p.1 p.2

/-- At every time the vertical band of height `0` and half-width `1` over the pushed arc is a
boundary tangle of the thickened half-plane without the origin: the arc is embedded, and its
two ends lie over different boundary edges. -/
theorem isTangleParam_radial (u : ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (radial u) (fun _ => 0) 1) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs : ContDiff ℝ ∞ (scale u) := contDiff_scale.comp (contDiff_const.prodMk contDiff_id)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (radial u) (Icc 0 1) := by
    have hx : ContDiff ℝ ∞ fun t : ℝ => scale u t * (t * (1 - t)) := hs.mul (by fun_prop)
    have hy : ContDiff ℝ ∞ fun t : ℝ => scale u t * (2 * t - 1) := hs.mul (by fun_prop)
    have h1 := HalfPlaneBand.contMDiffOn_pt (T := Icc (0 : ℝ) 1) hx.contDiffOn hy.contDiffOn
      fun t ht => mul_nonneg (scale_pos _ _).le (mul_nonneg ht.1 (by linarith [ht.2]))
    exact contMDiffOn_incl.comp h1 fun t _ => pt_scale_ne_zero u t
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (radial u t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rw [mem_boundary_iff, radial_val_zero u ht, mul_eq_zero, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h | h)
      · exact absurd h (scale_pos u t).ne'
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
  have e0 : radial u 0 = curve 0 := by
    refine Subtype.ext (ext_val ?_ ?_)
    · rw [radial_val_zero u z0, PuncturedBoundary.curve_val_zero z0]
      ring
    · rw [radial_val_one, scale_left, PuncturedBoundary.curve_val_one]
      ring
  have e1 : radial u 1 = curve 1 := by
    refine Subtype.ext (ext_val ?_ ?_)
    · rw [radial_val_zero u z1, PuncturedBoundary.curve_val_zero z1]
      ring
    · rw [radial_val_one, scale_right, PuncturedBoundary.curve_val_one]
      ring
  refine isTangleParam_verticalArc _ hsm ?_ contDiffOn_const one_pos ?_ hbd
    ((hbd 0 z0).2 (Or.inl rfl)) ((hbd 1 z1).2 (Or.inr rfl)) fun h => absurd
      (by rwa [e0, e1] at h) connectedComponentIn_boundary_ne
  · intro t ht
    have hcoord : ∀ i : Fin 2, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val i) (radial u t) := fun i =>
      (Manifold.mdifferentiableAt_halfSpace_coord i _).comp _
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have hπ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
        (fun y : puncturedHalfPlane => (t * (1 - t)) * (y : EuclideanHalfSpace 2).val 1 -
          (2 * t - 1) * (y : EuclideanHalfSpace 2).val 0) (radial u t) :=
      ((hcoord 1).const_smul (t * (1 - t))).sub ((hcoord 0).const_smul (2 * t - 1))
    have hs' : HasDerivAt (scale u) (deriv (scale u) t) t :=
      (hs.differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
      have h : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * (0 - 1)) t :=
        (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
      exact h.congr_deriv (by ring)
    have hd : HasDerivAt (fun s : ℝ => (t * (1 - t)) * (scale u s * (2 * s - 1)) -
        (2 * t - 1) * (scale u s * (s * (1 - s)))) (scale u t * (2 * t ^ 2 - 2 * t + 1)) t := by
      have h3 := ((hs'.mul h1).const_mul (t * (1 - t))).sub
        ((hs'.mul h2).const_mul (2 * t - 1))
      refine h3.congr_deriv ?_
      ring
    refine Manifold.mfderivWithin_ne_zero_of_comp
      (c := scale u t * (2 * t ^ 2 - 2 * t + 1)) hπ (hsm.mdifferentiableOn (by simp) t ht)
      (uniqueDiffOn_Icc zero_lt_one t ht) ?_
      (mul_ne_zero (scale_pos u t).ne' (by nlinarith [sq_nonneg (2 * t - 1)]))
    refine hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · change (t * (1 - t)) * (radial u s : EuclideanHalfSpace 2).val 1 -
        (2 * t - 1) * (radial u s : EuclideanHalfSpace 2).val 0 = _
      rw [radial_val_one, radial_val_zero u hs]
    · change (t * (1 - t)) * (radial u t : EuclideanHalfSpace 2).val 1 -
        (2 * t - 1) * (radial u t : EuclideanHalfSpace 2).val 0 = _
      rw [radial_val_one, radial_val_zero u ht]
  · intro t ht t' ht' e
    have e0' := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 0) e
    have e1' := congrArg (fun y : puncturedHalfPlane => (y : EuclideanHalfSpace 2).val 1) e
    simp only [radial_val_zero u ht, radial_val_zero u ht', radial_val_one] at e0' e1'
    have hl := scale_pos u t
    have hl' := scale_pos u t'
    have key : (t' - t) * ((1 - t) * (1 - t') + t * t') = 0 := by
      have h : scale u t * scale u t' * ((t' - t) * ((1 - t) * (1 - t') + t * t')) = 0 := by
        have h' : scale u t * scale u t' * ((t' - t) * ((1 - t) * (1 - t') + t * t')) =
            (scale u t * (t * (1 - t))) * (scale u t' * (2 * t' - 1)) -
              (scale u t' * (t' * (1 - t'))) * (scale u t * (2 * t - 1)) := by ring
        rw [h', e0', e1']
        ring
      exact (mul_eq_zero.1 h).resolve_left (mul_pos hl hl').ne'
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have h1 : 0 ≤ (1 - t) * (1 - t') := mul_nonneg (by linarith [ht.2]) (by linarith [ht'.2])
      have h2 : 0 ≤ t * t' := mul_nonneg ht.1 ht'.1
      have h3 : (1 - t) * (1 - t') = 0 := by linarith
      have h4 : t * t' = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h5 | h5 <;> rcases mul_eq_zero.1 h4 with h6 | h6
      · linarith
      · have ht1 : t = 1 := by linarith
        rw [ht1, h6, scale_left, scale_right] at e1'
        norm_num at e1'
      · have ht1 : t' = 1 := by linarith
        rw [ht1, h6, scale_left, scale_right] at e1'
        norm_num at e1'
      · linarith

end PuncturedInversion

/-- The stated tangle with a single rectangle depends only on the values of the parametrisation
on the rectangle `[0, 1] × [-1, 1]`. -/
theorem arcTangle_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {X : Set S} {a a' : ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (e : EqOn a a' bandRect) (ε₁ ε₂ : L) : arcTangle h ε₁ ε₂ = arcTangle h' ε₁ ε₂ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => Set.ext fun p => ?_))
  · change (arcTangle h ε₁ ε₂).1.1 = (arcTangle h' ε₁ ε₂).1.1
    rw [arcTangle_bands, arcTangle_bands]
    exact image_congr e
  · change p ∈ (arcTangle h ε₁ ε₂).1.2 l ↔ p ∈ (arcTangle h' ε₁ ε₂).1.2 l
    rw [mem_arcTangle_ends, mem_arcTangle_ends]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [e (x := (0, s)) ⟨⟨le_rfl, zero_le_one⟩, hs⟩, e (x := (1, s)) ⟨⟨zero_le_one, le_rfl⟩, hs⟩]

namespace PuncturedInversion

open PuncturedHalfPlane

/-- **The arc around the point at infinity is isotopic to the arc around the origin.**  The
two ends of these arcs lie over different boundary edges, so their heights can be exchanged; the
arcs themselves are joined by pushing the arc of parabola along the rays from the origin.  Hence
the arc around the point at infinity with the labels `μ`, `ν` and the arc around the origin
with the labels `ν`, `μ` have the same isotopy class: both carry `μ` over `(0, 1)` and `ν` over
`(0, -1)`. -/
theorem class_farTangle_eq (μ ν : L) :
    (Quot.mk _ (farTangle μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L) =
      Quot.mk _ (cornerTangle ν μ) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf : InjOn far (Icc 0 1) := by
    intro t _ t' _ e
    have h1 := congrArg (fun y : puncturedHalfPlane => (inv (y : EuclideanHalfSpace 2)).val 1) e
    simp only [inv_coe_far, arch_val_one] at h1
    linarith
  have e0 : far 0 = curve 1 := by
    refine Subtype.ext (ext_val ?_ ?_)
    · rw [coe_far, inv_val_zero, arch_val_zero, PuncturedBoundary.curve_val_zero z1]
      norm_num
    · rw [coe_far, inv_val_one, arch_val_zero, arch_val_one, PuncturedBoundary.curve_val_one]
      norm_num
  have e1 : far 1 = curve 0 := by
    refine Subtype.ext (ext_val ?_ ?_)
    · rw [coe_far, inv_val_zero, arch_val_zero, PuncturedBoundary.curve_val_zero z0]
      norm_num
    · rw [coe_far, inv_val_one, arch_val_zero, arch_val_one, PuncturedBoundary.curve_val_one]
      norm_num
  obtain ⟨hc', ic⟩ := isotopic_arcTangle_verticalBand_zero_one (by norm_num : (0 : ℝ) < 1 / 4)
    isTangleParam_cornerArc PuncturedBoundary.injective_curve.injOn
    connectedComponentIn_boundary_ne ν μ
  obtain ⟨hf', iff⟩ := isotopic_arcTangle_verticalBand_zero_one (by norm_num : (0 : ℝ) < 1 / 4)
    isTangleParam_farArc hf (by rw [e0, e1]; exact connectedComponentIn_boundary_ne.symm) μ ν
  have ifam := isotopic_arcTangle_verticalBand_family (γ := radial) (η := fun _ => 0) (r := 1)
    contMDiffOn_radial contDiffOn_const (fun u _ => isTangleParam_radial u) radial_zero rfl hc'
    (isTangleParam_radial 1) ν μ
  have erev : arcTangle (isTangleParam_radial 1) ν μ = arcTangle hf' μ ν := by
    rw [← arcTangle_reverse hf' μ ν]
    refine arcTangle_congr _ _ (fun p hp => ?_) ν μ
    change (radial 1 p.1, (0 : ℝ) + 1 * p.2) = (far (1 - p.1), (0 : ℝ) + 1 * p.2)
    rw [radial_one hp.1]
  calc (Quot.mk _ (farTangle μ ν) :
        StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary puncturedHalfPlane) L)
      = Quot.mk _ (arcTangle hf' μ ν) := Quot.sound iff
    _ = Quot.mk _ (arcTangle (isTangleParam_radial 1) ν μ) := by rw [erev]
    _ = Quot.mk _ (arcTangle hc' ν μ) := (Quot.sound ifam).symm
    _ = Quot.mk _ (cornerTangle ν μ) := (Quot.sound ic).symm

end PuncturedInversion

end Skein
