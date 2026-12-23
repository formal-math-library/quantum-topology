import Canon.Lemmas.Surface.HoledTorus
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Shrinking an open embedding of the plane around its unit disc

Let `D` be an open embedding of a real normed space into a topological space and `O` an open
set that contains the image of the closed unit ball.  Then `D` can be replaced by an open
embedding with values in `O` which has the same images of the open unit ball, of the closed unit
ball and of the unit sphere, and which agrees with `D` on the unit sphere
(`Surface.exists_isOpenEmbedding_range_subset`).  This is used to restrict one disc of a system
of discs to the complement of the others.

The new embedding is `D` composed with the radial map `p ↦ R p / (R - 1 + ‖p‖)`, which
contracts the whole space onto the open ball of radius `R > 1` and maps every sphere about the
origin to such a sphere, the unit sphere to itself.
-/

open Set Metric Topology

namespace Surface

section RadialShrinkTo

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial map `p ↦ R p / (R - 1 + ‖p‖)`: for `R > 1` it contracts the whole space onto the
open ball of radius `R` and fixes the points of the unit sphere. -/
noncomputable def radialShrinkTo (R : ℝ) (p : V) : V := (R / (R - 1 + ‖p‖)) • p

/-- The radial map `v ↦ (R - 1) v / (R - ‖v‖)`, the inverse of `radialShrinkTo R` on the open
ball of radius `R`. -/
noncomputable def radialStretchFrom (R : ℝ) (v : V) : V := ((R - 1) / (R - ‖v‖)) • v

variable {R : ℝ}

/-- The norm of `R p / (R - 1 + ‖p‖)`. -/
theorem norm_radialShrinkTo (hR : 1 < R) (p : V) :
    ‖radialShrinkTo R p‖ = R * ‖p‖ / (R - 1 + ‖p‖) := by
  have h : (0 : ℝ) < R - 1 + ‖p‖ := by linarith [norm_nonneg p]
  rw [radialShrinkTo, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) h)]
  ring

/-- The radial contraction takes its values in the open ball of radius `R`. -/
theorem norm_radialShrinkTo_lt (hR : 1 < R) (p : V) : ‖radialShrinkTo R p‖ < R := by
  have h : (0 : ℝ) < R - 1 + ‖p‖ := by linarith [norm_nonneg p]
  rw [norm_radialShrinkTo hR, div_lt_iff₀ h]
  nlinarith [norm_nonneg p]

/-- The radial contraction maps exactly the open unit ball into the open unit ball. -/
theorem norm_radialShrinkTo_lt_one_iff (hR : 1 < R) (p : V) :
    ‖radialShrinkTo R p‖ < 1 ↔ ‖p‖ < 1 := by
  have h : (0 : ℝ) < R - 1 + ‖p‖ := by linarith [norm_nonneg p]
  rw [norm_radialShrinkTo hR, div_lt_one h]
  constructor <;> intro h' <;> nlinarith [norm_nonneg p]

/-- The radial contraction fixes the points of the unit sphere. -/
theorem radialShrinkTo_of_norm_eq_one (hR : 1 < R) {p : V} (hp : ‖p‖ = 1) :
    radialShrinkTo R p = p := by
  have h : R / (R - 1 + ‖p‖) = 1 := by
    rw [hp, sub_add_cancel]
    exact div_self (by linarith)
  rw [radialShrinkTo, h, one_smul]

/-- The radial dilation undoes the radial contraction. -/
theorem radialStretchFrom_radialShrinkTo (hR : 1 < R) (p : V) :
    radialStretchFrom R (radialShrinkTo R p) = p := by
  have h : (0 : ℝ) < R - 1 + ‖p‖ := by linarith [norm_nonneg p]
  have h2 : R - ‖radialShrinkTo R p‖ = R * (R - 1) / (R - 1 + ‖p‖) := by
    rw [norm_radialShrinkTo hR]
    field_simp
    ring
  have hR1 : R - 1 ≠ 0 := by linarith
  have hR0 : R ≠ 0 := by linarith
  rw [radialStretchFrom, h2, radialShrinkTo, smul_smul]
  have h3 : (R - 1) / (R * (R - 1) / (R - 1 + ‖p‖)) * (R / (R - 1 + ‖p‖)) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- On the open ball of radius `R` the radial contraction undoes the radial dilation. -/
theorem radialShrinkTo_radialStretchFrom (hR : 1 < R) {v : V} (hv : ‖v‖ < R) :
    radialShrinkTo R (radialStretchFrom R v) = v := by
  have h : (0 : ℝ) < R - ‖v‖ := by linarith
  have hR1 : (0 : ℝ) < R - 1 := by linarith
  have h1 : ‖radialStretchFrom R v‖ = (R - 1) * ‖v‖ / (R - ‖v‖) := by
    rw [radialStretchFrom, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR1 h)]
    ring
  have h2 : R - 1 + ‖radialStretchFrom R v‖ = R * (R - 1) / (R - ‖v‖) := by
    rw [h1]
    field_simp
    ring
  have hR0 : R ≠ 0 := by linarith
  rw [radialShrinkTo, h2, radialStretchFrom, smul_smul]
  have h3 : R / (R * (R - 1) / (R - ‖v‖)) * ((R - 1) / (R - ‖v‖)) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- The radial contraction is continuous. -/
theorem continuous_radialShrinkTo (hR : 1 < R) : Continuous (radialShrinkTo R : V → V) := by
  unfold radialShrinkTo
  refine Continuous.smul (continuous_const.div (by fun_prop) fun p => ?_) continuous_id
  exact ne_of_gt (by linarith [norm_nonneg p])

/-- The radial dilation is continuous on the open ball of radius `R`. -/
theorem continuousOn_radialStretchFrom :
    ContinuousOn (radialStretchFrom R : V → V) (ball 0 R) := by
  unfold radialStretchFrom
  refine ContinuousOn.smul (ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_)
    continuousOn_id
  have hv' : ‖v‖ < R := mem_ball_zero_iff.1 hv
  exact ne_of_gt (by linarith)

/-- The radial contraction is an open embedding of the space onto the open ball of radius
`R`. -/
theorem isOpenEmbedding_radialShrinkTo (hR : 1 < R) :
    IsOpenEmbedding (radialShrinkTo R : V → V) :=
  isOpenEmbedding_of_continuousOn_leftInverse (g := radialStretchFrom R) isOpen_ball
    (continuous_radialShrinkTo hR) continuousOn_radialStretchFrom
    (fun p => mem_ball_zero_iff.2 (norm_radialShrinkTo_lt hR p))
    (radialStretchFrom_radialShrinkTo hR)
    (fun _ hv => radialShrinkTo_radialStretchFrom hR (mem_ball_zero_iff.1 hv))

/-- The radial contraction maps the open unit ball onto itself. -/
theorem radialShrinkTo_image_ball (hR : 1 < R) :
    radialShrinkTo R '' ball (0 : V) 1 = ball 0 1 := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 ((norm_radialShrinkTo_lt_one_iff hR p).2 (mem_ball_zero_iff.1 hp))
  · intro hv
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
    have hvR : ‖v‖ < R := hv1.trans hR
    refine ⟨radialStretchFrom R v, ?_, radialShrinkTo_radialStretchFrom hR hvR⟩
    rw [mem_ball_zero_iff, ← norm_radialShrinkTo_lt_one_iff hR,
      radialShrinkTo_radialStretchFrom hR hvR]
    exact hv1

/-- The radial contraction maps the unit sphere onto itself. -/
theorem radialShrinkTo_image_sphere (hR : 1 < R) :
    radialShrinkTo R '' sphere (0 : V) 1 = sphere 0 1 := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [radialShrinkTo_of_norm_eq_one hR (mem_sphere_zero_iff_norm.1 hp)]
  · intro hv
    exact ⟨v, hv, radialShrinkTo_of_norm_eq_one hR (mem_sphere_zero_iff_norm.1 hv)⟩

end RadialShrinkTo

/-- **Shrinking a disc chart.**  Let `D` be an open embedding of a real normed space into a
topological space and `O` an open set that contains the image of the closed unit ball.  Then
some open embedding `D'` with values in `O` agrees with `D` on the unit sphere and has the same
images of the open unit ball, of the closed unit ball and of the unit sphere. -/
theorem exists_isOpenEmbedding_range_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {M : Type*} [TopologicalSpace M] {D : V → M} (hD : IsOpenEmbedding D)
    {O : Set M} (hO : IsOpen O) (hDO : D '' closedBall 0 1 ⊆ O) :
    ∃ D' : V → M, IsOpenEmbedding D' ∧ range D' ⊆ O ∧ (∀ v ∈ sphere (0 : V) 1, D' v = D v) ∧
      D' '' ball 0 1 = D '' ball 0 1 ∧ D' '' closedBall 0 1 = D '' closedBall 0 1 ∧
      D' '' sphere 0 1 = D '' sphere 0 1 := by
  -- a radius `R > 1` with `D (ball 0 R) ⊆ O`
  have hsub : closedBall (0 : V) 1 ⊆ D ⁻¹' O := fun v hv => hDO (mem_image_of_mem D hv)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : V) 1).exists_thickening_subset_open
    (hO.preimage hD.continuous) hsub
  have hR : (1 : ℝ) < 1 + δ := by linarith
  have hball : ball (0 : V) (1 + δ) ⊆ D ⁻¹' O := by
    rw [thickening_closedBall hδ zero_le_one (0 : V), add_comm] at hδO
    exact hδO
  have himg_ball := radialShrinkTo_image_ball (V := V) hR
  have himg_sphere := radialShrinkTo_image_sphere (V := V) hR
  refine ⟨D ∘ radialShrinkTo (1 + δ), hD.comp (isOpenEmbedding_radialShrinkTo hR), ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hball (mem_ball_zero_iff.2 (norm_radialShrinkTo_lt hR p))
  · intro v hv
    exact congrArg D (radialShrinkTo_of_norm_eq_one hR (mem_sphere_zero_iff_norm.1 hv))
  · rw [image_comp, himg_ball]
  · rw [image_comp, ← ball_union_sphere, image_union, himg_ball, himg_sphere]
  · rw [image_comp, himg_sphere]

end Surface
