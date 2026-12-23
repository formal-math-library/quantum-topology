/-
A disc of the plane beside the origin, and a singular disc with the same boundary circle whose
centre is the origin.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.Skein.CircleBand

/-!
# A disc beside the origin and a singular disc through the origin

The relations of the operator space that fix the curves around the marked points are written
with injective discs.  To see what injectivity is for, one needs a continuous map of the closed
unit disc into the surface whose centre is a marked point and whose boundary circle bounds a
disc that contains no marked point.  This file provides one in the plane with the marked point
`0`: the boundary circle is the circle of radius `1` about the point `3`, and the map sends the
disc of radius `1 / 2` onto the segment from `0` to `3` and the rest of the unit disc onto the
disc of radius `1` about `3`.  Nothing here refers to the operator space.

## Main definitions and results

* `QuantumRep.planeSideDisc`: the map `z ↦ 3 + z / max 1 |z|` of the plane, which is the
  translation `z ↦ 3 + z` on the closed unit disc; it is continuous, injective on the closed
  unit disc, and does not take the value `0`.
* `QuantumRep.planeTentacle`: the singular disc `z ↦ min (6 |z|) 3 + (2 - 1 / max |z| (1/2)) z`;
  it is continuous, it sends `0` to `0`, and on the unit circle it is `z ↦ 3 + z`.
* `QuantumRep.exists_framedLink_plane_sideDisc`: an open subset of the plane containing the
  circle of radius `1` about `3` carries the framed link over it in its thickening.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

/-! ### The disc beside the origin -/

/-- The map `z ↦ 3 + z / max 1 |z|` of the plane onto the closed disc of radius `1` about the
point `3`.  On the closed unit disc it is the translation `z ↦ 3 + z`. -/
def planeSideDisc (z : ℂ) : ℂ := 3 + (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z

/-- The map of the disc is continuous. -/
theorem continuous_planeSideDisc : Continuous planeSideDisc :=
  continuous_const.add ((Complex.continuous_ofReal.comp
    ((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne')).mul continuous_id)

/-- On the closed unit disc the map is the translation `z ↦ 3 + z`. -/
theorem planeSideDisc_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    planeSideDisc z = 3 + z := by
  rw [planeSideDisc, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, Complex.ofReal_one,
    one_mul]

/-- The map is injective on the closed unit disc. -/
theorem injOn_planeSideDisc : InjOn planeSideDisc (closedBall 0 1) := fun z hz w hw h => by
  rw [planeSideDisc_of_mem_closedBall hz, planeSideDisc_of_mem_closedBall hw] at h
  exact add_left_cancel h

/-- The map does not take the value `0`: its values lie in the disc of radius `1` about `3`. -/
theorem planeSideDisc_ne_zero (z : ℂ) : planeSideDisc z ≠ 0 := by
  intro h
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)
  have hle : ‖(((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 ‖z‖
  have h3 : (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z = -3 := by
    rw [planeSideDisc] at h
    linear_combination h
  rw [h3, norm_neg] at hle
  norm_num at hle

/-! ### The singular disc through the origin -/

/-- The singular disc `z ↦ min (6 |z|) 3 + (2 - 1 / max |z| (1/2)) z` of the plane: the disc of
radius `1 / 2` goes onto the segment from `0` to `3`, the circle of radius `ρ ≥ 1 / 2` onto the
circle of radius `2 ρ - 1` about `3`. -/
def planeTentacle (z : ℂ) : ℂ :=
  ((min (6 * ‖z‖) 3 : ℝ) : ℂ) + ((2 - (max ‖z‖ (1 / 2))⁻¹ : ℝ) : ℂ) * z

/-- The singular disc is continuous. -/
theorem continuous_planeTentacle : Continuous planeTentacle :=
  (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_norm).min
    continuous_const)).add ((Complex.continuous_ofReal.comp (continuous_const.sub
      ((continuous_norm.max continuous_const).inv₀ fun z =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right ‖z‖ (1 / 2))).ne'))).mul
      continuous_id)

/-- The centre of the singular disc is the origin. -/
theorem planeTentacle_zero : planeTentacle 0 = 0 := by
  simp [planeTentacle]

/-- On the unit circle the singular disc is the translation `z ↦ 3 + z`. -/
theorem planeTentacle_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    planeTentacle z = planeSideDisc z := by
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  rw [planeSideDisc_of_mem_closedBall (sphere_subset_closedBall hz), planeTentacle, h1]
  norm_num

/-- The boundary circle of the singular disc is the circle of radius `1` about `3`. -/
theorem image_planeTentacle_sphere :
    planeTentacle '' sphere 0 1 = planeSideDisc '' sphere 0 1 :=
  image_congr fun _ hz => planeTentacle_of_mem_sphere hz

/-! ### The framed link over the circle of radius one about three -/

/-- An open subset of the plane which contains the circle of radius `1` about the point `3`
carries, in its thickening, the framed link over that circle at height `0` with its vertical
framing: the band of height `[-1, 1]` over the circle. -/
theorem exists_framedLink_plane_sideDisc (U : TopologicalSpace.Opens ℂ)
    (hU : planeSideDisc '' sphere 0 1 ⊆ U) :
    ∃ K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      Prod.map Subtype.val id '' (K : Set (U × ℝ)) =
        (planeSideDisc '' sphere 0 1) ×ˢ Icc (-1 : ℝ) 1 := by
  have hball : ∀ t : ℝ, Skein.CircleBand.curve t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Skein.CircleBand.norm_curve t).le
  have hcurve : ∀ t : ℝ, planeSideDisc (Skein.CircleBand.curve t) =
      3 + Skein.CircleBand.curve t := fun t => planeSideDisc_of_mem_closedBall (hball t)
  have hsph : sphere (0 : ℂ) 1 = range Skein.CircleBand.curve := by
    rw [Skein.CircleBand.range_curve]
    ext z
    simp
  have hmem : ∀ t : ℝ, (3 : ℂ) + Skein.CircleBand.curve t ∈ U := fun t =>
    hU ⟨Skein.CircleBand.curve t, hsph ▸ mem_range_self t, hcurve t⟩
  let γ : ℝ → U := fun t => ⟨3 + Skein.CircleBand.curve t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).1
      (contMDiff_iff_contDiff.2 (contDiff_const.add Skein.CircleBand.contDiff_curve))
  have hb : Skein.IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (congrArg (fun w : ℂ => 3 + w) (Skein.CircleBand.periodic_curve t)))
      (fun _ t h0 => ?_)
      (fun _ t t' h => Skein.CircleBand.curve_eq_imp (add_left_cancel (congrArg Subtype.val h)))
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · have hne : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (3 : ℂ) + Skein.CircleBand.curve t) t ≠
          0 := by
        have h := Skein.CircleBand.mfderiv_curve_ne_zero t
        rw [mfderiv_eq_fderiv] at h ⊢
        rwa [fderiv_const_add]
      apply hne
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t := hγ.mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (3 : ℂ) + Skein.CircleBand.curve t) t =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) := mfderiv_comp t h1 h2
      rw [h3, h0]
      exact ContinuousLinearMap.comp_zero _
    · exact (Skein.isInteriorPoint_opens_iff (γ t)).2
        BoundarylessManifold.isInteriorPoint
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ = planeSideDisc '' sphere 0 1 := by
    rw [← range_comp, hsph, ← range_comp]
    exact congrArg range (funext fun t => (hcurve t).symm)
  rw [hr]
  norm_num

end QuantumRep
