/-
The energy of the connection zero for a turned field and an exact field.
-/
import Canon.Lemmas.Manifold.SmoothFamilyIntegral
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnShift

/-!
# The energy of the connection zero for a turned field

The field of a spin-c structure may be turned by unit quaternions.  For an exact field the vacua and
their curvature stay the same, but not the connection zero.  Its energy changes by the limit of the
change of the functional.

## Main results

* `SeibergWitten.LargeField.IsVacuumAt.conjugateField`: the vacua for the turned field.
* `SeibergWitten.HeegaardPlug.ExactField.IsZeroEnergy.tendsto_sub_turnShift`: the energy.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten

/-- **The conjugate pair of a vacuum** near a point is a vacuum. -/
theorem LargeField.IsVacuumAt.conjugateField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u X : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {g : Y → ℍ[ℝ]}
    {x : MonopoleFloer.Field Y} {y : Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, Quaternion.normSq (g y) = 1)
    (h : ∀ y, imQ (direction he X y) = star (g y) * imQ (direction he u y) * g y)
    (hx : IsVacuumAt he u v x y) : IsVacuumAt he X v (MonopoleFloer.conjugateField he u g x) y where
  isSmoothField := hx.isSmoothField.conjugateField hn hg
  spinorVector_eq := hx.spinorVector_eq.mono fun z hz => by
    rw [← hz, direction_eq_conjVec h]
    funext k
    refine Eq.trans ?_ (inner_mul_right_of_normSq_eq_one (hg1 z) _ _)
    rw [← mul_imQ_conjVec (hg1 z), mul_assoc]
    rfl
  dirac_eq_zero := hx.dirac_eq_zero.mono fun z hz => by
    rw [dirac_conjugateField hn hu hg hg1 h (hx.isSmoothField.2.mdifferentiableAt (by simp)), hz,
      zero_mul]

namespace HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {F : ExactField o} {P P' : DataPath Y} {h : Y → ℍ[ℝ]}
  {b b' : ℝ}

/-- **The energy of the connection zero** for a turned field. -/
theorem ExactField.IsZeroEnergy.tendsto_sub_turnShift (hF : F.HasMildZeros) (hP : IsFieldPath P F)
    (hP' : IsFieldPath P' F) (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hb : F.IsZeroEnergy P.direction b) (hb' : F.IsZeroEnergy P'.direction b') :
    Tendsto (fun r => b - (Real.pi * r)⁻¹ * turnShift P.opposite P'.opposite h r) atTop (𝓝 b') := by
  borelize Y
  obtain ⟨A, τ, hA, hAi, hb⟩ := hb
  obtain ⟨A', τ', hA', -, hb'⟩ := hb'
  have hh1 := hh.norm_eq
  replace hh := hh.contMDiff
  have hh2 (y : Y) : Quaternion.normSq (h y) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hh1, one_mul]
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  set u : (y : Y) → TangentSpace (𝓡 3) y := fun y => F.vector (P.direction y) y
  set l : Y → Fin 3 → ℝ := fun y k => F.form y fun _ => F.frame k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l :=
    contMDiff_pi_space.2 (contMDiff_apply_frame F.isFrame F.isSmoothForm)
  have hPs : IsSmoothFunctionFamily fun _ : ℝ => P.direction :=
    LargeField.isSmoothFunctionFamily_const P.contMDiff_direction
  have hu0 (y : Y) : u y ≠ 0 := fun h0 => P.direction_ne_zero y (by
    rw [← F.coord_vector y (P.direction y), show F.vector (P.direction y) y = 0 from h0, map_zero])
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction F.isFrame u) :=
    (F.isSmoothFunctionFamily_direction_vector hPs fun _ => P.direction_ne_zero).contMDiff 0
  have hd' (y : Y) : imQ (direction F.isFrame (fun y => F.vector (P'.direction y) y) y) =
      star (h y) * imQ (direction F.isFrame u y) * h y := by
    rw [F.direction_vector, F.direction_vector]
    exact imQ_inv_sqrt_smul (hh1 y) (hd y)
  set θ : Y → Fin 3 → ℝ := conjugationForm F.isFrame u h
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ := contMDiff_conjugationForm hn hh
  obtain ⟨_, _, -, h1⟩ := F.exists_isVacuumData hPs fun _ => P.direction_ne_zero
  have h2 : b' = b + (4 * Real.pi)⁻¹ * ∫ y, ∑ j, θ y j * F.field y j ∂frameVolume F.frame := by
    have h3 : ∀ᵐ y ∂frameVolume F.frame,
        l y ⬝ᵥ (A' y - starCurvature F.isFrame (fun y => F.vector (P'.direction y) y) 0 y) =
          l y ⬝ᵥ (A y - starCurvature F.isFrame u 0 y) +
            l y ⬝ᵥ fun j => frameCurl F.isFrame (fun i y => θ y i) j y := by
      filter_upwards [hF.ae_ne_zero] with y hy
      obtain ⟨x, hx⟩ := (h1 0 y hy).1
      have h4 : A' y = A y := by
        rw [← hA.starCurvature_eq hy hx,
          ← hA'.starCurvature_eq hy (hx.conjugateField hn hu0 hh hh2 hd'),
          starCurvature_conjugateField hn hu0 hh hh2 hd' (hx.isSmoothField.1.mdifferentiableAt
            (by simp))]
      rw [← dotProduct_add, h4]
      congr 1
      funext j
      simp only [Pi.sub_apply, Pi.add_apply, θ,
        starCurvature_zero_of_conjugate F.isFrame hn hu0 hh hh2 hd']
      ring
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (starCurvature F.isFrame u 0) :=
      contMDiff_pi_space.2 fun k => (LargeField.isSmoothFunctionFamily_starCurvature
        (he := F.isFrame) hn (LargeField.isSmoothFunctionFamily_const (P := ℝ)
          (contMDiff_const (c := 0))) k).contMDiff 0
    have hi {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
        Integrable a (frameVolume F.frame) :=
      ha.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h5 := FrameHodge.integral_sum_mul_frameCurl_comm F.isFrame hθ hl
    simp only [l, frameCurl_eq_of_extDeriv_apply F.isSmoothForm F.extDeriv_apply] at h5
    rw [← hb, ← hb', VortexLine.energy, VortexLine.energy, ← mul_add]
    refine congrArg (_ * ·) ((integral_congr_ae h3).trans ?_)
    exact (integral_add (integrable_dotProduct hl.continuous (hAi.sub (hi h4)))
      (integrable_dotProduct hl.continuous (hi (FrameHodge.contMDiff_frameCurl_pi F.isFrame
        hθ)))).trans (congrArg (_ + ·) h5.symm)
  have h3 {E : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (hE : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ E univ) (h0 : E = F.frame) :
      ∫ y, ∑ j, conjugationForm hE (fun y => ∑ k, P.direction y k • E k y) h y j * F.field y j
          ∂frameVolume E = ∫ y, ∑ j, θ y j * F.field y j ∂frameVolume F.frame := by
    subst h0
    rfl
  have h4 := (tendsto_turnShift (fun t => (hP.frame_eq t).trans (hP.frame_eq 0).symm) hP.form_eq
    (funext fun t => (hP'.frame_eq t).trans (hP.frame_eq t).symm)
    (funext₂ fun t y => (hP'.form_eq t y).trans (hP.form_eq t y).symm) hh).const_sub b
  rw [sub_neg_eq_add] at h4
  rw [h2, ← h3 (P.isLocalFrameOn 0) (hP.frame_eq 0)]
  exact h4

end HeegaardPlug

end SeibergWitten
