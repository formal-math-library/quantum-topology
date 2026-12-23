/-
Data for the Seiberg-Witten equations of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Frame
import Canon.Lemmas.FloerAnalysis.SpinPairing.SmoothField
import Canon.Lemmas.MonopoleFloer.Levels.ExactPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebPath

/-!
# Data of a contact form

A contact form and a compatible structure have data for monopole Floer theory, for every spin-c
structure: the perturbations are the multiples of the Reeb field, which is exact as a two-form.

## Main results

* `SeibergWitten.VortexSurface.exists_isReebPath_of_isReebFrame`: data for an orthonormal frame.
* `SeibergWitten.VortexSurface.exists_isReebPath`: data for a spin-c structure.
-/

open EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **Data exist** for every orthonormal frame of a contact form. -/
theorem exists_isReebPath_of_isReebFrame (h : IsReebFrame o he α v) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) :
    ∃ P : DataPath Y, IsReebPath P o α v ∧ P.frame 0 = e ∧ P.direction = n ∧
      ∃ c, IsZeroEnergy P α v c := by
  borelize Y
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => α y fun _ => e k y :=
    contMDiff_pi_space.2 h.contMDiff_apply
  have hv : exactForm he (fun y k => α y fun _ => e k y) = v :=
    funext fun y => funext fun k => h.frameCurl_eq k y
  obtain ⟨P, hP, rfl, hf⟩ := DataPath.exists_form_eq_smul he hα hn hn0
  obtain rfl : P.frame 0 = e := hP 0
  refine ⟨P, ⟨hP, h, fun t y => (hf t y).trans (congrArg (t • ·) (congrFun hv y))⟩, rfl, rfl, ?_⟩
  have hdir := contMDiff_direction he (P.datum 0).field (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero
  obtain ⟨W, -, hW⟩ := LargeField.exists_vacuumCurvature hdir
    (fun y => dotProduct_direction_self he _ ((P.datum 0).field_ne_zero y)) h.contMDiff
    h.dotProduct_self fun y => by
      have h1 := FrameHodge.codifferential_frameCurl he hα y
      simp only [h.frameCurl_eq] at h1
      exact neg_eq_zero.1 h1
  exact ⟨_, W, hW, rfl⟩

/-- **Data exist** for every compatible structure and every spin-c structure. -/
theorem exists_isReebPath (f : InstantonFloer.Closed.OrientedFrame o)
    (hα : Manifold3.IsContactForm o α)
    {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure α J) (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (P : DataPath Y) (v : Y → Fin 3 → ℝ), IsReebPath P o α v ∧
      leftMul (P.isLocalFrameOn 0) v = complexStructure α J ∧
      (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) ∧ ∃ c, IsZeroEnergy P α v c := by
  obtain ⟨e, he, v, h, hv⟩ := exists_isReebFrame f hα hJ
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep t
  obtain ⟨u, hu, hus, hut, -⟩ := FloerAnalysis.SpinPairing.exists_smooth_field_near he hu₀
  have hsum (y : Y) : ∑ k, he.coeff k y (u y) • e k y = u y :=
    (he.coeff_sum_eq u (mem_univ y)).symm
  obtain ⟨P, hP, rfl, hn, hc⟩ := exists_isReebPath_of_isReebFrame h
    (n := fun y k => he.coeff k y (u y)) (contMDiff_frame_coeff he hus) fun y h0 => hu.2.1 y <| by
      rw [← hsum, Finset.sum_eq_zero fun k _ => by rw [congrFun h0 k, Pi.zero_apply, zero_smul]]
  have h1 (y : Y) : ∑ k, P.direction y k • P.frame 0 k y = u y := by
    rw [hn]
    exact hsum y
  have hf : (P.datum 0).field = u := funext h1
  have h2 := (P.datum 0).isOver_refl (o := o) h.orientation (hf ▸ hu)
  refine ⟨P, v, hP, hv, ⟨h2.orientation_eq, u, hu, hut, fun y => ?_⟩, hc⟩
  rw [hf]
  exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L (u y))
    mfderiv_id).symm

end SeibergWitten.VortexSurface
