/-
Sections of the spinor line bundle whose zeros are a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceDisc
import Canon.Lemmas.EmbeddedContact.WeightedCurve.EmbeddedCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOffSurface

/-!
# Local sections along holomorphic curves

An embedded holomorphic curve in the product of the line with a three-manifold, together with
cylinders over closed orbits with multiplicities, is near every point the set of zeros of a section
of the spinor line bundle.

## Main results

* `SeibergWitten.VortexSurface.exists_isSectionAt_map`: sections at the points of the curve.
* `SeibergWitten.VortexSurface.exists_isSectionAt_image`: sections at all points.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Function Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k : ι → ℕ} {w : Parametrisation Y} (hα : IsReebFrame o he α v)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hw : w.IsTamedCurve α (leftMul he v))
  (hwi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hwj : InjOn w.map w.interior)
include hα hn hn1 hw hwi hwj

/-- **Sections at the points of an embedded curve.** -/
theorem exists_isSectionAt_map {z : w.Domain} (hz : z ∈ w.interior)
    (hk : ∀ i t, k i ≠ 0 → (w.map z).2 ≠ T i (t, 0)) :
    ∃ τ, IsSectionAt he u v T k w.image τ (w.map z) := by
  classical
  obtain ⟨-, _, -, _, hs, hh, -⟩ := id hw
  have hX := Flat.isInvariantStructure_leftMul hα
  obtain ⟨b, hb0, hbm, -, hbi, -, hφ, hd⟩ := HasComplexPlanes.exists_disc hX hs hwi
    (fun z hz h => ⟨I * h, (hh z hz h).symm⟩) hz (hw.isOpen_interior.mem_nhds hz)
  set φ : ℂ → ℝ × Y := w.map ∘ b
  set W : ℂ → ℝ × Y := fun ζ => if ζ ∈ Metric.ball (0 : ℂ) 1 then φ ζ else w.map z
  have hWφ {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : W =ᶠ[𝓝 ζ] φ :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) fun _ h => if_pos h
  have hW0 : W 0 = w.map z := by
    rw [(hWφ (Metric.mem_ball_self one_pos)).self_of_nhds, ← hb0]
    rfl
  have hφs {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :=
    hφ.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hζ)
  have hD {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (h : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W ζ h = curveDeriv (planeMap ∅ φ) ζ h := by
    rw [(hWφ hζ).mfderiv_eq]
    exact (pairDeriv_eq_mfderiv ((hφs hζ).mdifferentiableAt (by simp)) h).symm
  have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_mem_nhds 0 one_pos
  rw [← hW0] at hk ⊢
  refine exists_isMovingSectionAt_of_immersion (v := fun _ => v) hn hn1
    (hα.contMDiff.comp contMDiff_snd) (fun _ => hα.dotProduct_self) (w := W)
    (h1.mono fun ζ hζ => (hφs hζ).congr_of_eventuallyEq (hWφ hζ)) ?_ ?_ (fun r hr => ?_) hk
  · have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
    have h2 : Injective (curveDeriv (planeMap ∅ φ) (0 : ℂ)) :=
      (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun ha0 =>
        hd 0 h0 (ContinuousLinearMap.ext fun c => by
          rw [show c = (c / a).re • a + (c / a).im • (I * a) by
            rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ ha0],
            map_add, map_smul, map_smul, hφ.2 0 h0, ha]
          simp)
    exact fun a a' h => h2 ((hD h0 a).symm.trans (h.trans (hD h0 a')))
  · refine h1.mono fun ζ hζ a => ⟨I * a, ?_⟩
    rw [hD hζ, hD hζ, (hWφ hζ).self_of_nhds]
    exact hφ.2 ζ hζ a
  · rw [hW0]
    filter_upwards [hw.eventually_forall_mem hwj hz
      (hbm ▸ image_mem_map (Metric.ball_mem_nhds 0 (lt_min hr one_pos)))] with q hq
    refine ⟨?_, ?_⟩
    · rintro ⟨z', hz', rfl⟩
      obtain ⟨ζ, hζ, h⟩ := hq z' hz' rfl
      rw [mem_ball_zero_iff, lt_min_iff] at hζ
      exact ⟨ζ, hζ.1, (if_pos (mem_ball_zero_iff.2 hζ.2)).trans (congrArg w.map h)⟩
    · rintro ⟨ζ, -, rfl⟩
      by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
      · exact ⟨_, hbi hζ, (hWφ hζ).self_of_nhds.symm⟩
      · exact ⟨z, hz, (if_neg hζ).symm⟩

/-- **Sections with a curve and cylinders as zeros** exist near every point. -/
theorem exists_isSectionAt_image {b : Y → Fin 3 → ℝ} (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hk : ∀ p ∈ w.image, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (p : ℝ × Y) :
    ∃ τ, IsSectionAt he u v T k w.image τ p := by
  have hC : ∀ p ∈ w.image, ∃ τ, IsSectionAt he u v T k w.image τ p := by
    rintro _ ⟨z, hz, rfl⟩
    exact exists_isSectionAt_map hα hn hn1 hw hwi hwj hz (hk _ (mem_image_of_mem _ hz))
  by_cases hp : p ∈ w.image
  · exact hC p hp
  exact exists_isMovingSectionAt_of_notMem (v := fun _ => v) hn hn1
    (hα.contMDiff.comp contMDiff_snd) (fun _ => hα.dotProduct_self)
    (fun i _ x hx => ⟨(hT i).field_eq x hx, (hT i).direction_eq x hx⟩) hd
    ((hw.isClosed_image hα.isContactForm).isOpen_compl.mem_nhds hp)

end SeibergWitten.VortexSurface
