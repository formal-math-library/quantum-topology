/-
Solutions in the tube of a closed orbit are holomorphic up to small errors.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeBeta
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeVacuum
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeSection

/-!
# Solutions in a tube as flat sections

In the tube of a closed orbit the field has length one and does not move. In flat coordinates the
part of a solution along the field is there a section of a line bundle that is holomorphic up to an
exponentially small error.

## Main result

* `SeibergWitten.VortexPosition.exists_isFlatSection_of_isBoundedOnTube`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hT hν

/-- **Solutions in a tube** are holomorphic up to exponentially small errors. -/
theorem exists_isFlatSection_of_isBoundedOnTube (κ : ℝ) {d ε R : ℝ} (hε : 0 < ε) (hd : d + ε < R)
    (hR : R ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z →
      let w := tubeSection he u T ν z
      ∀ (D : Set ℂ) (m : ℕ), (∀ c ∈ D, (∀ c' ∈ ball c ε, ∀ x : ℂ, d / 2 - ε ≤ ‖x‖ → ‖x‖ ≤ d + ε →
          3 / 4 ≤ ‖w (c', x)‖ ^ 2) ∧
        HasWinding (fun t => w (c, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m) →
      IsFlatSection K r (Real.exp (-(√r / K))) d m D w
        (lineConnection he u (fun t => (z t).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
  have hv1 (y : Y) : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  obtain ⟨K₁, hK₁, h1⟩ :=
    exists_betaPath_le_of_isBoundedOnTube hdir hn hT hν κ (d := d) (by linarith) hR
  obtain ⟨K₂, hK₂, h2⟩ :=
    exists_norm_antiSelfDual_le_of_isBoundedOnTube hdir hn hT hν κ (d := d) (by linarith) hR
  obtain ⟨K₃, hK₃, h3⟩ := exists_vacuum_of_isBoundedOnTube (T := T) hdir hn κ (d := d) (half_pos hε)
    (by linarith) hR
  have h4 : 0 ≤ 384 * (16 * K₁) * K₁ ^ 4 := by positivity
  refine ⟨5 + (2 * K₁ + 384 * (16 * K₁) * K₁ ^ 4) + K₂ + 16 * K₃ + K₁ + |κ|, by positivity,
    fun r hr z hz => ?_⟩
  intro w D m hD
  have hκ := le_abs_self κ
  have hκ0 := abs_nonneg κ
  refine isFlatSection (v := fun _ => ![1, 0, 0]) (b := 0) hdir hn contMDiff_const hv1 hT hν hK₁
    hK₂.le hK₃.le (by linarith) hr (by linarith) (fun s p hp => ?_)
    fun c hc => ⟨fun x hx hxd => ⟨(hD c hc).1 c (mem_ball_self hε) x (by linarith) (by linarith),
      ?_⟩, (hD c hc).2⟩
  · have h5 := hz.isBoundedAt s p (by linarith)
    refine ⟨MovingPath.isPathAt_const_iff.1 h5.toIsPathAt, ?_, h1 r (by linarith) z hz s p hp.le,
      h2 r (by linarith) z hz s p hp.le⟩
    have h6 := h5.defect_nonneg
    have h7 : κ / r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [MovingPath.defect] at h6
    linarith
  · exact (h3 r (by linarith) z hz c.re (c.im, exp (ν * c.im * I) * x)
      ((LinearTube.norm_exp_mul_snd ν (c, x)).trans_le hxd.le) fun s' hs' q hq =>
        le_norm_sq_alphaPath_of_flatBox hn hv1 hT (by linarith) (hD c hc).1 hx hxd.le hs' hq).2

end SeibergWitten.VortexPosition
