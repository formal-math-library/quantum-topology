/-
How often the spinor of a pair near a generator turns about the short orbit.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoxCount
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.LargeField.NearbySections
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Winding numbers about the short orbit

A stationary pair near the generator `[y, k]` of a Heegaard diagram has `k` zeros across the short
orbit. So the spinors near it turn `k` times about this orbit.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.HasLabel.hasWinding`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField (alphaPart alphaPath)
open SeibergWitten.VortexPosition (tubeSection)
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L} {y : SymmetricProductSpace S g} {k : ℕ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {Q : VortexLine.LinearTube e}
  {x x' : MonopoleFloer.Field M}

/-- **A pair near a generator** turns about the short orbit as often as the generator says, if it
has no other zeros near this orbit. -/
theorem PlugField.HasLabel.hasWinding (h : F.HasLabel (direction he u) ε y k x')
    (hx' : ∀ z, ‖x.2 z - x'.2 z‖ ≤ 1 / 16)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hx : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x) (hQ : ∀ p, Q p = F.short p)
    (hQr : Q.radius ≤ F.short.radius)
    (hQd : ∀ p, ‖p.2‖ < Q.radius → direction he u (Q p) = ![-1, 0, 0])
    (h0 : ∀ w : ℂ, Q.radius / 2 ≤ ‖w‖ → ‖w‖ ≤ F.short.radius / 2 → 3 / 4 ≤ ‖alphaPart ![1, 0, 0]
      (direction he u (F.short (0, w))) (x.2 (F.short (0, w)))‖ ^ 2) (ν : ℝ) :
    HasWinding (fun t => tubeSection he u Q ν (fun _ => x)
      (0, Q.radius / 2 * exp (2 * Real.pi * t * I))) 1 k := by
  obtain ⟨P, hPF, hPd, hPx⟩ := PathSequence.exists_const F.toExactField hdir hn hx
  have h1 := (h P 0 0 hPF hPd (hPx ▸ hx) (fun t _ z => by simpa [hPx] using hx' z)).integral_short
  have hr := Q.radius_pos
  have hα (t : ℝ) (w : ℂ) (hw : ‖w‖ < F.short.radius) : alphaPath (P.field 0).isFrame
      (fun z => (P.field 0).vector (P.direction z) z) (P.field 0).field (P.path 0) t
        (F.short (0, w)) =
        alphaPart ![1, 0, 0] (direction he u (F.short (0, w))) (x.2 (F.short (0, w))) := by
    rw [alphaPath, P.direction_eq, hPF, hPd, hPx, F.field_short _ hw]
  have hF (w : ℂ) (hw : ‖w‖ < F.short.radius) :
      ∀ᶠ z in 𝓝 (F.short (0, w)), (P.field 0).field z ⬝ᵥ (P.field 0).field z = 1 := by
    rw [← (F.short.isLocalDiffeomorphAt F.isFrame (p := (0, w)) hw).map_nhds_eq',
      Filter.eventually_map]
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw] with q hq
    simp [hPF, F.field_short q hq, dotProduct, Fin.sum_univ_three]
  have hD0 (w : ℂ) (hw : ‖w‖ < F.short.radius) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => F.short (0, w)) w :=
    (F.short.contMDiffOn.contMDiffAt ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      hw)).comp w (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hB (ζ : ℂ) (hζ : ‖ζ‖ < 2) : ‖((Q.radius / 2 : ℝ) * ζ : ℂ)‖ < F.short.radius := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  -- the smaller disc
  have h2 {R : ℝ} (hR : 0 < R) (hRF : R < F.short.radius) :=
    integral_discDensity_mul (τ := P.form 0) (D := fun w => ((0 : ℝ), F.short (0, w))) hR
      fun w hw => contMDiffAt_const.prodMk ((hD0 w ((mem_ball_zero_iff.1 hw).trans hRF)).of_le
        (by simp))
  have h3 : ∫ ζ in ball 0 1, discDensity (P.form 0)
      (fun ζ => ((0 : ℝ), F.short (0, (Q.radius / 2 : ℝ) * ζ))) ζ = k := by
    rw [h2 (by positivity) (by linarith)]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball (by linarith : Q.radius / 2 ≤ F.short.radius / 2))
        fun w hw => ?_).symm.trans ?_
    · have h4 : ‖w‖ < F.short.radius / 2 := mem_ball_zero_iff.1 hw.1
      have h5 := h0 w (not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h)) h4.le
      rw [discDensity, (P.isWindingForm 0).eq_zero_of_eventually (P.contMDiff_direction_field 0)
        (P.direction_field_self 0) (P.field 0).contMDiff (hPx ▸ hx) (hF w (by linarith))
          fun h6 => ?_]
      · rfl
      · have h7 : ‖alphaPath _ _ _ _ _ _‖ ^ 2 < 3 / 4 := h6
        rw [hα 0 w (by linarith)] at h7
        linarith
    · rw [← h2 (by linarith [F.short.radius_pos]) (by linarith [F.short.radius_pos])]
      simpa using h1
  have h4 := (P.isWindingForm 0).hasWinding (P.contMDiff_direction_field 0)
    (P.direction_field_self 0) (P.field 0).contMDiff (hPx ▸ hx)
    (isOpen_ball (x := (0 : ℂ)) (ε := 2)) (closedBall_subset_ball (by norm_num))
    (E := fun ζ => F.short (0, (Q.radius / 2 : ℝ) * ζ)) (fun ζ hζ => ?_)
    (q := fun _ => orbitSpinor 1) (s := 0) (k := k) (fun ζ hζ => ?_) contDiffOn_const
    (fun ζ hζ => ?_) (fun ζ hζ => ?_) (by exact_mod_cast h3)
  · refine (iff_of_eq (congrArg (HasWinding · 1 (k : ℤ)) (funext fun t => ?_))).1 h4
    have h5 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rw [hα _ _ (hB _ (h5.trans_lt one_lt_two)), P.direction_eq, hPd]
    simp [tubeSection, LargeField.lineCoordinate, VortexLine.LinearTube.flatBox, hQ, alphaPath]
  · exact ((hD0 _ (hB ζ (mem_ball_zero_iff.1 hζ))).comp ζ
      (ContDiff.contMDiff (by fun_prop)).contMDiffAt).contMDiffWithinAt
  · exact (hF _ (hB ζ (mem_ball_zero_iff.1 hζ))).self_of_nhds
  · have h5 := hQd (0, (Q.radius / 2 : ℝ) * ζ) ?_
    · rw [hQ] at h5
      rw [P.direction_eq, hPd, h5, hPF, F.field_short _ (hB ζ (mem_ball_zero_iff.1 hζ))]
      exact ⟨by simp [VortexSurface.norm_orbitSpinor], VortexSurface.imQ_mul_orbitSpinor 1⟩
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith [mem_ball_zero_iff.1 hζ]
  · rw [hα _ _ (hB ζ (by linarith))]
    refine h0 _ ?_ ?_ <;> rw [norm_mul, hζ, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

end SeibergWitten.HeegaardPlug
