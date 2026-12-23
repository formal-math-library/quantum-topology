/-
Small energy on a strip bounds the velocity of a solution of interpolating data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBochner
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingMeanValue

/-!
# The velocity of a solution of interpolating data under small energy

Interpolating data are one path of frames, constant outside `[0, 1]`, with bounded gradients.  So
small energy of a solution on a strip bounds its velocity there, up to one, with constants of the
data alone.  The equation is needed only near the strip.

## Main results

* `FarTopology.InstantonClosed.exists_homotopy_velocityDensity_le_of_integral_le`: small energy
  on a strip bounds the velocity on the half strip.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **Small energy on a strip bounds the velocity of a solution of interpolating data on the half
strip**, up to one, with constants of the data alone. -/
theorem exists_homotopy_velocityDensity_le_of_integral_le : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      ∀ t₀ r : ℝ, 0 < r → (∀ s, |s - t₀| ≤ r → ∀ᶠ q in 𝓝 s, formVelocity A q =
        matForm (H.frameVelocity q) (A q) + starCurvature (H.frame q) (A q) +
          H.gradient q (A q)) →
        (∫ s in (t₀ - r)..(t₀ + r), ∫ y, velocityDensity (movingVelocity e H.frame A s) y
          ∂frameVolume (H.frame s).toFun) ≤ ε →
        ∀ t x, |t - t₀| ≤ r / 2 → velocityDensity (movingVelocity e H.frame A t) x ≤
          C * (∫ s in (t₀ - r)..(t₀ + r), ∫ y, velocityDensity (movingVelocity e H.frame A s) y
            ∂frameVolume (H.frame s).toFun) * ((r ^ 4)⁻¹ + 1) + 1 := by
  obtain ⟨L, hL, hG⟩ := exists_isBoundedGradient H
  obtain ⟨ε, C, hε, hC, h⟩ := exists_moving_velocityDensity_le_of_integral_le
    (F := fun _ => H.frame) (c := 0) (d := 0) (a := 0) (b := 1)
    (fun a b => (H.smooth_frame a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      ((contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd))
    (fun _ _ t ht => H.frame_left t ht.le) (fun _ _ t ht => H.frame_right t ht.le) hL
  exact ⟨ε, C, hε, hC, fun A hA hA' => h 0 ⟨le_rfl, le_rfl⟩ H.baseGradient A hG
    (isMovingSolution_of_flow H hA hA' fun _ hs => hs)⟩

end FarTopology.InstantonClosed

end
