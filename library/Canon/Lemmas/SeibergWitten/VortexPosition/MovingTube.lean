/-
Solutions for moving fields in the tube of a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.BoundedAt
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeSection

/-!
# Solutions in the tube of an orbit

In the tube of a closed orbit the field has length one and does not move. There we consider
solutions of the Seiberg-Witten equations for all times, whose zeros converge to the sheets of a
surface and to the orbit.

## Main definitions

* `SeibergWitten.VortexPosition.tubeSection`: the part of a path along the field, in flat
  coordinates.
* `SeibergWitten.VortexPosition.IsBoundedOnTube`: solutions of the expected size in a tube.
* `SeibergWitten.VortexPosition.HasTubeLimit`: sequences whose zeros converge to sheets.

## Main result

* `SeibergWitten.VortexPosition.IsBoundedOnTube.comp_add_const`: solutions moved in time.
-/

open Complex EmbeddedContact.Ends Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (T : LinearTube e)

/-- The part of the path `z` along the field in the flat coordinates of a tube that turns with the
speed `ν`. -/
def tubeSection (ν : ℝ) (z : ℝ → MonopoleFloer.Field Y) : ℂ × ℂ → ℂ :=
  lineCoordinate he u (fun _ => ![1, 0, 0]) z (T.flatBox ν) fun _ => orbitSpinor 1

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Up to the distance `R` from the orbit the path `z` solves the equations at all times, and it has
the expected size. The number `κ` bounds the mass of its zeros. -/
structure IsBoundedOnTube (κ R r : ℝ) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  isBoundedAt (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < R) :
    MovingPath.IsBoundedAt he u (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) κ r z t (T p)
  mass_le (s : ℝ) : ∫ p in Icc s (s + 1) ×ˢ T.image R,
    r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ κ

variable {he u T} in
/-- Solutions in a tube, moved in time. -/
theorem IsBoundedOnTube.comp_add_const [CompactSpace Y] {κ R r : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} (h : IsBoundedOnTube he u T κ R r z) (a : ℝ) :
    IsBoundedOnTube he u T κ R r fun t => z (t + a) where
  isBoundedAt t p hp := (h.isBoundedAt (t + a) p hp).comp_add_const
  mass_le s := by
    have := isFiniteMeasure_frameVolume he
    have h1 : MeasurePreserving ((MeasurableEquiv.addRight a).prodCongr (MeasurableEquiv.refl Y))
        (volume.prod (frameVolume e)) (volume.prod (frameVolume e)) :=
      (measurePreserving_add_right volume a).prod (.id _)
    have h2 := h1.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun p => r * |MovingPath.defect (fun _ _ => 1) z p.1 p.2|)
      (Icc (s + a) (s + a + 1) ×ˢ T.image R)
    refine le_of_eq_of_le ?_ (h2.trans_le (h.mass_le (s + a)))
    congr 2
    ext p
    change p.1 ∈ Icc s (s + 1) ∧ p.2 ∈ T.image R ↔
      p.1 + a ∈ Icc (s + a) (s + a + 1) ∧ p.2 ∈ T.image R
    simp [add_right_comm s a 1]

/-- The zeros of the paths `z n` in a tube converge to the sheets `a` and `a'` of the late and the
early end of a surface. If `k` is not zero, they also converge to the orbit, with the multiplicity
`k`. -/
structure HasTubeLimit (ν κ R S : ℝ) (k : ℕ) {q q' : ℕ} (a : Fin q → ℂ → ℂ) (a' : Fin q' → ℂ → ℂ)
    (r : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field Y) : Prop where
  tendsto_atTop : Tendsto r atTop atTop
  eventually_isBoundedOnTube : ∀ᶠ n in atTop, IsBoundedOnTube he u T κ R (r n) (z n)
  eventually_norm_sub_le (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ c x : ℂ, S < c.re → ‖x‖ < R →
    (‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4 →
      (k ≠ 0 ∧ ‖x‖ ≤ η) ∨ ∃ i, ‖x - a i c‖ ≤ η) ∧
    (‖tubeSection he u T ν (z n) (-c, x)‖ ^ 2 < 3 / 4 →
      (k ≠ 0 ∧ ‖x‖ ≤ η) ∨ ∃ i, ‖x - a' i c‖ ≤ η)
  exists_eventually_norm_le : ∃ ρ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ, |c.re| ≤ S + 1 →
    ‖x‖ ≤ ρ → ‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4 → k ≠ 0 ∧ ‖x‖ ≤ η
  exists_hasWinding (hk : k ≠ 0) : ∃ c : ℂ, |c.re| ≤ S + 1 ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
    HasWinding (fun t => tubeSection he u T ν (z n) (c, s * exp (2 * Real.pi * t * I))) 1 k
  exists_hasWinding_late (i : Fin q) : ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
    HasWinding (fun t => tubeSection he u T ν (z n) (c, a i c + s * exp (2 * Real.pi * t * I))) 1 1
  exists_hasWinding_early (i : Fin q') : ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
    HasWinding (fun t => tubeSection he u T ν (z n) (-c, a' i c + s * exp (2 * Real.pi * t * I))) 1
      1

end SeibergWitten.VortexPosition
