/-
The vortex monopoles on the twisted solid torus are the official configurations of vortices.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Vortex
import Canon.Published5.SeibergWittenVortex

/-!
# The vortices on the twisted solid torus

The classification of monopoles on the twisted solid torus writes the vortex of a radial profile in
the coordinates of three-space, the core being the first axis.  These are the configurations
`Published5.vortexSpinor` and `Published5.vortexGauge` of a pair `(B, α)`, for the frame of the
solid torus: with `v` the profile and `z` the complex coordinate of the planes across the core, the
section is `α = 2 √r exp (v / 2) z ^ k`, and `B = d + i b` has `b = k s` along the core and half of
the differential of `v`, turned by a right angle, on the planes.

## Main results

* `Links5.vortexSpinor_eq`: the spinors agree.
* `Links5.vortexGauge_eq`: the gauge fields agree.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold SeibergWitten SeibergWitten.SolidTorus

noncomputable section

namespace Links5

/-- **The spinors agree.** The spinor of a radial profile on the solid torus is the official one
of the section `2 √r exp (v / 2) z ^ k`, for the coordinate `z = y 1 + i y 2` of the planes across the
core. -/
theorem vortexSpinor_eq (r : ℝ) (k : ℕ) (v : ℝ → ℝ) :
    SolidTorus.vortexSpinor r k v = Published5.vortexSpinor fun y : Fin 3 → ℝ =>
      2 * √r * Real.exp (v (coreDistSq y) / 2) * (⟨y 1, y 2⟩ : ℂ) ^ k := by
  funext y
  have hz : discCoord y = starRingEnd ℂ ⟨y 1, y 2⟩ := by
    apply Complex.ext <;> simp [discCoord]
  have hc : ((2 * √r * Real.exp (v (coreDistSq y) / 2) : ℝ) : ℂ) * discCoord y ^ k =
      starRingEnd ℂ (2 * √r * Real.exp (v (coreDistSq y) / 2) * ⟨y 1, y 2⟩ ^ k) := by
    simp [hz, -Complex.ofReal_exp, map_ofNat (starRingEnd ℂ)]
  rw [SolidTorus.vortexSpinor, hc, Published5.vortexSpinor]
  generalize (2 * √r * Real.exp (v (coreDistSq y) / 2) * ⟨y 1, y 2⟩ ^ k : ℂ) = c
  ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- **The gauge fields agree.** The gauge field of a radial profile `v` with the derivative `u` on
the solid torus is the official one of the connection `d + i b` with `b = k s` along the core and
half of the differential of `v`, turned by a right angle, on the planes across it. -/
theorem vortexGauge_eq {q : ℝ → ℝ} (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s : ℝ)
    (k : ℕ) {v u : ℝ → ℝ} (hvu : ∀ σ, 0 ≤ σ → HasDerivWithinAt v (u σ) (Ici 0) σ) :
    SolidTorus.vortexGauge q s k u = Published5.vortexGauge
      (isLocalFrameOn_torusFrame (s := s) hqs hq) fun y => ![k * s,
        -(frameDeriv (torusFrame q s) 2 (fun y => v (coreDistSq y)) y / 2),
        frameDeriv (torusFrame q s) 1 (fun y => v (coreDistSq y)) y / 2] := by
  funext y
  have hω : ∀ i, frameLeviCivitaCoeff (isLocalFrameOn_torusFrame (s := s) hqs hq) i 1 2 y =
      spinScalar q s y i := fun i =>
    congrArg QuaternionAlgebra.imI (spinCoeff_torusFrame (s := s) hqs hq i y)
  have hd := hasFDerivAt_comp_coreDistSq (hvu _ (coreDistSq_nonneg y))
  funext j
  rw [Published5.vortexGauge, hω]
  simp only [SolidTorus.vortexGauge, frameDeriv_torusFrame, hd.fderiv]
  fin_cases j <;> simp [frameField] <;> ring

end Links5
