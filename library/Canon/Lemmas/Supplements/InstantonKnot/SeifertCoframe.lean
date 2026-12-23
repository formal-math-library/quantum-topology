/-
Coframes of the closures of knots with an angle.
-/
import Canon.Lemmas.Gauge.KirkKlassen.TubeIntegral
import Canon.Lemmas.Supplements.InstantonKnot.BoundaryFrames
import Canon.Lemmas.Supplements.InstantonKnot.ClosureCoframe

/-!
# Coframes of the closures of knots that bound a surface

A 3-manifold has a smooth frame, and a knot in it has an angle: a smooth map of its complement to
the circle that has `1` as a regular value and depends, in a tube of the knot, on the angle of the
disc coordinate alone.  Then the closure of the exterior by an annulus has a continuous coframe.
For the disc coordinate of the tube gives, along the boundary of the fibre over `1`, frames which
are not null-homotopic.

## Main result

* `Supplements.exists_coframe_closed_of_angle`: the coframe.
-/

open Set Filter Function Topology Matrix Skein.FrameSign
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

open GaugeAnalysis.KnotClosure Manifold3.KKT

/-- A null-homotopic loop of frames is even. -/
theorem loopSign_eq_one {κ : C(Circle, Frame)} (h : κ.Nullhomotopic) : loopSign κ = 1 := by
  obtain ⟨c, hc⟩ := h
  rw [loopSign_eq_of_homotopic hc]
  exact (FundamentalGroup.segValue_comp (F := fun _ : ℝ => c) (s := univ) ordConnected_univ
    continuousOn_const (θ := fun _ => 0) continuousOn_const (mapsTo_univ _ _)).trans
      (FundamentalGroup.segValue_self _ _)

/-- The frame that an endomorphism gives to the plane. -/
def planeFrame {C : ℝ × ℂ →L[ℝ] Fin 3 → ℝ} (hC : Injective C) : C(posEndo, Frame) where
  toFun B := flagFrame (C ((B : ℝ × ℂ →L[ℝ] ℝ × ℂ) (0, 1)))
    (C ((B : ℝ × ℂ →L[ℝ] ℝ × ℂ) (0, Complex.I)))
  continuous_toFun := by
    rw [← continuousOn_univ]
    refine continuousOn_flagFrame_comp (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun B _ => ?_
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : a • ((0 : ℝ), (1 : ℂ)) + b • ((0 : ℝ), Complex.I) = 0 :=
      FurtherNotions.ClosureFrame.injective_of_mem_posEndo B.2 (hC (by
        rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hab, map_zero, map_zero]))
    simpa [Complex.ext_iff] using h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The product of a line and a plane as a space of triples, `(t, z)` as `(t, re z, im z)`. -/
def tripleCoords : (ℝ × ℂ) ≃L[ℝ] (Fin 3 → ℝ) :=
  Gauge.tubeCoord.symm.trans (EuclideanSpace.equiv (Fin 3) ℝ)

/-- The coframe of a frame. -/
def frameCoframe (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (tripleCoords.symm : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ).comp
    (LinearMap.toContinuousLinearMap (frameCoords he x))

/-- The coframe of a frame is injective. -/
theorem injective_frameCoframe (x : M) : Injective (frameCoframe he x) :=
  tripleCoords.symm.injective.comp (injective_frameCoords he x)

/-- The coframe of a frame is continuous. -/
theorem continuous_frameCoframe :
    Continuous fun u : TangentBundle (𝓡 3) M => frameCoframe he u.proj u.2 :=
  tripleCoords.symm.continuous.comp (continuous_frameCoords he)

include he in
/-- **The closure of a knot with an angle has a coframe.** -/
theorem exists_coframe_closed_of_angle [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {φ : ℂ → ℂ}
    {θ : M → ℂ} (hφ : HasFDerivAt (fun z => (φ z).im) Complex.imCLM 1)
    (hφ1 : ∀ z, ‖z‖ = 1 → (φ z = 1 ↔ z = 1)) (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ)
    (hn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hr : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = φ (w / ‖w‖)) :
    ∃ A : Closed T → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ p, Injective (A p)) ∧
      Continuous fun u : TangentBundle (𝓡 3) (Closed T) => A u.proj u.2 := by
  obtain ⟨ε, hε, hp⟩ := exists_smul_tubeField_pos T (injective_frameCoframe he)
  have hΩ : ∀ y, Injective (ε • frameCoframe he y) := fun y v w h =>
    injective_frameCoframe he y (smul_right_injective _ hε h)
  have hΩc := (continuous_frameCoframe he).const_smul ε
  obtain ⟨E, hE⟩ := exists_map_tubeField T hΩ hΩc hp
  let L (s : ℂ) : C(Circle, posEndo) := E.comp ⟨fun z => (z, s), by fun_prop⟩
  refine exists_coframe_closed T hΩ hΩc (L := L 0) (fun t => hE t 0) fun ⟨c, hc⟩ => ?_
  have hL : (L 1).Homotopic (L 0) := ⟨{
    toFun := fun p => E (p.2, ((1 - (p.1 : ℝ) : ℝ) : ℂ))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp [L]
    map_one_left := fun x => by simp [L] }⟩
  let C : ℝ × ℂ →L[ℝ] Fin 3 → ℝ := ε⁻¹ • (tripleCoords : ℝ × ℂ →L[ℝ] Fin 3 → ℝ)
  have hC : Injective C := fun v w h =>
    tripleCoords.injective (smul_right_injective _ (inv_ne_zero hε) h)
  let D (v : ℝ × ℂ) : C(Circle, Fin 3 → ℝ) :=
    ⟨fun z => C ((L 1 z : ℝ × ℂ →L[ℝ] ℝ × ℂ) v), by fun_prop⟩
  have hD : ∀ (v : ℝ × ℂ) (t : ℝ), D v (Circle.exp t) = frameCoords he (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) v) := fun v t => by
    have h1 : (L 1 (Circle.exp t) : ℝ × ℂ →L[ℝ] ℝ × ℂ) v = ε • frameCoframe he (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) v) := DFunLike.congr_fun (hE t 1) v
    show C _ = _
    rw [h1, map_smul]
    exact (smul_inv_smul₀ hε _).trans (tripleCoords.apply_symm_apply _)
  have h1 := loopSign_disc he T hφ hφ1 hθ hn hr hT o (hD (0, 1)) (hD (0, Complex.I))
    (κ := (planeFrame hC).comp (L 1)) fun _ => rfl
  rw [loopSign_eq_one ((show (L 1).Nullhomotopic from ⟨c, hL.trans hc⟩).comp_right _)] at h1
  exact absurd h1 (by decide)

end Supplements

end
