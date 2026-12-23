/-
Carried framings extend over new solid tori whose meridian loop bounds a disc.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.TubeExtension
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.TubeFraming

/-!
# Extension over a new solid torus

The coefficient of a carried framing is smooth, periodic and positive on the punctured new solid
torus, and it extends over the core if one meridian loop is null-homotopic among positive frames.

## Main results

* `Manifold3.ParallelGluing.exists_isTubeExtension`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


namespace KKT

/-- The factor which moves the plane into the unit disc and fixes the disc of radius `a`. -/
def discFactor (a : ℝ) (w : ℂ) : ℝ :=
  (1 + Real.smoothTransition ((‖w‖ - a) / (1 - a)) * ‖w‖)⁻¹

/-- The denominator of the factor is positive. -/
theorem discFactor_pos (a : ℝ) (w : ℂ) : 0 < discFactor a w :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (Real.smoothTransition.nonneg _) (norm_nonneg _)))

/-- The moved plane lies in the unit disc. -/
theorem norm_discFactor_smul_lt {a : ℝ} (ha : a < 1) (w : ℂ) : ‖discFactor a w • w‖ < 1 := by
  have hd : 0 < 1 + Real.smoothTransition ((‖w‖ - a) / (1 - a)) * ‖w‖ :=
    inv_pos.1 (discFactor_pos a w)
  rw [norm_smul, Real.norm_of_nonneg (discFactor_pos a w).le, discFactor, inv_mul_lt_iff₀ hd,
    mul_one]
  have h0 := mul_nonneg (Real.smoothTransition.nonneg ((‖w‖ - a) / (1 - a))) (norm_nonneg w)
  rcases lt_or_ge ‖w‖ 1 with h | h
  · linarith
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    linarith

/-- The disc of radius `a` is fixed. -/
theorem discFactor_of_le {a : ℝ} (ha : a < 1) {w : ℂ} (hw : ‖w‖ ≤ a) : discFactor a w = 1 := by
  rw [discFactor, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, add_zero, inv_one]

/-- The factor is smooth off the origin. -/
theorem contDiffAt_discFactor (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (discFactor a) w :=
  ((contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp w
    (((contDiffAt_norm ℝ hw).sub contDiffAt_const).div_const _)).mul (contDiffAt_norm ℝ hw)))).inv
      (inv_pos.1 (discFactor_pos a w)).ne'

/-- The regluing differential is periodic along the new core. -/
theorem regluingDeriv_add_two_pi (t : ℝ) (w : ℂ) :
    regluingDeriv (t + 2 * π) w = regluingDeriv t w := by
  have h : Complex.exp ((t + 2 * π : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  simp only [regluingDeriv, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The glued coefficient is periodic along the new core. -/
theorem gluedCoefficient_add_two_pi (κ : V₃ → M)
    (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (t : ℝ) (w : ℂ) :
    gluedCoefficient κ σ (t + 2 * π, w) = gluedCoefficient κ σ (t, w) := by
  have h : Complex.exp ((Real.log ‖w‖ : ℝ) - ((t + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.log ‖w‖ : ℝ) - (t : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  simp only [gluedCoefficient, regluingDeriv_add_two_pi, h]

end KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N}

namespace ParallelGluing

open KKT

variable (G : ParallelGluing oM κ I oN) {σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

include G in
/-- The glued coefficient is smooth where the old solid torus stays where the framing is. -/
theorem contDiffAt_gluedCoefficient {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U) {c : ι}
    (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0)
    (hκ : ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ = ‖w‖ → κ c (θ, z) ∈ U) :
    ContDiffAt ℝ ∞ (gluedCoefficient (κ c) σ) (t, w) := by
  obtain ⟨u, θ, -, -, hu, hnm, he⟩ := G.exists_old_eq hc t hw
  have hmem : G.tube c (t, w) ∈ G.map '' (U \ coresOn κ I) :=
    ⟨_, ⟨hκ θ _ (by rw [Complex.norm_exp]; simp [hu, Real.exp_log (norm_pos_iff.2 hw)]), hnm⟩,
      he.symm⟩
  refine (contDiffAt_frameCoefficient
    (G.isOpen_image_map (hU.sdiff G.isClosed_cores) fun x hx => hx.2)
    (G.isLocalFrameOn_pushFraming hU hσ) hmem (G.contMDiff_tube c hc (t, w))
    (G.bijective_mfderiv_tube hc _)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hw] with x hx
  exact (G.frameCoefficient_tube_eq σ hc x.1 hx).symm

include G in
/-- The glued coefficient of a positive framing is positive. -/
theorem det_gluedCoefficient_pos {U : Set M}
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x) {c : ι}
    (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0)
    (hκ : ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ = ‖w‖ → κ c (θ, z) ∈ U) :
    0 < (gluedCoefficient (κ c) σ (t, w)).det := by
  obtain ⟨u, θ, -, -, hu, hnm, he⟩ := G.exists_old_eq hc t hw
  rw [← G.frameCoefficient_tube_eq σ hc t hw]
  refine det_frameCoefficient_pos (G.preserves_tube c hc _) ?_
  rw [he]
  exact G.orientation_pushFraming hnm
    (hpos _ (hκ θ _ (by rw [Complex.norm_exp]; simp [hu, Real.exp_log (norm_pos_iff.2 hw)])))

include G in
/-- **Extension over a new solid torus.** If the meridian loop of the carried framing on the
circle of radius `ρ / 2` is null-homotopic, the carried framing extends over
the new solid torus unchanged from radius `ρ` on. -/
theorem exists_isTubeExtension {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U)
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x)
    {c : ι} (hc : c ∈ I) (hκ : ∀ θ : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → κ c (θ, z) ∈ U)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {L : C(Circle, ClosedBall.PositiveFrames 3)}
    (hL : L.Nullhomotopic)
    (hLG : ∀ z : Circle, (L z : Fin 3 → E₃) =
      coefficientFrames (gluedCoefficient (κ c) σ (0, (ρ / 2) • (z : ℂ)))) :
    ∃ F, IsTubeExtension (κ c) σ ρ F := by
  set a := (1 + ρ) / 2 with ha
  have ha1 : a < 1 := by rw [ha]; linarith
  have hρa : ρ < a := by rw [ha]; linarith
  set H : V₃ → V₃ →L[ℝ] V₃ := fun x => gluedCoefficient (κ c) σ (x.1, discFactor a x.2 • x.2)
    with hH
  have hne : ∀ {w : ℂ}, w ≠ 0 → discFactor a w • w ≠ 0 := fun hw =>
    smul_ne_zero (discFactor_pos a _).ne' hw
  have hsm : ∀ {x : V₃}, x.2 ≠ 0 → ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ = ‖discFactor a x.2 • x.2‖ →
      κ c (θ, z) ∈ U := fun hx θ z hz =>
    hκ θ z (fun e => hne hx (norm_eq_zero.1 (by rw [← hz, e, norm_zero])))
      (hz ▸ norm_discFactor_smul_lt ha1 _)
  have hHd : ContDiffOn ℝ ∞ H {x | x.2 ≠ 0} := fun x hx =>
    ((G.contDiffAt_gluedCoefficient hU hσ hc x.1 (hne hx) (hsm hx)).comp
      (f := fun y : V₃ => (y.1, discFactor a y.2 • y.2)) x
      (contDiffAt_fst.prodMk (((contDiffAt_discFactor a hx).comp x contDiffAt_snd).smul
        contDiffAt_snd))).contDiffWithinAt
  have hHdet : ∀ x : V₃, x.2 ≠ 0 → 0 < (H x).det := fun x hx =>
    G.det_gluedCoefficient_pos hpos hc x.1 (hne hx) (hsm hx)
  obtain ⟨F₀, hF₀, hper, hdet, heq⟩ := exists_contDiff_extend_tube hHd
    (fun t w _ => gluedCoefficient_add_two_pi _ _ t _) hHdet hρ0 (by
      convert hL using 1
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      show coefficientFrames (H (0, (ρ / 2) • (z : ℂ))) = _
      rw [hLG z, hH]
      simp only [discFactor_of_le ha1 (show ‖(ρ / 2) • (z : ℂ)‖ ≤ a by
        rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg (half_pos hρ0).le]; linarith), one_smul])
  have hov : ∀ x : V₃, ρ ≤ ‖x.2‖ → ‖x.2‖ ≤ a → F₀ x = gluedCoefficient (κ c) σ x :=
    fun x h1 h2 => by
      rw [heq x h1, hH]
      simp only [discFactor_of_le ha1 h2, one_smul]
  refine ⟨fun x => if ‖x.2‖ < a then F₀ x else gluedCoefficient (κ c) σ x,
    ⟨fun x hx => ?_, fun t w => ?_, fun x hx => ?_, fun x h1 h2 => ?_⟩⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖x.2‖ a with h | h
    · refine hF₀.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with z hz
      exact if_pos hz
    · have hx0 : x.2 ≠ 0 := fun e => by simp [e] at h; linarith
      refine (G.contDiffAt_gluedCoefficient hU hσ hc x.1 hx0 fun θ z hz =>
        hκ θ z (fun e => by simp [e] at hz; exact hx0 (norm_eq_zero.1 hz.symm))
          (hz ▸ hx)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show ρ < ‖x.2‖ by linarith)] with z hz
      split_ifs with hza
      · exact hov z (le_of_lt hz) hza.le
      · rfl
  · simp only [hper t w, gluedCoefficient_add_two_pi]
  · split_ifs with h
    · exact hdet x
    · have hx0 : x.2 ≠ 0 := fun e => by simp [e] at h; linarith
      exact G.det_gluedCoefficient_pos hpos hc x.1 hx0 fun θ z hz =>
        hκ θ z (fun e => by simp [e] at hz; exact hx0 (norm_eq_zero.1 hz.symm)) (hz ▸ hx)
  · split_ifs with h
    · exact hov x h1 h.le
    · rfl

end ParallelGluing

end Manifold3

end
