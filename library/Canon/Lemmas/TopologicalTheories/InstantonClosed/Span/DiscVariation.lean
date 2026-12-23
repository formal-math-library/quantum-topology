/-
Derivatives of cylinder functions along lines of connections as integrals over the disc.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Variations over discs

The derivative of a cylinder function along a line of connections is the integral over the disc
of the differential of its function at the transports round the loops on their variations.  It is
continuous in the point of the disc, and near functions give near integrands.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_eval_discVariation`: the derivative.
* `FarTopology.InstantonClosed.abs_fderiv_sub_le`: near functions give near integrands.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed Metric

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The plane of the disc. -/
private abbrev Disc : Type := EuclideanSpace ℝ (Fin 2)

/-- The transports round the loops through a point of the disc, and their derivatives. -/
def discData (A b : Form M) (q : Fin l → ℝ → Disc → M) (y : Disc) :
    (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) :=
  (fun j => curveTransport e A (fun τ => q j τ y) (2 * Real.pi),
    fun j => -(curveTransport e A (fun τ => q j τ y) (2 * Real.pi) *
      curveVariation e A b (fun τ => q j τ y) (2 * Real.pi)))

/-- The integrand of the derivative of a cylinder function. -/
def discVariation (A b : Form M) (D : CylinderData M) (y : Disc) : ℝ :=
  fderiv ℝ D.h (discData e A b D.q y).1 (discData e A b D.q y).2

/-- The holonomies are the transports along the loops, with their derivatives. -/
theorem loopHolonomy_eq (D : CylinderData M) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (y : Disc) :
    loopHolonomy e 0 (fun k p => D.q k p.1 p.2) A y = (discData e A b D.q y).1 ∧
      HasDerivAt (fun s : ℝ => loopHolonomy e 0 (fun k p => D.q k p.1 p.2) (A + s • b) y)
        (discData e A b D.q y).2 0 := by
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × Disc) (𝓡 3) ∞ fun p : ℝ × Disc => D.q k p.1 p.2 :=
    D.contMDiff_q
  have hline : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => D.q k τ y := fun k =>
    (hq k).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hT : ∀ k τ, LinearTransport.transport 0
      (loopPullback e (fun p : ℝ × Disc => D.q k p.1 p.2) A) (τ, y) =
      curveTransport e A (fun τ => D.q k τ y) τ := fun k τ => by
    have hc := contDiff_loopPullback e (hq k) hA
    have h := eq_curveTransport_mul e (hline k) hA convex_univ (mem_univ 0)
      (u := fun r => LinearTransport.transport 0
        (loopPullback e (fun p : ℝ × Disc => D.q k p.1 p.2) A) (r, y)) (fun r _ => by
        rw [alongCurve_eq_loopPullback e (hq k) A r y]
        exact (LinearTransport.hasDerivAt_transport 0 hc r y).hasDerivWithinAt) (mem_univ τ)
    rw [LinearTransport.transport_zero 0 hc (re_loopPullback e hA) y, mul_one] at h
    exact h
  refine ⟨funext fun k => hT k _, hasDerivAt_pi.2 fun k => ?_⟩
  refine (hasDerivAt_loopHolonomy e 0 hq hA hb k y).congr_deriv ?_
  simp only [discData, loopHolonomy, curveVariation, hT,
    alongCurve_eq_loopPullback e (hq k) b _ y]

/-- The disc data depend continuously on the point. -/
theorem continuous_discData (D : CylinderData M) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : Continuous (discData e A b D.q) := by
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × Disc) (𝓡 3) ∞ fun p : ℝ × Disc => D.q k p.1 p.2 :=
    D.contMDiff_q
  have h := contDiff_loopHolonomy_line e 0 hq hA hb
  have h1 : Continuous fun y : Disc => (discData e A b D.q y).1 := by
    have h2 : Continuous fun y : Disc =>
        loopHolonomy e 0 (fun k p => D.q k p.1 p.2) (A + (0 : ℝ) • b) y :=
      h.continuous.comp (f := fun y : Disc => ((0 : ℝ), y)) (by fun_prop)
    simpa only [zero_smul, add_zero, fun y => (loopHolonomy_eq e D hA hb y).1] using h2
  refine h1.prodMk ?_
  have h2 : Continuous fun y : Disc =>
      deriv (fun s : ℝ => loopHolonomy e 0 (fun k p => D.q k p.1 p.2) (A + s • b) y) 0 :=
    (LineJets.contDiff_deriv_slice h).continuous.comp (f := fun y : Disc => ((0 : ℝ), y))
      (by fun_prop)
  simp only [fun y => ((loopHolonomy_eq e D hA hb y).2).deriv] at h2
  exact h2

/-- The integrand is continuous. -/
theorem continuous_discVariation (D : CylinderData M) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : Continuous (discVariation e A b D) :=
  ((D.contDiff_h.continuous_fderiv (by simp)).comp (continuous_discData e D hA hb).fst).clm_apply
    (continuous_discData e D hA hb).snd

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The derivative of a cylinder function along a line of connections.** -/
theorem hasDerivAt_eval_discVariation (D : CylinderData M) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : HasDerivAt (fun s : ℝ => D.eval e (A + s • b))
      (∫ y, discVariation e A b D y * D.μ y) 0 := by
  set q : Fin D.l → ℝ × Disc → M := fun k p => D.q k p.1 p.2 with hqdef
  set F : ℝ × Disc → ℝ := fun p => D.h (loopHolonomy e 0 q (A + p.1 • b) p.2) * D.μ p.2
  have hF : ContDiff ℝ ∞ F :=
    (D.contDiff_h.comp (contDiff_loopHolonomy_line e 0 D.contMDiff_q hA hb)).mul
      (D.contDiff_μ.comp contDiff_snd)
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  have hF0 : ∀ s, ∀ y ∉ closedBall (0 : Disc) 1, F (s, y) = 0 := fun s y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [F, hμ y (by linarith)]
  have h : HasDerivAt (fun s : ℝ => ∫ y, F (s, y)) (∫ y, deriv (fun r : ℝ => F (r, y)) 0) 0 :=
    PlaneIntegral.hasDerivAt_integral volume hF (isCompact_closedBall 0 1) hF0 0
  have heval : (fun s : ℝ => D.eval e (A + s • b)) = fun s : ℝ => ∫ y, F (s, y) :=
    funext fun s => D.eval_eq_loopHolonomy e 0 (hA.add (hb.smul s))
  have hpt : ∀ y, deriv (fun r : ℝ => F (r, y)) 0 = discVariation e A b D y * D.μ y := fun y => by
    obtain ⟨hu, hdu⟩ := loopHolonomy_eq e D hA hb y
    have hv : loopHolonomy e 0 q (A + (0 : ℝ) • b) y = (discData e A b D.q y).1 := by
      rw [zero_smul, add_zero]; exact hu
    have h1 : HasDerivAt (fun r : ℝ => D.h (loopHolonomy e 0 q (A + r • b) y))
        (discVariation e A b D y) 0 :=
      (D.contDiff_h.differentiable (by simp) (discData e A b D.q y).1).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hdu hv.symm
    exact (h1.mul_const (D.μ y)).deriv
  rw [heval, ← integral_congr_ae (ae_of_all _ hpt)]
  exact h

/-- Near functions have near differentials at the relabelled argument. -/
theorem abs_fderiv_sub_le {l' : ℕ} (hl : l' = l) {h : (Fin l → ℍ[ℝ]) → ℝ}
    {h' : (Fin l' → ℍ[ℝ]) → ℝ} (w v : Fin l' → ℍ[ℝ]) {ε : ℝ}
    (hε : ‖iteratedFDeriv ℝ 1 h (fun j => w (Fin.cast hl.symm j)) -
      iteratedFDeriv ℝ 1 (fun u : Fin l → ℍ[ℝ] => h' fun j => u (Fin.cast hl j))
        (fun j => w (Fin.cast hl.symm j))‖ ≤ ε) :
    |fderiv ℝ h' w v - fderiv ℝ h (fun j => w (Fin.cast hl.symm j))
        (fun j => v (Fin.cast hl.symm j))| ≤ ε * ‖v‖ := by
  subst hl
  simp only [Fin.cast_eq_self] at hε ⊢
  have h1 := ((iteratedFDeriv ℝ 1 h w - iteratedFDeriv ℝ 1 h' w).le_opNorm fun _ => v)
  simp only [_root_.sub_apply, iteratedFDeriv_one_apply, Fin.prod_univ_one,
    Real.norm_eq_abs] at h1
  rw [abs_sub_comm]
  exact h1.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg v))

end FarTopology.InstantonClosed
