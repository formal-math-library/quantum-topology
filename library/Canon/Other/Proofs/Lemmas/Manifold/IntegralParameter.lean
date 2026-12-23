import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Integrals depending on a point of a manifold

The integral over an interval of a smooth integrand is a smooth function of a parameter running
in a manifold.
-/

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

/-- An interval integral of a smooth integrand is smooth in a parameter in a manifold. -/
theorem contMDiff_intervalIntegral {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {F : ℝ × M → ℝ}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ F) (a b : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x => ∫ s in a..b, F (s, x) := by
  intro x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))
  set B := OpenPartialHomeomorph.univBall (e x) r
  have hBt : B.target = Metric.ball (e x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hmem : ∀ w, B w ∈ e.target := fun w =>
    hball (hBt ▸ B.map_source (by simp [B, OpenPartialHomeomorph.univBall_source]))
  have hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ fun w => e.symm (B w) :=
    contMDiffOn_chart_symm.comp_contMDiff OpenPartialHomeomorph.contDiff_univBall.contMDiff hmem
  have hG : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      (b - a) * F (a + (b - a) * q.2, e.symm (B q.1)) := by
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓘(ℝ).prod (𝓡 n)) ∞
        fun q : EuclideanSpace ℝ (Fin n) × ℝ => (a + (b - a) * q.2, e.symm (B q.1)) :=
      (contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff.prodMk
        (hψ.comp contDiff_fst.contMDiff)
    exact contDiff_const.mul (hF.comp h1).contDiff
  have hI := contDiff_integral_zero_one hG
  have heq : ∀ w, ∫ s in (0 : ℝ)..1, (b - a) * F (a + (b - a) * s, e.symm (B w)) =
      ∫ s in a..b, F (s, e.symm (B w)) := fun w => by
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul (f := fun s => F (s, e.symm (B w)))]
    simp
  have hB : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y => B.symm (e y)) x := by
    refine (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).comp x ?_
    exact (contMDiffOn_chart (I := 𝓡 n) (x := x)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ x))
  refine (hI.contMDiff.contMDiffAt.comp x hB).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x),
    (e.continuousAt (mem_chart_source _ x)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))] with y hy hy'
  simp only [Function.comp_apply, heq]
  rw [B.right_inv (hBt ▸ hy'), e.left_inv hy]

end Canon
