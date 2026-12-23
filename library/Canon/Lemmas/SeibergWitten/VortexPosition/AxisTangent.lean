/-
Tangent vectors of holomorphic curves in coordinates along them.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.NormalFunction

/-!
# Tangent vectors in coordinates along a curve

We compare coordinates along a holomorphic curve with coordinates in which the curve is a graph.

## Main result

* `SeibergWitten.MovingPath.IsAxisChart.exists_eq_of_graph`: tangent vectors of the graph.
-/

open EmbeddedContact Metric Set SeibergWitten.LargeField
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {X : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}

/-- Tangent vectors of a graph are tangent in coordinates along it. -/
theorem _root_.SeibergWitten.MovingPath.IsAxisChart.exists_eq_of_graph {K : ℝ} {Z : Set (ℝ × Y)}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : MovingPath.IsAxisChart he v K Z Ψ J)
    {W : Set (ℂ × ℂ)} {Q : ℂ × ℂ → ℝ × Y} {S : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hQ : IsBox X W Q S)
    (hW : IsOpen W) {f : ℂ → ℂ} {x : ℂ} (hx : (x, f x) ∈ W) (hΨ : Ψ 0 = Q (x, f x))
    (hf : DifferentiableAt ℝ f x) (hfZ : ∀ᶠ y in 𝓝 x, Q (y, f y) ∈ Z) (c : ℂ) :
    ∃ a, boxQuaternion he Ψ 0 (a, 0) = boxQuaternion he Q (x, f x) (c, fderiv ℝ f x c) := by
  have hQ' : IsBox (fun _ => .id ℝ _) W Q fun _ => .id ℝ _ :=
    ⟨hQ.contMDiffOn, hQ.injOn, hQ.injective_boxDeriv, contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨Θ, h1, h2⟩ := hQ'.exists_change hW h.isBox isOpen_ball hx (mem_ball_self two_pos) hΨ.symm
  have h3 : HasFDerivAt (fun y => (y, f y)) ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ f x)) x :=
    (hasFDerivAt_id x).prodMk hf.hasFDerivAt
  have h4 := h2.self_of_nhds
  have h5 := ((h4.1.differentiableAt (by simp)).hasFDerivAt.comp x h3).snd
  have h6 : (fun y => (Θ (y, f y)).2) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h3.continuousAt.eventually h2, hfZ] with y hy hyZ
    exact (h.mem_iff _ hy.2.1).1 (hy.2.2.1 ▸ hyZ)
  have h7 : (fderiv ℝ Θ (x, f x) (c, fderiv ℝ f x c)).2 = 0 :=
    DFunLike.congr_fun (h5.unique ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h6)) c
  refine ⟨(fderiv ℝ Θ (x, f x) (c, fderiv ℝ f x c)).1, ?_⟩
  refine (boxQuaternion_eq_of_boxDeriv_eq (by rw [← h1, h4.2.2.1]) ?_).symm
  rw [h4.2.2.2.1, h1, ← h7]
  rfl

end SeibergWitten.VortexPosition
