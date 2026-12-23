/-
The slopes of two branches of a shadow which are graphs, at a crossing.
-/
import Canon.Lemmas.Skein.Fibred.GraphCorners

/-!
# The slopes at a crossing of two graphs

At a double point of the shadows of a core system with regular shadows let the two branches be,
in the base chart of a fibre chart, the graphs `y = f₁ x` and `y = f₂ x` of two functions.

* `Skein.Fibred.IsRegularOver.deriv_ne_of_graphs`: the two graphs have different slopes at the
  double point, because the velocities of the two branches are linearly independent and each is
  tangent to its graph.  So the difference of the slopes is an admissible sign in
  `Skein.Fibred.IsShadowDiagram.mark_eq_of_graphs_of_lt`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ}

/-- **Two graphs which cross transversally have different slopes.**  At a double point of a core
system with regular shadows let the two branches, read in the base chart of a fibre chart, run
near the double point along the graphs of two functions `f₁` and `f₂` over the first coordinate,
differentiable at the first coordinate of the double point.  Then the derivatives of `f₁` and
`f₂` there are different: otherwise the velocities of the two branches, each tangent to its
graph, would be parallel. -/
theorem IsRegularOver.deriv_ne_of_graphs (hp : IsFibred o p) {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ) (hψ : IsFibreChart o p e ψ)
    {i j : Fin n} {s t : ℝ} (hij : p (c i s) = p (c j t)) (hs : p (c i s) ∈ e.source)
    (hne : ¬ (i = j ∧ ∃ k : ℤ, t = s + k)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (e (p (c i s)) 0))
    (hf₂ : DifferentiableAt ℝ f₂ (e (p (c i s)) 0))
    (h₁ : ∀ᶠ r in 𝓝 s, e (p (c i r)) 1 = f₁ (e (p (c i r)) 0))
    (h₂ : ∀ᶠ r in 𝓝 t, e (p (c j r)) 1 = f₂ (e (p (c j r)) 0)) :
    deriv f₁ (e (p (c i s)) 0) ≠ deriv f₂ (e (p (c i s)) 0) := by
  have hs' : p (c j t) ∈ e.source := hij ▸ hs
  have hd₁ : DifferentiableAt ℝ (fun r => e (p (c i r))) s :=
    (hψ.eventually_contDiffAt_comp_core hp hc hs).self_of_nhds.differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (fun r => e (p (c j r))) t :=
    (hψ.eventually_contDiffAt_comp_core hp hc hs').self_of_nhds.differentiableAt (by simp)
  have e₁ := deriv_apply_one_eq_of_graph hd₁ hf₁ h₁
  have e₂ := deriv_apply_one_eq_of_graph hd₂ (f := f₂) (by
    show DifferentiableAt ℝ f₂ (e (p (c j t)) 0)
    rw [← hij]
    exact hf₂) h₂
  have hdet := planeDet_ne_zero_of_linearIndependent
    (hreg.2.1 e ψ hψ i j s t (mem_univ _) hs hij hne)
  intro h0
  apply hdet
  have e₂' : deriv (fun r => e (p (c j r))) t 1 =
      deriv f₂ (e (p (c i s)) 0) * deriv (fun r => e (p (c j r))) t 0 := by
    rw [e₂, ← hij]
  simp only at e₁
  rw [planeDet, e₁, e₂', h0]
  ring

end Skein.Fibred
