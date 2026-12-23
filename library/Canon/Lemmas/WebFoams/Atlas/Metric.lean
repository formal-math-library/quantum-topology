/-
Metrics of bifolds over part of the space beneath.
-/
import Canon.InstantonFloer.Webs.Bifold

/-!
# Metrics over part of a bifold

A metric of a bifold over an open set is given by Gram matrices on the parts of the charts over it.

## Main definitions

* `WebFoams.IsMetricOn`: metrics over an open set.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {U V : Set M}
  {G : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ}

/-- A metric of a bifold over the open set `U`: Gram matrices on the parts of the charts over it. -/
def IsMetricOn (A : BifoldAtlas n I M S) (U : Set M)
    (G : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i μ ν, ContDiffOn ℝ ∞ (fun x => G i x μ ν) (A.domain i ∩ A.chart i ⁻¹' U)) ∧
    (∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ U → (G i x).PosDef) ∧
      ∀ i j V ψ, A.IsLift i j V ψ → ∀ r ∈ V, A.chart i r ∈ U →
        (jacobian ψ r)ᵀ * G j (ψ r) * jacobian ψ r = G i r

/-- A metric over an open set is one over each smaller set. -/
theorem IsMetricOn.mono (h : IsMetricOn A V G) (hU : U ⊆ V) : IsMetricOn A U G :=
  ⟨fun i μ ν => (h.1 i μ ν).mono fun _ hx => ⟨hx.1, hU hx.2⟩,
    fun i x hx hp => h.2.1 i x hx (hU hp),
    fun i j W ψ hψ r hr hp => h.2.2 i j W ψ hψ r hr (hU hp)⟩

end WebFoams
