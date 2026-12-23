/-
The product metric on a part of a bifold.
-/
import Canon.Lemmas.WebFoams.Stack.ChartMetric
import Canon.Lemmas.WebFoams.Stack.Product

/-!
# Product metrics on parts of a bifold

Over the times over which a bifold has product charts it has the product metric.

## Main results

* `WebFoams.IsProductPart.exists_isMetricOn`: the metric.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.WebProductCylinder

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {S : Set M}
  {A₃ : BifoldAtlas 3 I M S} {T : Set ℝ}

/-- **The product metric** over the times over which the bifold is a product. -/
theorem IsProductPart.exists_isMetricOn {k : A₃.Index → A.Index} (h : IsProductPart A A₃ T k)
    (hT : IsOpen T) (g₃ : BifoldMetric A₃) :
    ∃ G : A.Index → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ, IsMetricOn A (T ×ˢ univ) G ∧
      ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, G (k i) (timeCons t x) = productGram (g₃.gram i x) := by
  rcases isEmpty_or_nonempty A₃.Index with hA | hA
  · have hM : ∀ p : ℝ × M, False := fun p => hA.false (A₃.exists_chart p.2).choose
    exact ⟨0, ⟨fun _ _ _ => contDiffOn_const, fun i x _ _ => (hM (A.chart i x)).elim,
      fun i _ _ _ _ r _ _ => (hM (A.chart i r)).elim⟩, isEmptyElim⟩
  have hc : ∀ j ∈ range k, ∃ i, k i = j := fun j hj => hj
  choose! c hc using hc
  let G : A.Index → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ := fun j z =>
    (metric g₃).gram (none, c j) z
  have hd : ∀ j ∈ range k, A.domain j ⊆ (atlas A₃).domain (none, c j) := fun j hj z hz => by
    rw [← hc j hj, h.domain_eq] at hz
    exact ⟨trivial, hz.2⟩
  have hl : ∀ i ∈ range k, ∀ j ∈ range k, ∀ V ψ, A.IsLift i j V ψ →
      (atlas A₃).IsLift (none, c i) (none, c j) V ψ := fun i hi j hj V ψ hψ => by
    rw [← hc i hi, ← hc j hj] at hψ
    exact h.isLift hψ
  have hJ : ∀ p ∈ T ×ˢ (univ : Set M), ∃ j ∈ range k, ∃ z ∈ A.domain j, A.chart j z = p :=
    fun p hp => by
      obtain ⟨i, z, hz, e, -⟩ := h.exists_chart hp.1
      exact ⟨k i, mem_range_self i, z, hz, e⟩
  obtain ⟨G', hG', he⟩ := WebFoams.exists_isMetricOn (G := G) (hT.prod isOpen_univ) hJ
    (fun j hj μ ν => ((metric g₃).contDiffOn_gram _ μ ν).mono fun z hz => hd j hj hz.1)
    (fun j hj z hz _ => (metric g₃).posDef_gram _ z (hd j hj hz))
    (fun i hi j hj V ψ hψ r hr _ => (metric g₃).gram_lift _ _ V ψ (hl i hi j hj V ψ hψ) r hr)
  refine ⟨G', hG', fun i t ht x hx => ?_⟩
  have hz : timeCons t x ∈ A.domain (k i) := h.domain_eq i ▸ ⟨ht, hx⟩
  rw [he _ (mem_range_self i) _ hz (by rw [h.chart_eq i ht hx]; exact ⟨ht, trivial⟩)]
  have h1 : A.IsLift (k i) (k (c (k i))) (A.domain (k i)) id := by
    rw [hc _ (mem_range_self i)]
    exact isLift_id _
  have h2 := (metric g₃).gram_lift _ _ _ _ (h.isLift h1) _ hz
  rw [jacobian_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2

end WebFoams

end
