/-
Limits at horns have flat directions.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.NeckSide
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cells
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Sectional

/-!
# Limits at horns have flat directions

A limit at points of horns is not compact and is not exhausted by cells, so its sectional curvature
is not positive everywhere.  If it is the last slice of a flow of nonnegative sectional curvature,
the strong minimum principle gives null vectors of the Ricci tensor at every point, at every time
of the flow.  So no region of positive Ricci curvature, such as the tip of a surgery cap, lies
within bounded distance of a horn in the space-time of the flow.

* `Riemannian.Surgery.exists_ricciTensor_null_of_limit`: the statement.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open KappaSolutions

universe u v w

/-- **Flat directions at horns.** For small `ε`: at points between low and high curvature, where
the rescaled manifolds converge to the last slice of a flow of nonnegative sectional curvature,
complete and of positive scalar curvature at the last time, the Ricci tensor of the flow has a
null vector at every point at every time. -/
theorem exists_ricciTensor_null_of_limit :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type v} [MetricSpace H] [ConnectedSpace H] [ProperSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C τ : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) → 0 < τ → IsRicciFlowOn h (Icc (-τ) 0) →
      (∀ t ∈ Icc (-τ) 0, HasNonnegSectionalCurvature (h t)) →
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) →
      (∀ y, 0 < scal (h 0) y) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x (h 0) p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      ∀ t ∈ Icc (-τ) 0, ∀ y, ∃ w : TangentSpace (𝓡 3) y, w ≠ 0 ∧ ricciTensor (h t) y w w = 0 := by
  obtain ⟨ε₁, hε₁, hcells⟩ := exists_false_of_limit_cells.{u, v, w}
  obtain ⟨ε₂, hε₂, hncpt⟩ := exists_noncompactSpace_of_limit.{u, v, w}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ g h Q a b x p F ε C τ hε hC hQ hτ hflow hnn hd hpos hF hdata
    ha hb t ht y
  simp only [le_min_iff] at hε
  have : NoncompactSpace H := hncpt hε.2 hC hQ hF hdata ha hb hpos
  obtain ⟨z, u₁, u₂, hu, hzero⟩ : ∃ (z : H) (u₁ u₂ : Space 3), LinearIndependent ℝ ![u₁, u₂] ∧
      sectionalCurvature (Global.chartG (h 0) z) (Global.chartPt z) u₁ u₂ ≤ 0 := by
    by_contra! hP
    refine hcells hε.1 hC hQ hF hdata ha hb hpos fun K hK => ?_
    obtain ⟨ψ, hψ, -, hKψ⟩ := exists_openCell_of_isCompact (h 0) hd
      (fun e he y hy u v huv =>
        HasPositiveSectionalCurvature.sectionalCurvature_pos hP he hy u v huv) hK
    exact ⟨ψ, hψ, hKψ⟩
  exact hflow.exists_ricciTensor_null_of_sectional hnn (right_mem_Icc.2 (by linarith))
    (left_mem_Icc.2 (by linarith)) (by linarith) hu hzero ht ht.2 y

end Riemannian.Surgery

end
