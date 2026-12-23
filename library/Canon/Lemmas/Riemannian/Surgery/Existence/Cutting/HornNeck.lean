/-
Necks deep in horns.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitOrientation
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Splitting
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.NeckSide
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ProjectiveCore
import Canon.Lemmas.Riemannian.Surgery.Necks.PointedNecks
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cells

/-!
# Necks deep in horns

Let points `x i` lie between connected sets leading to curvature at most `a i` and at least `b i`,
with `a i ≪ Q i ≪ b i`, and let the manifolds rescaled by `Q i` converge to the slice of a kappa
solution.  Then the slice is a round cylinder, so the points are centres of necks of every quality.

* `Riemannian.Surgery.exists_eventually_isNeck_of_limit`: the statement, for solutions with
  cylinder rigidity.

Route: the slice is not compact, as a compact region of it would map to a region bounded by no
sphere; it is not of positive curvature, as its compact sets would lie in cells; and it is not an
antipodal quotient of the cylinder, as the core of one is bounded by a sphere of necks.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open KappaSolutions

universe u w

/-- **Necks deep in horns.** For small `ε`: at points between low and high curvature, where the
rescaled manifolds converge to the slice of a kappa solution, eventually the points are centres of
necks of every quality. -/
theorem exists_eventually_isNeck_of_limit :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type} [MetricSpace H] [ConnectedSpace H] [ProperSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H] [MeasurableSpace H] [BorelSpace H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C κ : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) → (∀ i, Manifold.IsOrientableB (𝓡 3) (M i)) →
      HasCylinderRigidity κ → IsKappaSolution κ h →
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨(h 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x (h 0) p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      ∀ δ > 0, ∀ᶠ i in l, IsNeckCentre (g i) δ (x i) := by
  obtain ⟨ε₁, hε₁, hreg⟩ := exists_false_of_limit_region.{u, 0, w}
  obtain ⟨ε₂, hε₂, hcells⟩ := exists_false_of_limit_cells.{u, 0, w}
  obtain ⟨ε₃, hε₃, hat⟩ := exists_eventually_neck_at.{u, 0, w}
  obtain ⟨ε₄, hε₄, hncpt⟩ := exists_noncompactSpace_of_limit.{u, 0, w}
  refine ⟨min (min ε₁ ε₄) (min ε₂ ε₃), by positivity, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ _ _ g h Q a b x p F ε C κ hε hC hQ hor hrig hκ hd hF hdata
    ha hb δ hδ
  simp only [le_min_iff] at hε
  obtain ⟨⟨hεε₁, hεε₄⟩, hεε₂, hεε₃⟩ := hε
  have hpos : ∀ y, 0 < scal (h 0) y := hκ.scal_pos_everywhere le_rfl
  obtain ⟨_, _, hneck⟩ := hat hεε₃ hC hQ hF hdata ha hb hpos
  obtain ⟨_, _, _, _, hφ₀, -⟩ := hneck.exists
  have hε0 : 0 < ε := hφ₀.quality_pos
  have hnc : NoncompactSpace H := hncpt hεε₄ hC hQ hF hdata ha hb hpos
  have hP : ¬ HasPositiveSectionalCurvature (h 0) := fun hP =>
    hcells hεε₂ hC hQ hF hdata ha hb hpos fun K hK => by
      obtain ⟨ψ, hψ, -, hKψ⟩ := exists_openCell_of_isCompact (h 0) hd
        (fun e he y hy u v huv => hP.sectionalCurvature_pos he hy u v huv) hK
      exact ⟨ψ, hψ, hKψ⟩
  obtain ⟨R, ρ, hρ, hsurj, hinj | ⟨c, hc, hfib⟩⟩ := hrig H h hκ (hF.isOrientableB hor) hP
  · obtain ⟨y, hy, hyp⟩ := hsurj.ge (mem_univ p)
    filter_upwards [hρ.eventually_exists_isNeck hF hinj hy hyp hδ]
      with i ⟨Q', φ, hφ, hx⟩
    exact ⟨Q i * Q', φ, hφ.of_scaleMetric (hQ i), hx⟩
  · obtain ⟨ρ', hρ', hinj', D, hD, hDc, hDi, hfr⟩ :=
      hρ.exists_injOn_shell_of_antipodal hc hfib ε⁻¹
    refine (hreg hεε₁ hC hQ hF hdata ha hb hpos hD hDc ?_).elim
    filter_upwards [hρ'.eventually_isNeck_comp hF hinj' hε0] with i hi
    refine ⟨D, subset_rfl, hD, hDc, hDi, _, _, hi.of_scaleMetric (hQ i), ?_⟩
    rw [← image_image (F i) ρ']
    exact image_mono hfr

end Riemannian.Surgery

end
