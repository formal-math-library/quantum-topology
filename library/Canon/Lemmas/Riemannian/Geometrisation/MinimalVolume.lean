/-
Hyperbolisation by metrics of least volume among those of scalar curvature at least -6.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Minimal volume for scalar curvature at least `-6`

A closed manifold carries metrics with `R ≥ -6`.  Suppose that from every such metric one gets,
at every level `k`, another one of a given kind whose volume is hardly larger, and that a sequence
of metrics of those kinds with volumes at most `V + 2/(k+1)` either yields a hyperbolic metric or
a metric with `R ≥ -6` of volume less than `V`.  Then there is a complete hyperbolic metric: take
for `V` the infimum of the volumes.

This replaces the well-ordering of hyperbolic volumes in the exclusion of compressible cusps: the
long-time flow gives the metrics, the replacement of cusps by solid tubes the smaller volume.

## Main results

* `Geometrisation.exists_neg_six_le_scal`: metrics with `R ≥ -6` exist.
* `Geometrisation.exists_hasConstantCurvature_of_minimal_volume`: the criterion.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed manifold has a metric with `R ≥ -6`. -/
theorem exists_neg_six_le_scal :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x), ∀ x, -6 ≤ Riemannian.Global.scal g x := by
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := EuclideanSpace ℝ (Fin 3))
  obtain ⟨b, hb⟩ :=
    (isCompact_range (Riemannian.Global.contMDiff_scal g).continuous).bddBelow
  have hc : (0 : ℝ) < |b| / 6 + 1 := by positivity
  refine ⟨Riemannian.scaleMetric g (|b| / 6 + 1), fun x => ?_⟩
  rw [Riemannian.Global.scal_scaleMetric hc, inv_mul_eq_div, le_div_iff₀ hc]
  linarith [hb (mem_range_self x), neg_abs_le b]

/-- **Hyperbolisation by minimal volume.** -/
theorem exists_hasConstantCurvature_of_minimal_volume [MeasurableSpace M] [BorelSpace M]
    (G : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) → Prop)
    (hsupply : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g, (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧ G k g)
    (halt : ∀ (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (V : ℝ),
      (∀ k x, -6 ≤ Riemannian.Global.scal (g k) x) → (∀ k, G k (g k)) →
      (∀ k, (Riemannian.volumeMeasure (g k)).real univ ≤ V + 2 / (k + 1)) →
      (∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), Riemannian.HasConstantCurvature g' (-1)) ∨
      ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g' x) ∧
          (Riemannian.volumeMeasure g').real univ < V) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  set S : Set ℝ := {v | ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
      (Riemannian.volumeMeasure g).real univ = v} with hS
  have hne : S.Nonempty := let ⟨g, hg⟩ := exists_neg_six_le_scal (M := M); ⟨_, g, hg, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨g, -, rfl⟩; exact measureReal_nonneg⟩
  have hex : ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤ sInf S + 2 / (k + 1) ∧ G k g := by
    intro k
    obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) (Nat.one_div_pos_of_nat (n := k)))
    obtain ⟨g, hg, hvol, hG⟩ := hsupply g₀ hg₀ k
    refine ⟨g, hg, ?_, hG⟩
    rw [show (2 : ℝ) / (k + 1) = 1 / (k + 1) + 1 / (k + 1) by ring]
    linarith
  choose g hg hvol hG using hex
  rcases halt g (sInf S) hg hG hvol with ⟨g', hg'⟩ | ⟨g', hg', hlt⟩
  · exact ⟨g', Riemannian.IsComplete.of_compactSpace g', hg'⟩
  · exact absurd (csInf_le hbdd ⟨g', hg', rfl⟩) (not_le.2 hlt)

end Geometrisation
