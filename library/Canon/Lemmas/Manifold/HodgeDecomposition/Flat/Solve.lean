/-
The equation of the Hodge–de Rham operator with values in a flat metric bundle.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Map
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Complex

/-!
# Solving with values in a flat metric bundle

If `d + δ` has no kernel, it and its square are bijective on smooth families of tuples, the
square keeps the degree, and solutions depend smoothly on a parameter.

## Main results

* `Manifold.existsUnique_flatOperator_sq`: the square is bijective.
* `Manifold.flatDegree_solution`: solutions keep the degree.
* `Manifold.contDiffOn_reading_solution`: solutions of a smooth family are smooth.
-/

open Module Set Filter MeasureTheory DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n d : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M} {K : FlatFrames d M}
  (hker : ∀ p : (flatCharts g o K).sections, flatOperator g o K p = 0 → p = 0)

include hker

omit [CompactSpace M] in
/-- The operator is injective. -/
theorem flatOperator_injective : Function.Injective (flatOperator g o K) :=
  (injective_iff_map_eq_zero _).2 hker

/-- The operator is surjective. -/
theorem flatOperator_surjective : Function.Surjective (flatOperator g o K) := fun p => by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  obtain ⟨R, -, hTR, -, -⟩ := (isDirac_flatOperator g o K).exists_linearMap_contDiffOn_read (P := ℝ)
  exact ⟨R p, hTR p fun z hz => by rw [hker z hz]; exact inner_zero_right _⟩

/-- **The square of the operator is bijective.** -/
theorem existsUnique_flatOperator_sq (p : (flatCharts g o K).sections) :
    ∃! u, flatOperator g o K (flatOperator g o K u) = p := by
  have hi := flatOperator_injective hker
  obtain ⟨v, hv⟩ := flatOperator_surjective hker p
  obtain ⟨u, hu⟩ := flatOperator_surjective hker v
  exact ⟨u, (congrArg _ hu).trans hv, fun w hw => hi (hi (hw.trans ((congrArg _ hu).trans hv).symm))⟩

omit [CompactSpace M] in
/-- A solution for a right-hand side of one degree has that degree. -/
theorem flatDegree_solution {k : ℕ} {p u : (flatCharts g o K).sections}
    (hp : flatDegree g o K k p = p) (hu : flatOperator g o K (flatOperator g o K u) = p) :
    flatDegree g o K k u = u :=
  flatOperator_injective hker (flatOperator_injective hker
    (by rw [flatOperator_sq_flatDegree, hu, hp]))

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- **Solutions of a smooth family depend smoothly on the parameter.** -/
theorem contDiffOn_reading_solution {V : Set Q} (hV : IsOpen V)
    {σ u : Q → (flatCharts g o K).sections} (hu : ∀ q ∈ V, flatOperator g o K (u q) = σ q)
    (hσ : ∀ c : chartIndex (𝓡 n) (Refined (EuclideanSpace ℝ (Fin n)) M K.nhds), ContDiffOn ℝ ∞
      (fun z : Q × EuclideanSpace ℝ (Fin n) => (flatCharts g o K).reading c.1 (σ z.1).1 z.2)
      (V ×ˢ (extChartAt (𝓡 n) c.1).target))
    (c : chartIndex (𝓡 n) (Refined (EuclideanSpace ℝ (Fin n)) M K.nhds)) :
    ContDiffOn ℝ ∞
      (fun z : Q × EuclideanSpace ℝ (Fin n) => (flatCharts g o K).reading c.1 (u z.1).1 z.2)
      (V ×ˢ (extChartAt (𝓡 n) c.1).target) := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  obtain ⟨R, -, hTR, -, hRσ⟩ :=
    (isDirac_flatOperator g o K).exists_linearMap_contDiffOn_read (P := Q)
  refine ContDiffOn.congr (hRσ hV (σ := σ) hσ c) fun z hz => ?_
  have h : u z.1 = R (σ z.1) := flatOperator_injective hker <| (hu _ hz.1).trans
    (hTR _ fun w hw => by rw [hker w hw]; exact inner_zero_right _).symm
  rw [h]
  rfl

end Manifold

end
