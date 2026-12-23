/-
Vector fields with constant coordinates in a chart.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Vector fields with constant coordinates in a chart

The fields `ChernWeil.chartField I x₀ v` are smooth on the domain of the chart at `x₀`, and they
commute with each other there.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The vector field on a chart domain with the constant coordinates `v` in the chart. -/
def chartField (x₀ : M) (v : E) (q : M) : TangentSpace I q :=
  tangentCoordChange I x₀ q q v

/-- The differential of the chart takes the fields to constant vectors. -/
theorem mfderiv_extChartAt_chartField {x₀ q : M} (hq : q ∈ (extChartAt I x₀).source) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) q (chartField I x₀ v q) = v := by
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa using hq)]
  exact (tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source (I := I) q⟩, hq⟩).trans
    (tangentCoordChange_self hq)

/-- The derivative along a field of a function that is given in the chart. -/
theorem mvfderiv_comp_extChartAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {x₀ q : M}
    (hq : q ∈ (extChartAt I x₀).source) {g : E → G}
    (hg : DifferentiableAt ℝ g (extChartAt I x₀ q)) (v : E) :
    mvfderiv I (fun z => g (extChartAt I x₀ z)) q (chartField I x₀ v q) =
      fderiv ℝ g (extChartAt I x₀ q) v := by
  have h := hg.hasFDerivAt.hasMFDerivAt.comp q
    (mdifferentiableAt_extChartAt (I := I) (by simpa using hq)).hasMFDerivAt
  refine (congrArg (fun L => L (chartField I x₀ v q)) h.mfderiv).trans ?_
  change fderiv ℝ g (extChartAt I x₀ q)
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) q (chartField I x₀ v q)) = _
  rw [mfderiv_extChartAt_chartField hq]

/-- A constant vector field on a vector space. -/
def constantField (v y : E) : TangentSpace 𝓘(ℝ, E) y := v

/-- A constant vector field is smooth. -/
theorem contMDiff_constantField (v : E) : CMDiff ∞ (T% (constantField v)) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

/-- On the chart domain the field is the pullback of a constant field. -/
theorem mpullback_constantField {x₀ q : M} (hq : q ∈ (extChartAt I x₀).source) (v : E) :
    VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (constantField v) q =
      chartField I x₀ v q := by
  have hs := mem_extChartAt_source (I := I) q
  rw [VectorField.mpullback_apply]
  have h : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) q = tangentCoordChange I q x₀ q :=
    Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa using hq)
  have h2 : (tangentCoordChange I q x₀ q).inverse = tangentCoordChange I x₀ q q := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext w
      exact (tangentCoordChange_comp ⟨⟨hq, hs⟩, hq⟩).trans (tangentCoordChange_self hq)
    · ext w
      exact (tangentCoordChange_comp ⟨⟨hs, hq⟩, hs⟩).trans (tangentCoordChange_self hs)
  rw [h]
  exact congrArg (fun L : E →L[ℝ] E => L v) h2

/-- The field is smooth on the chart domain. -/
theorem contMDiffOn_chartField [CompleteSpace E] (x₀ : M) (v : E) :
    CMDiff[(extChartAt I x₀).source] ∞ (T% (chartField I x₀ v)) := by
  intro q hq
  have h := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞)
    (contMDiff_constantField v (extChartAt I x₀ q))
    (contMDiffAt_extChartAt' (by simpa using hq)) (isInvertible_mfderiv_extChartAt hq)
    (by simp)
  refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hq] with y hy
  rw [mpullback_constantField hy]

/-- The fields of one chart commute. -/
theorem mlieBracket_chartField [CompleteSpace E] {x₀ q : M} (hq : q ∈ (extChartAt I x₀).source)
    (v w : E) : VectorField.mlieBracket I (chartField I x₀ v) (chartField I x₀ w) q = 0 := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have h1 : ∀ v : E, chartField I x₀ v =ᶠ[𝓝 q]
      VectorField.mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (constantField v) := fun v => by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hq] with y hy
    rw [mpullback_constantField hy]
  have hm : ∀ v : E, MDiffAt (T% (constantField v)) (extChartAt I x₀ q) := fun v =>
    (contMDiff_constantField v _).mdifferentiableAt (by simp)
  rw [(h1 v).mlieBracket_vectorField_eq (h1 w),
    ← VectorField.mpullback_mlieBracket (hm v) (hm w) (contMDiffAt_extChartAt' (by simpa using hq))
      h2]
  have h3 : VectorField.mlieBracket 𝓘(ℝ, E) (constantField v) (constantField w) = 0 := by
    have h4 : VectorField.lieBracketWithin ℝ (fun _ : E => v) (fun _ => w) univ = 0 := by
      rw [VectorField.lieBracketWithin_univ]
      funext y
      simp [VectorField.lieBracket]
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact h4
  rw [h3, VectorField.mpullback_zero]
  rfl

end ChernWeil
