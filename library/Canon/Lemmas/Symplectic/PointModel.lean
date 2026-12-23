/-
Floer's equation over the point.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Symplectic.FloerModels
import Canon.Lemmas.Symplectic.GradedPoints

/-!
# The point

Over the point in dimension zero every strip is cut out with index zero, so none is rigid, and the
complex structure is regular.

## Main results

* `EmbeddedKahler.Models.isCutOutWithIndex_point`, `EmbeddedKahler.Models.index_point`
* `EmbeddedKahler.Models.isRegularPath_point`
* `EmbeddedKahler.Models.isRegularPath_of_disjoint`: an admissible path is regular for submanifolds
  that do not meet.
-/

noncomputable section

namespace EmbeddedKahler.Models

open Set HeegaardFloer Manifold
open scoped ContDiff InnerProductSpace

/-- The point is a Kähler submanifold. -/
theorem isKahlerEmbedding_point : IsKahlerEmbedding (d := 0) pointEmb :=
  ⟨isSmoothEmbedding_pointEmb, by simp [range_pointEmb], fun p v => by
    rw [Subsingleton.elim (α := Point) v 0, smul_zero]
    exact ((differentialAt pointEmb p).map_zero).trans
      (((congrArg (Complex.I • ·) (differentialAt pointEmb p).map_zero)).trans (smul_zero _)).symm⟩

/-- Its complex structure is admissible. -/
theorem isFloerPath_point : IsFloerPath (d := 0) pointEmb (complexStructurePath Point) :=
  ⟨PlaneModel.isAlmostComplexPath_smul_I 0, fun _ _ p v _ =>
    ⟨congrArg₂ (inducedForm (d := 0) pointEmb p) (Subsingleton.elim (α := Point) _ _)
      (Subsingleton.elim (α := Point) _ _),
      fun hv => absurd (Subsingleton.elim (α := Point) v 0) hv⟩,
    ⟨∅, isCompact_empty, fun _ _ p _ => isKahlerEmbedding_point.2.2 p⟩, isKahlerEmbedding_point⟩

/-- A strip over the point is cut out with no index but zero. -/
theorem index_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) {Tα Tβ : Set Point}
    {x y : Point} (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, Point))
    {n : ℕ} (h : IsCutOutWithIndex J φ u n) : n = 0 := by
  obtain ⟨r, b, -, -, -, hm, hn, hb⟩ := h
  rw [Subsingleton.elim (r.operator J) PointOrientation.nullOperator] at hb
  have := PointOrientation.m_eq_n hb
  omega

/-- No strip over the point is rigid. -/
theorem rigidStrips_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) (Tα Tβ : Set Point)
    (x y : Point) : rigidStrips J Tα Tβ x y = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨φ, _, _, _, h⟩ => one_ne_zero (index_point J φ _ h)

/-- A strip over the point is cut out with index zero. -/
theorem isCutOutWithIndex_point (J : EndomorphismPath 𝓘(ℝ, Point) Point) {Tα Tβ : Set Point}
    {x y : Point} (hα : x ∈ Tα) (hβ : x ∈ Tβ) (φ : WhitneyClass Tα Tβ x y)
    (u : C(Metric.closedBall (0 : ℂ) 1, Point)) : IsCutOutWithIndex J φ u 0 :=
  ⟨pointRep, PointOrientation.emptyBorder, isOver_pointRep hα hβ φ,
    fun _ _ => Subsingleton.elim _ _,
    isLinearization_pointRep J, rfl, rfl,
    (operator_pointRep J).symm ▸ PointOrientation.isFraming_empty⟩

/-- An admissible path is regular for submanifolds that do not meet. -/
theorem isRegularPath_of_disjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {ι : M → E} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsFloerPath ι J) {L₀ L₁ : Set E}
    (h : L₀ ∩ L₁ = ∅) : IsRegularPath ι J L₀ L₁ := by
  refine ⟨hJ, ?_, ?_⟩ <;> simp [h]

/-- The complex structure of the point is regular. -/
theorem isRegularPath_point :
    IsRegularPath (d := 0) pointEmb (complexStructurePath Point) {0} ((fun y => y) '' {0}) := by
  refine ⟨isFloerPath_point, fun y hy => ?_, fun x _ y _ φ u _ => ⟨0, ?_⟩⟩
  · simp only [image_id', inter_self] at hy
    obtain rfl : y = 0 := hy
    simp [tangent_singleton_zero]
  · exact isCutOutWithIndex_point _ (by simp [pointEmb]) (by simp [pointEmb]) φ u

end EmbeddedKahler.Models

end
