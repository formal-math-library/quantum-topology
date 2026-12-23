/-
Boundary values of constant families with a component along the time.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Polar
import Canon.Lemmas.Published5.PropagatorFamily.FaceValue
import Canon.Lemmas.Published5.PropagatorFamily.TimeComponent

/-!
# Boundary values and components along the time

For a smooth one-form `μ` on all pairs of points, the sum of a constant family and `dt ∧ μ` extends
to the boundary, where `dt ∧ μ` is added to the boundary value.

## Main results

* `Published5.extendsAs_interpolation_self`: the boundary value of the sum.
-/

open Set Filter Manifold Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {e : E → M}
  {Q : P → M × M} {dom O : Set P} {depth : Fin k → P →L[ℝ] ℝ}

variable [IsManifold (𝓡 3) ∞ M]
  {μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The pull-back of a smooth form by a polar map is smooth up to the boundary. -/
theorem contDiffOn_pullback_polarMap (hQ : IsPolarMap e Q dom depth O) {n : ℕ}
    {β : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin n]→L[ℝ] ℝ}
    (hβ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) β) :
    ContDiffOn ℝ ∞ (fun x => (show P [⋀^Fin n]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q β x)) dom := fun x hx => by
  have h1 := (hβ.isSmoothFormOn univ).pullback hQ.isOpen hQ.smooth (fun y _ => mem_univ _) x
    ((hQ.mem_iff x).1 hx).1
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
  set G : P → P [⋀^Fin n]→L[ℝ] ℝ := fun y => pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q β y
  rw [show formInChartB 𝓘(ℝ, P) x G = G from formInChart_modelSpace 𝓘(ℝ, P) (V := ℝ) (k := n) x G,
    show extChartAt 𝓘(ℝ, P) x x = x by simp [chartAt_self_eq]] at h1
  exact h1.contDiffWithinAt

/-- The boundary value of a constant family with a component along the time. -/
theorem extendsAs_interpolation_self {G : P → E} (h : HasBoundaryValue η Q dom depth G)
    (hQ : IsPolarMap e Q dom depth O) (hμ : IsSmoothForm ((𝓡 3).prod (𝓡 3)) μ) :
    ExtendsAs (interpolation η η μ) Q dom depth fun q => constantDirectionValue G q +
      parameterWedge (show P [⋀^Fin 1]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q μ q.2) := by
  obtain ⟨F, hF, hin, hf⟩ := h
  refine ⟨fun q => interpolate q.1 (F q.2) (F q.2) (show P [⋀^Fin 1]→L[ℝ] ℝ from
    pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q μ q.2), ?_, fun q hq hpos => ?_, ?_⟩
  · have hm : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ dom) dom := fun q hq => hq.2
    exact contDiffOn_interpolate contDiff_fst.contDiffOn
      (hF.comp contDiff_snd.contDiffOn hm) (hF.comp contDiff_snd.contDiffOn hm)
      ((contDiffOn_pullback_polarMap hQ hμ).comp contDiff_snd.contDiffOn hm)
  · refine Eq.trans ?_ (interpolation_pullback Q q).symm
    show interpolate q.1 (F q.2) (F q.2) _ = _
    rw [hin q.2 hq hpos]
    rfl
  · intro i q hq h0 a b ha hb
    rw [interpolate_apply, hf i q.2 hq h0 a.2 b.2 ha hb, ContinuousAlternatingMap.add_apply,
      parameterWedge_apply]
    simp only [sub_self, mul_zero, add_zero]
    refine congrArg (· + _) (congrArg (solidAngleForm (G q.2)) (funext fun j => ?_))
    fin_cases j <;> rfl

end Published5
