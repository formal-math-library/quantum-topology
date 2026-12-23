/-
A symplectic form orients the manifold.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.SkeinCount.StandardBasis

/-!
# The orientation of a symplectic form

Symplectic forms of a vector space that are close to each other have one orientation.  So the
orientations of the standard bases of the tangent spaces of a symplectic manifold make an
orientation of the manifold.

## Main results

* `SymplecticForm.exists_isPositiveOrientation`: the orientation.
-/

open Filter Metric Module Set Topology
open scoped ContDiff Manifold

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A form near a nondegenerate one is positive with it on many pairs. -/
private theorem eventually_exists_pos {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ∀ v, (∀ w, α ![v, w] = 0) → v = 0) : ∀ᶠ β : E [⋀^Fin 2]→L[ℝ] ℝ in 𝓝 α,
      ∀ v, v ≠ 0 → ∃ w, 0 < α ![v, w] ∧ 0 < β ![v, w] := by
  let B : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    ConifoldTransition.pullbackBilinear (.id ℝ E)
  have hB (β : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : β ![v, w] = B β v w :=
    (ConifoldTransition.pullbackBilinear_apply (.id ℝ E) β v w).symm
  simp only [hB] at hα ⊢
  have h1 : ∀ᶠ β : E [⋀^Fin 2]→L[ℝ] ℝ in 𝓝 α,
      ∀ v ∈ sphere (0 : E) 1, ∃ w, 0 < B α v w ∧ 0 < B β v w := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
      (P := fun (β : E [⋀^Fin 2]→L[ℝ] ℝ) v => ∃ w, 0 < B α v w ∧ 0 < B β v w) fun v hv => ?_
    obtain ⟨w, hw⟩ : ∃ w, 0 < B α v w := by
      by_contra! h
      refine ne_zero_of_mem_unit_sphere ⟨v, hv⟩ (hα v fun w => le_antisymm (h w) ?_)
      simpa using h (-w)
    have h2 : Continuous fun p : (E [⋀^Fin 2]→L[ℝ] ℝ) × E => B α p.2 w := by fun_prop
    have h3 : Continuous fun p : (E [⋀^Fin 2]→L[ℝ] ℝ) × E => B p.1 p.2 w := by fun_prop
    filter_upwards [h2.continuousAt.eventually (lt_mem_nhds hw),
      h3.continuousAt.eventually (lt_mem_nhds hw)] with p hp hp' using ⟨w, hp, hp'⟩
  filter_upwards [h1] with β hβ v hv
  have h0 : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  obtain ⟨w, hw, hw'⟩ := hβ (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  simp only [map_smul, smul_apply, smul_eq_mul] at hw hw'
  exact ⟨w, (pos_iff_pos_of_mul_pos hw).1 h0, (pos_iff_pos_of_mul_pos hw').1 h0⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- **A symplectic form orients the manifold.** -/
theorem exists_isPositiveOrientation (σ : SymplecticForm I X) :
    ∃ o : Manifold.Orientation I X, σ.IsPositiveOrientation o := by
  choose b hb using σ.exists_standardBasis
  refine ⟨⟨fun x => (b x).orientation, fun x₀ => ?_⟩, fun x => ⟨b x, hb x, rfl⟩⟩
  -- the form in the coordinates at `x₀`
  let β (x : X) : E [⋀^Fin 2]→L[ℝ] ℝ := Manifold.localTwoForm I X σ.toFun x₀ (extChartAt I x₀ x)
  have hβ : ContinuousAt β x₀ := (σ.contMDiffAt_localTwoForm_extChartAt x₀).continuousAt
  have hA : ∀ x ∈ (chartAt H x₀).source, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        ∀ v w, σ.toFun x ![v, w] = β x ![A v, A w] := fun x hx =>
    ⟨((trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ x hx).toLinearEquiv,
      fun v => rfl, fun v w => σ.apply_eq_localTwoForm x₀ hx v w⟩
  have h0 (v w : TangentSpace I x₀) : σ.toFun x₀ ![v, w] = β x₀ ![v, w] := by
    obtain ⟨A, hA1, hA2⟩ := hA x₀ (mem_chart_source H x₀)
    have hid (v : E) : A v = v := (hA1 v).trans
      (tangentCoordChange_self (v := v) (mem_extChartAt_source x₀))
    exact (hA2 v w).trans (congrArg₂ (fun v w : E => β x₀ ![v, w]) (hid v) (hid w))
  have h1 := hβ.eventually (eventually_exists_pos (α := β x₀) fun v hv =>
    σ.nondegenerate x₀ v fun w => (h0 v w).trans (hv w))
  filter_upwards [h1, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx hxs
  obtain ⟨A, hA1, hA2⟩ := hA x hxs
  refine ⟨A, hA1, ?_⟩
  choose! J hJ using hx
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos]
  refine LinearMap.BilinForm.det_pos_of_tame (J := J) (β x).toAlternatingMap.isAlt_bilinForm
    (β x₀).toAlternatingMap.isAlt_bilinForm (fun v hv => (hJ v hv).2) (fun v hv => (hJ v hv).1)
    (LinearMap.BilinForm.toMatrix_eq_symplecticMatrix
      (β x).toAlternatingMap.isAlt_bilinForm fun i j hij => ?_)
    (LinearMap.BilinForm.toMatrix_eq_symplecticMatrix
      (β x₀).toAlternatingMap.isAlt_bilinForm fun i j hij => ?_)
  · exact (congrArg₂ (fun v w : E => β x ![v, w]) ((b x).map_apply A i) ((b x).map_apply A j)).trans
      ((hA2 _ _).symm.trans (hb x i j hij))
  · exact (h0 _ _).symm.trans (hb x₀ i j hij)

end SymplecticForm
