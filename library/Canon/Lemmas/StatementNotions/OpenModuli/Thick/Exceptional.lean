/-
Discs and annuli among the components of a surface with open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic

/-!
# Components that are discs or annuli

Compact discs and annuli are components without open boundaries.

## Main results

* `StatementNotions.OpenModuli.isClopen_isExceptional`
* `StatementNotions.OpenModuli.IsEnds.not_isExceptional`
-/

open Set Filter Function Topology Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The annulus as a product. -/
def annulusHomeo : Circle × I ≃ₜ {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} where
  toFun p := ⟨(1 + p.2 : ℝ) * p.1, by
    have h := p.2.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h.1])]
    constructor <;> linarith [h.1, h.2]⟩
  invFun z := (⟨z.1 / ‖z.1‖, mem_sphere_zero_iff_norm.2 (by
    have h : ‖z.1‖ ≠ 0 := (one_pos.trans_le z.2.1).ne'
    simp [h])⟩, ⟨‖z.1‖ - 1, by linarith [z.2.1], by linarith [z.2.2]⟩)
  left_inv p := by
    have h : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
    have h1 : ‖((1 + p.2 : ℝ) * p.1 : ℂ)‖ = 1 + p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show ((1 + p.2 : ℝ) * p.1 : ℂ) / ‖((1 + p.2 : ℝ) * p.1 : ℂ)‖ = p.1
      rw [h1, mul_div_cancel_left₀ _ (by exact_mod_cast h.ne')]
    · show ‖((1 + p.2 : ℝ) * p.1 : ℂ)‖ - 1 = p.2
      rw [h1, add_sub_cancel_left]
  right_inv z := Subtype.ext (by
    have h : (‖z.1‖ : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans_le z.2.1).ne'
    show ((1 + (‖z.1‖ - 1) : ℝ) : ℂ) * (z.1 / ‖z.1‖) = z.1
    rw [add_sub_cancel, mul_div_cancel₀ _ h])
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h : ∀ z : {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}, (‖z.1‖ : ℂ) ≠ 0 := fun z => by
      exact_mod_cast (one_pos.trans_le z.2.1).ne'
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.div ?_ h) _) ?_
    · fun_prop
    · fun_prop

variable {M : Type} [TopologicalSpace M]

/-- The discs and annuli form a union of components. -/
theorem isClopen_isExceptional [LocallyConnectedSpace M] : IsClopen {x : M | IsExceptional x} := by
  have h : ∀ x y : M, y ∈ connectedComponent x → (IsExceptional y ↔ IsExceptional x) :=
    fun x y hy => by rw [IsExceptional, IsExceptional, connectedComponent_eq hy]
  have h' : ∀ x : M, connectedComponent x ∈ 𝓝 x := fun x =>
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
    isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  · filter_upwards [h' x] with y hy using (h x y hy).not.2 hx
  · filter_upwards [h' x] with y hy using (h x y hy).2 hx

/-- The component of an exceptional point is compact. -/
theorem IsExceptional.isCompact {x : M} (hx : IsExceptional x) :
    IsCompact (connectedComponent x) := by
  rw [isCompact_iff_compactSpace]
  rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact e.symm.compactSpace
  · exact (annulusHomeo.trans e.symm).compactSpace

/-- Components with ends are not discs or annuli. -/
theorem IsEnds.not_isExceptional {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {R : ℝ}
    {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} (h : IsEnds R o e)
    (i : ι) {z : EuclideanHalfSpace 2} (h1 : 1 < ‖z.1‖) (h2 : ‖z.1‖ < R) : ¬ IsExceptional (e i z) := by
  intro hx
  have h0 : 0 < ‖z.1‖ := one_pos.trans h1
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => ⟨|t| • z.1, mul_nonneg (abs_nonneg t) z.2⟩
  have hγ : Continuous γ := by fun_prop
  have hn : ∀ t, 0 < t → ‖(γ t).1‖ = t * ‖z.1‖ := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, abs_abs, abs_of_pos ht]
  have hI : ∀ t ∈ Ioc (1 / ‖z.1‖) 1, 1 < ‖(γ t).1‖ ∧ ‖(γ t).1‖ < R := fun t ht => by
    have h3 := (div_lt_iff₀ h0).1 ht.1
    rw [hn t ((by positivity : (0 : ℝ) < 1 / ‖z.1‖).trans ht.1)]
    exact ⟨h3, by nlinarith [ht.2]⟩
  have hc : ContinuousOn (fun t => e i (γ t)) (Ioc (1 / ‖z.1‖) 1) := fun t ht =>
    ((h.isLocalDiffeomorphAt i _ (hI t ht).1 (hI t ht).2).contMDiffAt.continuousAt.comp
      hγ.continuousAt).continuousWithinAt
  have h3 : (fun t => e i (γ t)) '' Ioc (1 / ‖z.1‖) 1 ⊆ connectedComponent (e i z) :=
    (isPreconnected_Ioc.image _ hc).subset_connectedComponent
      ⟨1, ⟨(div_lt_one h0).2 h1, le_rfl⟩, congrArg (e i) (Subtype.ext (by simp [γ]))⟩
  have h4 : Tendsto (fun t => e i (γ t)) (𝓝[>] (1 / ‖z.1‖)) (cocompact S) := by
    refine (h.tendsto i).comp (tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have h5 : Tendsto (fun t => ‖(γ t).1‖) (𝓝 (1 / ‖z.1‖)) (𝓝 ‖(γ (1 / ‖z.1‖)).1‖) :=
        (continuous_subtype_val.norm.comp hγ).continuousAt
      rw [hn _ (by positivity), one_div_mul_cancel h0.ne'] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show 1 < ‖(γ t).1‖
      rw [hn t ((by positivity : (0 : ℝ) < 1 / ‖z.1‖).trans ht)]
      exact (div_lt_iff₀ h0).1 ht
  obtain ⟨t, ht, ht'⟩ := ((h4.eventually hx.isCompact.compl_mem_cocompact).and
    (Ioc_mem_nhdsGT ((div_lt_one h0).2 h1))).exists
  exact ht (h3 ⟨t, ht', rfl⟩)

end StatementNotions.OpenModuli
