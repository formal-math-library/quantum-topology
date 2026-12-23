/-
Restriction and gluing of differential forms on open subsets of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Differential forms on open subsets

The tangent space of an open subset at a point is that of the manifold, so a form restricts to
an open subset by restriction of its values.  This file records that this is the pull-back along
the inclusion, that smoothness is local, and that compatible smooth forms on the members of an
open cover glue to one smooth form.

## Main definitions

* `Manifold.restrictForm h η`: the restriction of a form from an open set to a smaller one.

## Main results

* `Manifold.isSmoothForm_iff_forall_restrict`: smoothness is local.
* `Manifold.existsUnique_glue_forms`: compatible smooth forms glue.
* `Manifold.extDeriv_restrictForm`: the exterior derivative commutes with restriction.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back along the inclusion of an open subset is the restriction of the values. -/
theorem pullback_subtypeVal_apply (U : Opens M)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : U) :
    pullback I I (Subtype.val : U → M) η x =
      (show E [⋀^Fin k]→L[ℝ] V from η (x : M)) := by
  ext v
  rw [pullback_apply, mfderiv_opens_subtype_val]
  rfl

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A smaller open set includes smoothly. -/
theorem mdifferentiable_inclusion {U U' : Opens M} (h : U ≤ U') :
    MDifferentiable I I (Opens.inclusion h) :=
  (contMDiff_inclusion (n := ∞) h).mdifferentiable (by simp)

omit [IsManifold I ∞ M] in
/-- The differential of an inclusion of open sets is the identity of the model space. -/
theorem mfderiv_inclusion {U U' : Opens M} (h : U ≤ U') (x : U) :
    mfderiv I I (Opens.inclusion h) x = ContinuousLinearMap.id ℝ E := by
  have h1 : mfderiv I I (Subtype.val : U → M) x =
      (mfderiv I I (Subtype.val : U' → M) (Opens.inclusion h x)).comp
        (mfderiv I I (Opens.inclusion h) x) :=
    mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (mdifferentiable_inclusion h x)
  rw [mfderiv_opens_subtype_val, mfderiv_opens_subtype_val] at h1
  ext v
  exact (congrArg (fun L : E →L[ℝ] E => L v) h1).symm

/-- The restriction of a form on an open set `U'` to a smaller open set `U`. -/
def restrictForm {U U' : Opens M} (h : U ≤ U')
    (η : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    (x : U) → TangentSpace I x [⋀^Fin k]→L[ℝ] V :=
  fun x => show E [⋀^Fin k]→L[ℝ] V from η (Opens.inclusion h x)

omit [IsManifold I ∞ M] in
/-- The restriction is the pull-back along the inclusion. -/
theorem pullback_inclusion {U U' : Opens M} (h : U ≤ U')
    (η : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    pullback I I (Opens.inclusion h) η = restrictForm h η := by
  funext x
  ext v
  rw [pullback_apply, mfderiv_inclusion]
  rfl

/-- The restriction of a smooth form is smooth. -/
theorem IsSmoothForm.restrictForm {U U' : Opens M} (h : U ≤ U')
    {η : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm I η) :
    IsSmoothForm I (Manifold.restrictForm h η) :=
  pullback_inclusion h η ▸ hη.pullback (contMDiff_inclusion h)

/-- The exterior derivative commutes with restriction. -/
theorem extDeriv_restrictForm {U U' : Opens M} (h : U ≤ U')
    {η : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm I η) :
    extDeriv I (restrictForm h η) = restrictForm h (extDeriv I η) := by
  rw [← pullback_inclusion h, extDeriv_pullback hη (contMDiff_inclusion h), pullback_inclusion h]

/-- Near a point of an open subset, the form read in the chart of the subset is the form read in
the chart of the manifold. -/
theorem formInChartB_pullback_subtypeVal_eventuallyEq (U : Opens M)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : U) :
    formInChartB I x (pullback I I (Subtype.val : U → M) η)
      =ᶠ[𝓝[range I] (extChartAt I x x)] formInChartB I (x : M) η := by
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I (Subtype.val : U → M) y :=
    Eventually.of_forall fun y => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  refine (formInChart_pullback_eventuallyEq hd η).trans ?_
  have hp : extChartAt I x x = extChartAt I (x : M) (x : M) := rfl
  have hw : ∀ᶠ q in 𝓝[range I] (extChartAt I (x : M) (x : M)),
      writtenInExtChartAt I I x (Subtype.val : U → M) q = id q := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_opens_symm_eventuallyEq (I := I) U x),
      extChartAt_target_mem_nhdsWithin (I := I) (x : M)] with q hq hqt
    simp only [writtenInExtChartAt, Function.comp_apply, id]
    rw [hq]
    exact (extChartAt I (x : M)).right_inv hqt
  rw [hp]
  filter_upwards [hw, eventually_eventually_nhdsWithin.2 hw, self_mem_nhdsWithin] with q hq hq' hqr
  rw [hq, Filter.EventuallyEq.fderivWithin_eq_of_mem hq' hqr,
    fderivWithin_id (I.uniqueDiffOn q hqr)]
  rfl

/-- **Smoothness is local.**  A form is smooth if every point has an open neighbourhood to which
its restriction is smooth. -/
theorem isSmoothForm_iff_forall_restrict {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} :
    IsSmoothForm I η ↔ ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      IsSmoothForm I (pullback I I (Subtype.val : U → M) η) := by
  refine ⟨fun h x => ⟨⊤, trivial, h.pullback contMDiff_subtype_val⟩, fun h => ?_⟩
  refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨U, hxU, hU⟩ := h x
  have heq := formInChartB_pullback_subtypeVal_eventuallyEq U η ⟨x, hxU⟩
  exact (hU.contDiffWithinAt ⟨x, hxU⟩).congr_of_eventuallyEq heq.symm
    (heq.symm.self_of_nhdsWithin (mem_range_self _))

/-- **Compatible smooth forms glue.**  Smooth forms on the members of an open cover of `U'`
which agree on the overlaps are the restrictions of exactly one smooth form on `U'`. -/
theorem existsUnique_glue_forms {ι : Type*} {U' : Opens M} (U : ι → Opens M) (hle : ∀ i, U i ≤ U')
    (hcover : ∀ x ∈ U', ∃ i, x ∈ U i)
    (η : ∀ i, (x : U i) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (hη : ∀ i, IsSmoothForm I (η i))
    (hcompat : ∀ i j, restrictForm (inf_le_left : U i ⊓ U j ≤ U i) (η i) =
      restrictForm (inf_le_right : U i ⊓ U j ≤ U j) (η j)) :
    ∃! ζ : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V,
      IsSmoothForm I ζ ∧ ∀ i, restrictForm (hle i) ζ = η i := by
  choose c hc using hcover
  set ζ : (x : U') → TangentSpace I x [⋀^Fin k]→L[ℝ] V := fun x =>
    show E [⋀^Fin k]→L[ℝ] V from η (c x x.2) ⟨x, hc x x.2⟩
  have hζ : ∀ i (x : U i), ζ (Opens.inclusion (hle i) x) =
      (show E [⋀^Fin k]→L[ℝ] V from η i x) := fun i x =>
    congrFun (hcompat (c x.1 (hle i x.2)) i) ⟨x.1, hc x.1 (hle i x.2), x.2⟩
  refine ⟨ζ, ⟨?_, fun i => funext fun x => hζ i x⟩, fun ζ' hζ' => funext fun x => ?_⟩
  · refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
    set i := c x x.2 with hi
    -- compare with the form on `M` extending `ζ` by zero
    classical
    set Z : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] V := fun y =>
      if h : y ∈ U' then (show E [⋀^Fin k]→L[ℝ] V from ζ ⟨y, h⟩) else 0
    have hZU' : pullback I I (Subtype.val : U' → M) Z = ζ := by
      funext y
      rw [pullback_subtypeVal_apply]
      exact dif_pos y.2
    have hZUi : pullback I I (Subtype.val : U i → M) Z = η i := by
      funext y
      rw [pullback_subtypeVal_apply]
      exact (dif_pos (hle i y.2)).trans (hζ i y)
    have h1 := formInChartB_pullback_subtypeVal_eventuallyEq (I := I) U' Z x
    have h2 := formInChartB_pullback_subtypeVal_eventuallyEq (I := I) (U i) Z ⟨x.1, hc x x.2⟩
    rw [hZU'] at h1
    rw [hZUi] at h2
    have h3 := h1.trans h2.symm
    exact ((hη i).contDiffWithinAt ⟨x.1, hc x x.2⟩).congr_of_eventuallyEq h3
      (h3.self_of_nhdsWithin (mem_range_self _))
  · exact congrFun (hζ'.2 (c x x.2)) ⟨x, hc x x.2⟩

end Manifold
