/-
The exterior derivative of a one-form on two vector fields.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.FrameCommutator

/-!
# The exterior derivative of a one-form through Lie brackets

On a manifold without boundary, for a smooth one-form `η` and smooth vector fields `X`, `Y`,
`dη (X, Y) = X (η Y) - Y (η X) - η [X, Y]` (`Manifold.extDeriv_apply_vectorFields`).  Read in the
chart at the point, this is the product rule for `z ↦ η z (Y z)`.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- The model space of a manifold without boundary is, near the image of a point, the range of the
model. -/
theorem range_mem_nhds_extChartAt (x : M) : range I ∈ 𝓝 (extChartAt I x x) :=
  Filter.mem_of_superset
    ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x))
    (extChartAt_target_subset_range x)

omit [FiniteDimensional ℝ E] in
/-- A one-form on a vector field, read in a chart, is the form read in the chart on the field read
in the chart. -/
theorem formInChartB_chartVectorField (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V)
    (X : (x : M) → TangentSpace I x) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ η z ![chartVectorField X x₀ z] =
      η ((extChartAt I x₀).symm z) ![X ((extChartAt I x₀).symm z)] := by
  set p := (extChartAt I x₀).symm z with hp
  have hx : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  rw [formInChart_apply, ← tangentCoordChange_apply_eq_chartVectorField X x₀ hz, ← hp]
  refine congrArg (η p) (funext fun i => ?_)
  fin_cases i
  simp only [Matrix.cons_val_fin_one, Fin.zero_eta]
  have key : ∀ w : E, tangentCoordChange I x₀ p p (tangentCoordChange I p x₀ p w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hx⟩, mem_extChartAt_source p⟩,
      tangentCoordChange_self (mem_extChartAt_source p)]
  exact key _

/-- A smooth one-form on a smooth vector field is a smooth function. -/
theorem IsSmoothForm.contMDiff_apply_vectorField
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm I η)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M)) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => η x ![X x] := by
  intro x
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)
  have hF : ContDiffAt ℝ ∞ (formInChartB I x η) (extChartAt I x x) := (hη x).contDiffAt hT
  have hW : ContDiffAt ℝ ∞ (chartVectorField X x) (extChartAt I x x) :=
    (contDiffOn_chartVectorField hX x).contDiffAt hT
  have hL : ContDiffAt ℝ ∞ (fun z : E => (ContinuousAlternatingMap.ofSubsingleton ℝ E V
      (0 : Fin 1)).symm (formInChartB I x η z)) (extChartAt I x x) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).symm.toContinuousLinearEquiv
      |>.contDiff.contDiffAt.comp (extChartAt I x x) hF
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞
      (fun z => formInChartB I x η z ![chartVectorField X x z]) (extChartAt I x x) := by
    refine ((hL.clm_apply hW).congr_of_eventuallyEq ?_).contMDiffAt
    filter_upwards with z
    exact congrArg (formInChartB I x η z) (funext fun i => by fin_cases i; rfl)
  refine (h.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  rw [Function.comp_apply, formInChartB_chartVectorField η X x ((extChartAt I x).map_source hy),
    (extChartAt I x).left_inv hy]

/-- **The exterior derivative of a one-form on two vector fields.**  On a manifold without
boundary `dη (X, Y) = X (η Y) - Y (η X) - η [X, Y]` for a smooth one-form `η` and smooth fields. -/
theorem extDeriv_apply_vectorFields {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V}
    (hη : IsSmoothForm I η) {ι : Type*} {X : ι → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle I M)) (i j : ι)
    (x : M) :
    extDeriv I η x ![X i x, X j x] =
      frameDeriv X i (fun y => η y ![X j y]) x - frameDeriv X j (fun y => η y ![X i y]) x -
        η x ![VectorField.mlieBracket I (X i) (X j) x] := by
  set y₀ := extChartAt I x x with hy₀
  have hy : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hxy : (extChartAt I x).symm y₀ = x := extChartAt_to_inv x
  have hT : (extChartAt I x).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds hy
  have hR : range I ∈ 𝓝 y₀ := range_mem_nhds_extChartAt x
  set F := formInChartB I x η with hFdef
  have hF : DifferentiableAt ℝ F y₀ :=
    ((hη x).contDiffAt hT).differentiableAt (by simp)
  have hXd : ∀ k, DifferentiableAt ℝ (chartVectorField (X k) x) y₀ := fun k =>
    ((contDiffOn_chartVectorField (hX k) x).contDiffAt hT).differentiableAt (by simp)
  -- the value of a field at the point is the field read in the chart there
  have hval : ∀ Z : (x : M) → TangentSpace I x, chartVectorField (E := E) Z x y₀ = Z x := by
    intro Z
    have h := tangentCoordChange_apply_eq_chartVectorField Z x hy
    rw [hxy] at h
    have key : ∀ w : E, tangentCoordChange I x x x w = w := fun w =>
      tangentCoordChange_self (mem_extChartAt_source x)
    exact h.symm.trans (key _)
  -- the derivative of the value on a field
  have hder : ∀ k l, frameDeriv X k (fun y => η y ![X l y]) x =
      fderiv ℝ F y₀ (X k x) ![X l x] +
        F y₀ ![fderiv ℝ (chartVectorField (E := E) (X l) x) y₀ (X k x)] := by
    intro k l
    have h := fderiv_comp_extChartAt_symm_chartVectorField (X k) x hy
      (h := fun y => η y ![X l y])
      (((hη.contMDiff_apply_vectorField (hX l)) _).mdifferentiableAt (by simp))
    rw [hxy, hval] at h
    refine h.symm.trans ?_
    have hev : ((fun y => η y ![X l y]) ∘ (extChartAt I x).symm) =ᶠ[𝓝 y₀]
        fun z => (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).symm (F z)
          (chartVectorField (E := E) (X l) x z) := by
      filter_upwards [hT] with z hz
      refine ((formInChartB_chartVectorField η (X l) x hz).symm.trans ?_)
      exact congrArg (F z) (funext fun i => by fin_cases i; rfl)
    have hL := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y₀
        hF.hasFDerivAt)
    have hprod := hL.clm_apply (hXd l).hasFDerivAt
    rw [hev.fderiv_eq]
    refine (congrArg (fun L : E →L[ℝ] V => L (X k x)) hprod.fderiv).trans ?_
    rw [add_comm, ← hval (X l)]
    exact congrArg₂ (· + ·) (congrArg (fderiv ℝ F y₀ (X k x)) (funext fun i => by fin_cases i; rfl))
      (congrArg (F y₀) (funext fun i => by fin_cases i; rfl))
  -- the bracket read in the chart
  have hbr : VectorField.mlieBracket I (X i) (X j) x =
      fderiv ℝ (chartVectorField (E := E) (X j) x) y₀ (X i x) -
        fderiv ℝ (chartVectorField (E := E) (X i) x) y₀ (X j x) := by
    have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
    have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
      (f := (extChartAt I x).symm) (V := X i) (W := X j) (x₀ := y₀) (n := ∞)
      ((hX i).mdifferentiableAt (by simp)) ((hX j).mdifferentiableAt (by simp))
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt hT) h2
    have hE : ∀ Z W : (x : E) → TangentSpace 𝓘(ℝ, E) x,
        VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := by
      intro Z W
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
      exact VectorField.lieBracketWithin_univ
    have h := (hval _).symm.trans (hpull.trans (congrFun (hE _ _) y₀))
    refine h.trans ?_
    change fderiv ℝ (chartVectorField (E := E) (X j) x) y₀ (chartVectorField (E := E) (X i) x y₀) -
      fderiv ℝ (chartVectorField (E := E) (X i) x) y₀ (chartVectorField (E := E) (X j) x y₀) = _
    rw [hval, hval]
  have hη0 : ∀ w : E, (show E [⋀^Fin 1]→L[ℝ] V from η x) ![w] = F y₀ ![w] := fun w => by
    rw [hFdef, formInChart_apply, hxy]
    refine congrArg (show E [⋀^Fin 1]→L[ℝ] V from η x) (funext fun i => ?_)
    fin_cases i
    exact (tangentCoordChange_self (mem_extChartAt_source x)).symm
  have hext : extDeriv I η x ![X i x, X j x] =
      fderiv ℝ F y₀ (X i x) ![X j x] - fderiv ℝ F y₀ (X j x) ![X i x] := by
    rw [extDeriv_apply_eq_fderivWithin hη, fderivWithin_of_mem_nhds hR]
  have hsub : ∀ u w : E, F y₀ ![u - w] = F y₀ ![u] - F y₀ ![w] := fun u w => by
    have h := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)).symm (F y₀)).map_sub
      u w
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (F y₀) (funext fun i => by fin_cases i; rfl)
    · exact congrArg₂ (· - ·) (congrArg (F y₀) (funext fun i => by fin_cases i; rfl))
        (congrArg (F y₀) (funext fun i => by fin_cases i; rfl))
  rw [hext, hder, hder, hbr]
  refine Eq.trans ?_ (congrArg _ ((hη0 _).trans (hsub _ _))).symm
  abel

end Manifold

end
