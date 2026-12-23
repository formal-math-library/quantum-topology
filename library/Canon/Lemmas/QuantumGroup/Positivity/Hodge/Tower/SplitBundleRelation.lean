/-
The relation and the positivity of the tautological class of a split bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.LineField
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.SplitBundleFrame
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.StepLines

/-!
# The tautological class of a split bundle

On the projective bundle of a direct sum of lines the product of the differences of the
tautological class and the classes of the lines is exact: the tautological line lies in the span
of the orthogonal summands.  If the classes of all the lines are positive, so is the tautological
class: where a vector does not move the line, it does not move the summand of the pivot.

* `HodgeRiemann.ChartAtlas.LineFamily.exists_extD_eq_prod_lineClass_sub`: the relation.
* `HodgeRiemann.ChartAtlas.LineFamily.isKahler_lineClass_splitFrame`: the positivity.
-/

open WithLp
open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann

/-- A vector that does not move a line is null for its Fubini–Study form. -/
theorem top_pullback_fsForm_eq_zero {d : ℕ} {m : Type*} [Fintype m]
    {v : (Fin d → ℂ) → (m → ℂ)} {z : Fin d → ℂ} (hv : ContDiffAt ℂ 2 v z) (h0 : v z ≠ 0)
    {a : Fin d → ℂ} {b : ℂ} (hb : fderiv ℝ v z a = b • v z) :
    Form.top 1 (Form.pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) a ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (fsForm v z)) =
      0 := by
  have h : hermitianPair (v z) (b • v z) = b * sumNormSq (v z) := by
    rw [← hermitianPair_self]
    simp [hermitianPair, Finset.mul_sum, mul_left_comm]
  rw [top_pullback_fsForm hv h0, hb, h, smul_smul, mul_comm b, sub_self]
  simp [sumNormSq]

namespace ChartAtlas.LineFamily

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {r : ℕ}
  {n : Fin (r + 1) → Type} [∀ k, Fintype (n k)] (L : ∀ k, X.LineFamily (n k))

/-- The relation of a split bundle. -/
theorem exists_extD_eq_prod_lineClass_sub :
    ∃ η, (splitFrame L).step.IsGlobal η ∧ ChartAtlas.extD η =
      (List.ofFn fun k => (splitFrame L).lineClass -
        ProjectiveFrame.pullbackBase d r (L k).curvature).prod := by
  obtain ⟨η, hη, h⟩ :=
    (splitFrame L).tautological.toLineField.exists_isGlobal_extD_eq_prod_curvature_sub
      (fun k => ((splitFrame L).pullbackLine (summand L k)).toLineField)
      (fun p w k l hkl => ((inner_toLineField _ _ p w).trans
        (hermitianPair_summand L p.1 _ hkl)))
      fun p w => by
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
          ⟨ProjectiveFrame.pivotCoeff p.2 w, ?_⟩
        show _ = toLp 2 ((splitFrame L).combine p.1 (ProjectiveFrame.baseProj d r w)
          (ProjectiveFrame.pivotCoeff p.2 w))
        rw [ProjectiveFrame.combine_apply, WithLp.toLp_sum]
        rfl
  refine ⟨η, hη, h.trans ?_⟩
  simp only [curvature_toLineField, ProjectiveFrame.curvature_tautological,
    ProjectiveFrame.curvature_pullbackLine, curvature_summand]

/-- The tautological class of a split bundle of positive lines is positive. -/
theorem isKahler_lineClass_splitFrame (hK : ∀ k, X.IsKahler (L k).curvature) :
    (splitFrame L).step.IsKahler (splitFrame L).lineClass := by
  have h := isKahler_sum_curvature (κ := Fin 1) (X := (splitFrame L).step)
    (fun _ => (splitFrame L).tautological) (c := fun _ => 1) (fun _ => one_pos)
    fun p w v hv => ?_
  · simpa only [Fin.sum_univ_one, one_smul, ProjectiveFrame.curvature_tautological] using h
  refine ⟨0, fun b hb => hv ?_⟩
  have hline : DifferentiableAt ℂ ((splitFrame L).line p) w :=
    ((splitFrame L).contDiff_line p).differentiable (by simp) w
  have hbv : ProjectiveFrame.baseProj d r v = 0 := by
    by_contra hne
    refine ((hK p.2).positive p.1 (ProjectiveFrame.baseProj d r w) _ hne).ne'
      (top_pullback_fsForm_eq_zero ((L p.2).contDiffAt_two _ _) ((L p.2).ne_zero _ _) (b := b) ?_)
    funext i
    have hi : ∀ y, (splitFrame L).line p y ⟨p.2, i⟩ =
        (L p.2).vec p.1 (ProjectiveFrame.baseProj d r y) i := by
      intro y
      rw [ProjectiveFrame.line, ProjectiveFrame.combine_apply, Finset.sum_apply,
        Finset.sum_eq_single p.2 (fun k _ hk => by
          simp [splitFrame, summand, summandVec, hk.symm]) fun h => absurd (Finset.mem_univ _) h]
      simp [splitFrame, summand, summandVec_self, ProjectiveFrame.pivotCoeff_pivot]
    let π : (Fin (d + r) → ℂ) →L[ℝ] (Fin d → ℂ) :=
      (ProjectiveFrame.baseProj d r).restrictScalars ℝ
    have hL : DifferentiableAt ℝ ((L p.2).vec p.1) (π w) :=
      (((L p.2).contDiff_vec p.1).restrict_scalars ℝ).differentiable (by simp) _
    have h1 : HasFDerivAt (fun y => (splitFrame L).line p y ⟨p.2, i⟩)
        (((ContinuousLinearMap.proj i).comp (fderiv ℝ ((L p.2).vec p.1) (π w))).comp π) w := by
      simp only [hi]
      exact ((hasFDerivAt_pi'.1 hL.hasFDerivAt) i).comp w π.hasFDerivAt
    have h2 := (hasFDerivAt_pi'.1 (hline.restrictScalars ℝ).hasFDerivAt) ⟨p.2, i⟩
    exact (congrArg (fun A => A v) (h1.unique h2)).trans
      ((congrFun hb ⟨p.2, i⟩).trans (congrArg (b * ·) (hi w)))
  refine (splitFrame L).eq_zero_of_fderiv_line p w v hbv (a := b) ?_
  have hb' : fderiv ℝ ((splitFrame L).line p) w v = b • (splitFrame L).line p w := hb
  rwa [hline.fderiv_restrictScalars ℝ] at hb'

end ChartAtlas.LineFamily

end HodgeRiemann
