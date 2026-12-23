/-
The readings of one-forms in frames and their readings in charts.
-/
import Canon.Lemmas.Manifold.SpincFour.Operator.FormCharts
import Canon.SeibergWitten.Four.Moduli

/-!
# One-forms in frames and in charts

Over the cover of a spin-c structure the charts are those of the manifold over the domains of the
frames, and the coefficients of a one-form in the positive frame of a chart are carried to its
components in the chart, and back, by linear maps that depend smoothly on the point.

## Main results

* `Manifold.SpincStructureFour.Cover.extChartAt_target_eq`: the images of the charts.
* `Manifold.SpincStructureFour.exists_oneFormReading_change`: between coefficients and components.
-/

open Module Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The image of a chart of the cover is the image of the chart over the frame of its centre. -/
theorem Cover.extChartAt_target_eq (c : S.Cover) :
    (extChartAt (𝓡 4) c).target = S.chartDomain (S.indexAt c.base) c.base := by
  refine Subset.antisymm (fun z hz => ⟨Refined.extChartAt_target_subset c hz,
    Refined.toBase_symm_mem c hz⟩) fun z hz => ?_
  have hs : (extChartAt (𝓡 4) c.base).symm z ∈ (extChartAt (𝓡 4) c.base).source ∩
      S.baseSet (S.indexAt c.base) := ⟨(extChartAt (𝓡 4) c.base).map_target hz.1, hz.2⟩
  have hmem : Refined.toBase.symm ((extChartAt (𝓡 4) c.base).symm z) ∈
      (extChartAt (𝓡 4) c).source := by
    rw [Refined.extChartAt_source]
    exact hs
  have h := (extChartAt (𝓡 4) c).map_source hmem
  rwa [Refined.extChartAt_apply, Homeomorph.apply_symm_apply,
    (extChartAt (𝓡 4) c.base).right_inv hz.1] at h

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of a one-form are its values on the vectors of the frame. -/
theorem oneFormCoeff_component {x : M} (L : E4 →L[ℝ] TangentSpace (𝓡 4) x)
    (w : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (k : Fin 4) :
    oneFormCoeff L w k = w ![L (FormCoeff.stdBasis 4 k)] := by
  show pointCoeff L (singleDegree 1 w) {k} = _
  rw [pointCoeff_apply]
  simp only [FormCoeff.formCoeff]
  refine (FormCoeff.formCoeff_apply (Finset.card_singleton k)
    fun q => (singleDegree 1 w q).compContinuousLinearMap L).trans ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, singleDegree,
    LinearMap.coe_single, Pi.single_eq_same]
  refine congrArg w (funext fun i => ?_)
  fin_cases i
  simp

/-- A linear form as the vector of its values on the standard basis. -/
def dualVec : (E4 →L[ℝ] ℝ) →L[ℝ] E4 :=
  ∑ k, (ContinuousLinearMap.apply ℝ ℝ (FormCoeff.stdBasis 4 k)).smulRight (FormCoeff.stdBasis 4 k)

/-- The vector of a linear form represents it. -/
theorem inner_dualVec (f : E4 →L[ℝ] ℝ) (u : E4) : ⟪dualVec f, u⟫ = f u := by
  conv_rhs => rw [← (FormCoeff.stdBasis 4).sum_repr u, map_sum]
  simp [dualVec, sum_inner, real_inner_smul_left, FormCoeff.stdBasis,
    EuclideanSpace.inner_single_left, mul_comm]

/-- The components of the vector of a linear form. -/
theorem dualVec_apply (f : E4 →L[ℝ] ℝ) (k : Fin 4) :
    dualVec f k = f (FormCoeff.stdBasis 4 k) := by
  simp [dualVec, FormCoeff.stdBasis, Pi.single_apply]

variable (g o) in
/-- In every chart the coefficients of one-forms in its frame and their components determine each
other through linear maps that are smooth in the point. -/
theorem exists_oneFormCoeff_change (c : M) :
    ∃ (Φ : E4 → (E4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E4) (Ψ : E4 → E4 →L[ℝ] E4 [⋀^Fin 1]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ Φ (extChartAt (𝓡 4) c).target ∧
      ContDiffOn ℝ ∞ Ψ (extChartAt (𝓡 4) c).target ∧
      ∀ a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ, ∀ y ∈ (extChartAt (𝓡 4) c).target,
        Φ y (formInChartB (𝓡 4) c a y) =
            oneFormCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y))
              (a ((extChartAt (𝓡 4) c).symm y)) ∧
          Ψ y (oneFormCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y))
              (a ((extChartAt (𝓡 4) c).symm y))) = formInChartB (𝓡 4) c a y := by
  set Λ := positiveFrameInChart g o c with hΛdef
  set ι := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E4) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv with hι
  set pre : (E4 →L[ℝ] E4) →L[ℝ] (E4 →L[ℝ] ℝ) →L[ℝ] (E4 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E4 E4 ℝ).flip with hpre
  have hΛ : ContDiffOn ℝ ∞ Λ (extChartAt (𝓡 4) c).target := contDiffOn_positiveFrameInChart c
  have hp : ContDiffOn ℝ ∞ (fun y => pre (Λ y)) (extChartAt (𝓡 4) c).target :=
    contDiffOn_const.clm_apply hΛ
  have hinv : ContDiffOn ℝ ∞ (fun y => (Λ y).inverse) (extChartAt (𝓡 4) c).target := fun y hy =>
    (isInvertible_positiveFrameInChart hy).contDiffAt_map_inverse.comp_contDiffWithinAt
      (f := Λ) y (hΛ y hy)
  have hq : ContDiffOn ℝ ∞ (fun y => pre (Λ y).inverse) (extChartAt (𝓡 4) c).target :=
    contDiffOn_const.clm_apply hinv
  refine ⟨fun y => dualVec ∘L pre (Λ y) ∘L (ι.symm : _ →L[ℝ] _),
    fun y => (ι : _ →L[ℝ] _) ∘L pre (Λ y).inverse ∘L (innerSL ℝ (E := E4)),
    contDiffOn_const.clm_comp (hp.clm_comp contDiffOn_const),
    contDiffOn_const.clm_comp (hq.clm_comp contDiffOn_const), fun a y hy => ?_⟩
  have hw : ∀ v, Λ y ((Λ y).inverse v) = v := fun v =>
    ((isInvertible_positiveFrameInChart (g := g) (o := o) hy).inverse_apply_eq.1 rfl).symm
  have hread : ∀ k, oneFormCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y))
      (a ((extChartAt (𝓡 4) c).symm y)) k =
      formInChartB (𝓡 4) c a y ![Λ y (FormCoeff.stdBasis 4 k)] := fun k => by
    refine (oneFormCoeff_component _ _ k).trans ?_
    rw [positiveFrameMap_eq ((extChartAt (𝓡 4) c).map_target hy),
      (extChartAt (𝓡 4) c).right_inv hy, formInChart_apply]
    refine congrArg (a _) (funext fun i => ?_)
    fin_cases i
    rfl
  generalize oneFormCoeff (positiveFrameMap g o c ((extChartAt (𝓡 4) c).symm y))
    (a ((extChartAt (𝓡 4) c).symm y)) = r at hread ⊢
  generalize formInChartB (𝓡 4) c a y = β at hread ⊢
  have hval : ∀ u, ι.symm β u = β ![u] := fun u =>
    congrArg β (funext fun i => by fin_cases i; rfl)
  have hΦ : (dualVec ∘L pre (Λ y) ∘L (ι.symm : _ →L[ℝ] _)) β = r := by
    refine PiLp.ext fun k => ?_
    rw [hread, ← hval]
    exact dualVec_apply _ k
  refine ⟨hΦ, ContinuousAlternatingMap.ext fun v' => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, v' = ![v] := ⟨v' 0, funext fun i => by fin_cases i; rfl⟩
  rw [← hΦ]
  refine (inner_dualVec _ ((Λ y).inverse v)).trans ?_
  show ι.symm β (Λ y ((Λ y).inverse v)) = _
  rw [hw, hval]

/-- Over the cover the readings of one-forms and their components in the charts determine each
other through linear maps that are smooth in the point. -/
theorem exists_oneFormReading_change (c : S.Cover) :
    ∃ (Φ : E4 → (E4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E4) (Ψ : E4 → E4 →L[ℝ] E4 [⋀^Fin 1]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ Φ (extChartAt (𝓡 4) c).target ∧
      ContDiffOn ℝ ∞ Ψ (extChartAt (𝓡 4) c).target ∧
      ∀ a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ, ∀ y ∈ (extChartAt (𝓡 4) c).target,
        Φ y (formInChartB (𝓡 4) c.base a y) =
            S.oneFormCharts.reading c (fun x => a x.base) y ∧
          Ψ y (S.oneFormCharts.reading c (fun x => a x.base) y) =
            formInChartB (𝓡 4) c.base a y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := exists_oneFormCoeff_change g o c.base
  exact ⟨Φ, Ψ, hΦ.mono (Refined.extChartAt_target_subset c),
    hΨ.mono (Refined.extChartAt_target_subset c),
    fun a y hy => h a y (Refined.extChartAt_target_subset c hy)⟩

end Manifold.SpincStructureFour
