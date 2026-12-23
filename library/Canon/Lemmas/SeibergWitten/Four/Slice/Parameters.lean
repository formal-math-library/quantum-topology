/-
Perturbations as constants of the equations on the slice.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Convergence
import Canon.Lemmas.SeibergWitten.Four.Slice.Equation
import Canon.Lemmas.SeibergWitten.Four.Slice.SelfDualReadings
import Canon.Lemmas.SpectralFlow.RegularScale.Generic

/-!
# The perturbations on the slice

A smooth self-dual form `η` changes the constant of the equations on the slice by `-η`, placed
among the self-dual forms.  This change is linear, lies in the equations, and is continuous in
every order of the scale for the smooth topology on the forms.

## Main definitions

* `Manifold.SpincStructureFour.perturbation`: the change of the constant.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.continuous_embed_perturbation`: continuity in
  every order.
* `Manifold.SpincStructureFour.DeterminantConnection.continuous_translation_perturbation`: the
  continuity asked of proper pieces.
-/

open Module Set Filter MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

private abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- A self-dual perturbation as a change of the constant of the equations. -/
def perturbation : SelfDualForms g o →ₗ[ℝ] S.sliceCharts.sections where
  toFun η := -S.sliceValue 0 η.isSmooth η.isSelfDual
  map_add' η η' := by
    refine Subtype.ext (funext fun x => ?_)
    show -(((0, 0), (0, (SelfDualForms.form (η + η') x.base, 0))) : S.SliceFibre x) =
      -(((0, 0), (0, (SelfDualForms.form η x.base, 0))) : S.SliceFibre x) +
        -(((0, 0), (0, (SelfDualForms.form η' x.base, 0))) : S.SliceFibre x)
    rw [map_add, Pi.add_apply, ← neg_add]
    simp only [Prod.mk_add_mk, add_zero]
  map_smul' r η := by
    refine Subtype.ext (funext fun x => ?_)
    show -(((0, 0), (0, (SelfDualForms.form (r • η) x.base, 0))) : S.SliceFibre x) =
      r • -(((0, 0), (0, (SelfDualForms.form η x.base, 0))) : S.SliceFibre x)
    rw [map_smul, Pi.smul_apply, smul_neg]
    simp only [Prod.smul_mk, smul_zero]

/-- The value of the change of the constant. -/
theorem perturbation_apply (η : SelfDualForms g o) :
    S.perturbation η = -S.sliceValue 0 η.isSmooth η.isSelfDual :=
  rfl

/-- The changes of the constant lie among the values of the equations. -/
theorem fstGrading_perturbation (η : SelfDualForms g o) :
    S.domainCharts.fstGrading S.codomainCharts (S.perturbation η) = 0 := by
  refine (map_neg (S.domainCharts.fstGrading S.codomainCharts)
    (S.sliceValue 0 η.isSmooth η.isSelfDual)).trans ?_
  exact neg_eq_zero.2 (S.fstGrading_sliceValue 0 η.isSmooth η.isSelfDual)

variable [T2Space M] [CompactSpace M]

/-- The changes of the constant are orthogonal to the constant functions. -/
theorem inner_constSection_perturbation (η : SelfDualForms g o) :
    ⟪S.constSection, S.perturbation η⟫ = 0 := by
  rw [perturbation_apply, inner_neg_right, inner_constSection_sliceValue, neg_zero]

namespace DeterminantConnection

variable {S} (A : DeterminantConnection S)

/-- **The change of the constant is continuous in every order.** -/
theorem continuous_embed_perturbation (k : ℕ) :
    Continuous fun η => A.solvable_sliceOperator.embed k (S.perturbation η) := by
  refine continuous_iff_continuousAt.2 fun η => ?_
  refine A.isDirac_sliceOperator.tendsto_embed_of_read (l := 𝓝 η) (u := fun ζ => S.perturbation ζ)
    (fun c y hy => ?_) k
  have hzero : ∀ (z : S.Cover), (S.plusCharts.coord (c : S.Cover) z 0 : C2) = 0 ∧
      S.oneFormCharts.coord (c : S.Cover) z 0 = 0 ∧ (S.minusCharts.coord (c : S.Cover) z 0 : C2) = 0 :=
    fun z => ⟨map_zero _, map_zero _, map_zero _⟩
  let ι : E4 →L[ℝ] WithLp 2 (WithLp 2 (C2 × E4) × WithLp 2 (C2 × E4)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (C2 × E4))
        (WithLp 2 (C2 × E4))).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (WithLp 2 (C2 × E4)) (WithLp 2 (C2 × E4)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ C2 E4).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ C2 E4
  have hread : ∀ (ζ : SelfDualForms g o) (z : E4),
      S.sliceCharts.reading (c : S.Cover) (S.perturbation ζ).1 z =
        -ι (S.selfDualCharts.reading (c : S.Cover)
          (fun x => (ζ.form x.base, (0 : ℝ))) z) := fun ζ z => by
    set x := (extChartAt (𝓡 4) (c : S.Cover)).symm z
    refine (map_neg (S.sliceCharts.coord (c : S.Cover) x) _).trans (congrArg Neg.neg ?_)
    show WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord (c : S.Cover) x 0,
        S.oneFormCharts.coord (c : S.Cover) x 0),
      WithLp.toLp 2 (S.minusCharts.coord (c : S.Cover) x 0,
        S.selfDualCharts.coord (c : S.Cover) x (ζ.form x.base, 0))) = _
    rw [(hzero x).1, (hzero x).2.1, (hzero x).2.2, Prod.mk_zero_zero, WithLp.toLp_zero]
    rfl
  have h := (S.tendstoNear_selfDualReading (c : S.Cover) (tendsto_id (x := 𝓝 η)) hy).comp
    isOpen_univ ((-ι).contDiff.contDiffOn (s := univ)) (mem_univ _)
  exact h.congr (univ_mem (f := 𝓝 y)) (Eventually.of_forall fun ζ z _ => hread ζ z)
    fun z _ => hread η z

/-- The changes of the constant lie in the equations. -/
theorem sliceEquation_Q_perturbation {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ) (η : SelfDualForms g o) :
    (A.sliceEquation hξ hsd).Q (S.perturbation η) = S.perturbation η := by
  simp [sliceEquation, SpectralFlow.SolvableOperator.gradedEquation,
    SpectralFlow.SolvableOperator.lineProjection_apply, S.fstGrading_perturbation,
    S.inner_constSection_perturbation]

/-- **The change of the constant is continuous in the equations of every order.** -/
theorem continuous_translation_perturbation
    {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ) (k : ℕ) :
    Continuous fun η => (A.sliceEquation hξ hsd).translation k (S.perturbation η) :=
  continuous_induced_rng.2 <| (A.continuous_embed_perturbation k).congr fun η =>
    congrArg (A.solvable_sliceOperator.embed k) (A.sliceEquation_Q_perturbation hξ hsd η).symm

end DeterminantConnection

end Manifold.SpincStructureFour
