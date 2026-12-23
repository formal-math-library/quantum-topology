/-
Propagators on the interval cut in two halves.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.HalvesPropagator
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Propagators on the cut interval

The mixed interval glued from two mixed intervals, its step, and two changes of the step: at the
middle, and on the pairs whose second point is in the lower half.

## Main definitions

* `QuantisationTheory.CutInterval.cutInterval`: the gluing.
* `QuantisationTheory.CutInterval.changedStep`, `QuantisationTheory.CutInterval.upperStep`.
-/

noncomputable section

namespace QuantisationTheory.CutInterval

open scoped Manifold ContDiff
open Set Function Topology Manifold FieldTheoryResults.BVBFV
open _root_.BVBFV IntervalModel IntervalPropagator FieldTheoryResults.BVBFV.IntervalWitness

set_option maxSynthPendingDepth 3

local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- An interval cut in two, with the `A`-representation at the seam on the second half only. -/
def cutBetween (s₁ s₂ : Set Ends) (h₁ : Sum.inr 0 ∉ s₁) (h₂ : Sum.inl 0 ∈ s₂) :
    BoundaryGluing (interval s₁) (interval s₂) (interval (gluedPart s₁ s₂)) where
  S := EuclideanSpace ℝ (Fin 0)
  seamOrientation := Manifold.Orientation.euclidean 0
  seam₁ := Sum.inr
  seam₁_spec := ⟨ContMDiff.inr, IsEmbedding.inr, Manifold.Orientation.preserves_inr _ _,
    isClopen_range_inr, by rintro _ ⟨u, rfl⟩; rwa [Subsingleton.elim u 0]⟩
  seam₂ := Sum.inl
  seam₂_spec := ⟨ContMDiff.inl, IsEmbedding.inl, by
      have h := Manifold.Orientation.preserves_inl (Manifold.Orientation.euclidean 0)
        (-Manifold.Orientation.euclidean 0)
      intro x
      obtain ⟨A, hA, hA'⟩ := h x
      exact ⟨A, hA, hA'.trans (neg_neg _).symm⟩,
    isClopen_range_inl, by rintro _ ⟨u, rfl⟩; rwa [Subsingleton.elim u 0]⟩
  seam := fun _ => middle
  fold := Sum.elim lower upper
  isCutAlong := isCutAlong_halves
  preserves_fold := (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨preserves_halfMap 0 ⟨le_rfl, by norm_num⟩, preserves_halfMap (1 / 2) ⟨by norm_num, le_rfl⟩⟩
  outer := outerEnds
  outer_spec := by
    refine ⟨(ContMDiff.inl (M := Ends) (M' := Ends)).comp (ContMDiff.inl
      (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0))) |>.sumElim
      ((ContMDiff.inr (M := Ends) (M' := Ends)).comp (ContMDiff.inr
        (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0)))), ?_, ?_, ?_, rfl⟩
    · rintro (u | u) (v | v) h
      all_goals first
        | exact congrArg _ (Subsingleton.elim u v)
        | exact absurd h (by simp [outerEnds])
    · ext x
      constructor
      · rintro ⟨u | u, rfl⟩
        · exact Or.inl ⟨Sum.inl u, fun ⟨_, h⟩ => (nomatch h), rfl⟩
        · exact Or.inr ⟨Sum.inr u, fun ⟨_, h⟩ => (nomatch h), rfl⟩
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> rcases e with u | u
        · exact ⟨Sum.inl u, rfl⟩
        · exact absurd ⟨u, rfl⟩ he
        · exact absurd ⟨u, rfl⟩ he
        · exact ⟨Sum.inr u, rfl⟩
    · rintro (u | u)
      · exact lower_zero.symm
      · exact upper_one.symm

/-- The mixed interval cut in two mixed intervals, `A` at the left of each. -/
abbrev cutInterval :
    BoundaryGluing (interval leftEnd) (interval leftEnd)
      (interval (gluedPart leftEnd leftEnd)) :=
  cutBetween leftEnd leftEnd (fun ⟨_, hv⟩ => Sum.inl_ne_inr hv) ⟨0, rfl⟩

/-- The minimal data of the mixed interval, with the step as propagator. -/
abbrev halfData : ResidualSpace (interval leftEnd) :=
  ResidualSpace.ofBases acyclicBases

/-- The step of the glued interval. -/
abbrev gluedStep : (interval (gluedPart leftEnd leftEnd)).PairForm 0 :=
  kernel _ 0 0 0

open Classical in
/-- The step changed where the first point is in the middle. -/
def changedStep : (interval (gluedPart leftEnd leftEnd)).PairForm 0 := fun z =>
  if z.1 = middle then 0 else gluedStep z

/-- The step of the glued interval, removed where the second point is in the lower half. -/
def upperStep : (interval (gluedPart leftEnd leftEnd)).PairForm 0 := fun z =>
  if ((show unitInterval from z.2) : ℝ) < 1 / 2 then 0 else gluedStep z

end QuantisationTheory.CutInterval

end
