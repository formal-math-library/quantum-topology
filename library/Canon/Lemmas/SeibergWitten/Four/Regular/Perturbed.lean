/-
Generic self-dual perturbations make every irreducible solution on the slice regular.
-/
import Canon.Lemmas.SeibergWitten.Four.Regular.Generic
import Canon.Lemmas.SeibergWitten.Four.Regular.Phase
import Canon.Lemmas.SeibergWitten.Four.Slice.Parameters
import Canon.Lemmas.SpectralFlow.RegularScale.PhaseFibres

/-!
# Regular perturbations

The equations perturbed by `η` are the equations of the constant `ξ - η`, and regularity does not
depend on the constant.  So for a dense set of smooth self-dual `η` all irreducible solutions of
the equations of `ξ - η` are regular; at such a solution the index is positive, as the phases
move it.

## Main results

* `DeterminantConnection.dense_setOf_forall_isRegularAt_sub`: density.
* `DeterminantConnection.index_pos_of_isRegularAt`: the index is positive.
-/

open Module Set Filter Matrix MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The difference of self-dual forms is self-dual. -/
theorem isSelfDual_sub_form {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hsd : IsSelfDual g o ξ) (η : SelfDualForms g o) : IsSelfDual g o (ξ - η.form) :=
  (map_sub (hodgeStar g o 2) ξ η.form).trans (congrArg₂ (· - ·) hsd η.isSelfDual)

namespace DeterminantConnection

variable [T2Space M] [CompactSpace M] (A : DeterminantConnection S)
  {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hξ : IsSmoothForm (𝓡 4) ξ) (hsd : IsSelfDual g o ξ)

/-- The perturbation moves the constant `ξ` to `ξ - η`. -/
theorem translate_perturbation_src (η : SelfDualForms g o) :
    ((A.sliceEquation hξ hsd).translate (S.perturbation η)).src =
      (A.sliceEquation (hξ.sub η.isSmooth) (isSelfDual_sub_form hsd η)).src := by
  have h : ((A.sliceEquation hξ hsd).translate (S.perturbation η)).src =
      (A.sliceEquation hξ hsd).src + S.perturbation η :=
    congrArg ((A.sliceEquation hξ hsd).src + ·) (A.sliceEquation_Q_perturbation hξ hsd η)
  rw [h]
  refine Subtype.ext (funext fun x => ?_)
  show (((0, 0), (0, (ξ x.base, 0))) : S.SliceFibre x) +
      -(((0, 0), (0, (η.form x.base, 0))) : S.SliceFibre x) =
    (((0, 0), (0, ((ξ - η.form) x.base, 0))) : S.SliceFibre x)
  simp [sub_eq_add_neg]

/-- **Generic perturbations.**  If solutions bounded in square mean over convergent perturbations
subconverge in order four, then for a dense set of smooth self-dual forms `η` every solution of
the equations of `ξ - η` with spinor not identically zero is regular. -/
theorem dense_setOf_forall_isRegularAt_sub [PreconnectedSpace M]
    (hcompact : ∀ (R : ℝ) (η : ℕ → SelfDualForms g o) (η₀ : SelfDualForms g o)
      (p : ℕ → S.sliceCharts.sections), Tendsto η atTop (𝓝 η₀) →
      (∀ n, (A.sliceEquation hξ hsd).P (p n) = p n ∧ ‖p n‖ ≤ R ∧
        A.sliceOperator (p n) + A.sliceQuad (p n) (p n) +
          (A.sliceEquation (hξ.sub (η n).isSmooth) (isSelfDual_sub_form hsd (η n))).src = 0) →
      ∃ (φ : ℕ → ℕ) (p₀ : S.sliceCharts.sections), StrictMono φ ∧
        Tendsto (fun n => A.solvable_sliceOperator.embed 4 (p (φ n))) atTop
          (𝓝 (A.solvable_sliceOperator.embed 4 p₀))) :
    Dense {η : SelfDualForms g o | ∀ p, (A.sliceEquation hξ hsd).P p = p →
      (∃ x, (S.sliceSpinor p).1 x ≠ 0) → A.sliceOperator p + A.sliceQuad p p +
          (A.sliceEquation (hξ.sub η.isSmooth) (isSelfDual_sub_form hsd η)).src = 0 →
        (A.sliceEquation hξ hsd).IsRegularAt p} := by
  have hsrc : ∀ (η : SelfDualForms g o) (p : S.sliceCharts.sections),
      A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
          ((A.sliceEquation hξ hsd).translate (S.perturbation η)).src =
        A.sliceOperator p + A.sliceQuad p p +
          (A.sliceEquation (hξ.sub η.isSmooth) (isSelfDual_sub_form hsd η)).src := fun η p =>
    congrArg (fun r => A.sliceOperator p + A.sliceQuad p p + r)
      (A.translate_perturbation_src hξ hsd η)
  refine (A.dense_setOf_forall_isRegularAt hξ hsd S.perturbation (fun η x => ?_)
    (fun β hβ hβs => ?_) (A.continuous_translation_perturbation hξ hsd 3)
    fun R η η₀ p hη hp => hcompact R η η₀ p hη fun n =>
      ⟨(hp n).1, (hp n).2.1, (hsrc (η n) (p n)).symm.trans (hp n).2.2⟩).mono
    fun η hη => ?_
  · show -(0 : Fin 2 → ℂ) = 0
    exact neg_zero
  · let ζ : SelfDualForms g o := (⟨β, hβ, hβs⟩ : selfDualFormsSubmodule g o)
    refine ⟨-ζ, ?_⟩
    rw [map_neg, perturbation_apply, neg_neg]
    rfl
  · intro p hp hne h0
    exact hη p hp hne ((hsrc η p).trans h0)

/-- A solution with spinor not identically zero is moved by the phases in order four. -/
theorem phaseOperator_point_ne_zero {p : S.sliceCharts.sections}
    (hp : (A.sliceEquation hξ hsd).P p = p) (hne : ∃ x, (S.sliceSpinor p).1 x ≠ 0) :
    A.phaseOperator hξ hsd 3 ((A.sliceEquation hξ hsd).point hp) ≠ 0 := fun h => by
  obtain ⟨y, hy⟩ := hne
  exact hy (congrFun (congrArg Subtype.val
    ((A.phaseOperator_eq_zero_iff hξ hsd (m := 3) (p := p) rfl).1 h)) y)

/-- **The index is positive** at a regular solution with spinor not identically zero. -/
theorem index_pos_of_isRegularAt {p : S.sliceCharts.sections}
    (hp : (A.sliceEquation hξ hsd).P p = p) (hne : ∃ x, (S.sliceSpinor p).1 x ≠ 0)
    (h0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p +
      (A.sliceEquation hξ hsd).src = 0)
    (hreg : (A.sliceEquation hξ hsd).IsRegularAt p) :
    (0 : ℤ) < (finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
        LinearMap.range (A.sliceEquation hξ hsd).P) : ℤ) -
      finrank ℝ ↥(LinearMap.ker A.sliceOperator ⊓
        LinearMap.range (A.sliceEquation hξ hsd).Q) :=
  have hx := A.phaseOperator_point_ne_zero hξ hsd hp hne
  (A.sliceEquation hξ hsd).index_pos_of_invariant (A.phaseOperator hξ hsd 3) hx
    (fun c hc => (A.eqMap_rotatePhase hξ hsd le_rfl _ hx
      ((A.sliceEquation hξ hsd).eqMap_point hp h0) c hc).2)
    (((A.sliceEquation hξ hsd).surjective_iff_isRegularAt le_rfl hp rfl).2 hreg)

end DeterminantConnection

end Manifold.SpincStructureFour
