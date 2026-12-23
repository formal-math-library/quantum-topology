/-
The free linearised monopole equations on test fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.LinePaths

/-!
# The free equations on test fields

The linearised monopole equations at the zero pair without the perturbation are a differential
operator `L` over the cylinder.  Let `R` be the inverse of `L + β` for a constant term `β` of order
zero.  On test fields everything is explicit: `R (L V + β V) = V`, and the fields `L V + β V` are
dense.  So it is enough to compare operators on test fields.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.coeFn_squarePath`: test fields as functions of the time.
* `FurtherProofs.MonopoleKnot.SliceDatum.fibreMul_squarePath`: their multiples.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_line_eq`: **the free equations.**
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_denseRange`: **there are sufficiently many test
  fields.**
-/

open FarTopology.InstantonClosed (FrameFields)
open FloerAnalysis (fibreMul coeFn_fibreMul)
open MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.VortexSurface Set UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Multiples of functions which are known almost everywhere. -/
theorem fibreMul_eq_of_ae {γ : ℝ →ᵇ H →L[ℝ] H} {f g : SquarePaths H} {x y : ℝ → H}
    (hf : f =ᵐ[volume] x) (hg : g =ᵐ[volume] y) (h : ∀ t, γ t (x t) = y t) :
    fibreMul volume 2 γ f = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul γ f, hf, hg] with t h1 h2 h3
  rw [h1, h2, h3, h]

/-- The equation without a constant term. -/
private theorem eq_add_fibreMul {R : PathOperator H} {β : H →L[ℝ] H} {f l p : SquarePaths H}
    (hp : R f = p) (hl : greenOperator R (0 - .const ℝ β) f = l) :
    f = l + fibreMul volume 2 (.const ℝ β) p := by
  rw [← hl, ← hp, zero_sub]
  change f = f + fibreMul volume 2 (-.const ℝ β) (R f) + _
  rw [map_neg, neg_apply, neg_add_cancel_right]

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
include hV

/-- Test fields are paths of smooth sections over the slice. -/
theorem exists_frameFields :
    ∃ v : ℝ → FrameFields D.isLocalFrameOn SpinorPair, ∀ t y, v t y = V t y :=
  ⟨fun t => .mk D.isLocalFrameOn (V t) (IsSmoothFunctionFamily.contMDiff hV.1 t), fun _ _ => rfl⟩

/-- The values of test fields on the slices. -/
private theorem path_slicePair {v : FrameFields D.isLocalFrameOn SpinorPair} {t : ℝ}
    (hv : ∀ y, v y = V t y) : (isSmooth_slicePair hV).path t = D.sectionEquiv v := by
  obtain ⟨L, hL, hL'⟩ := D.exists_section_isometry
  refine DFunLike.ext _ _ fun y => ?_
  rw [hL', hv]
  exact hL V (t, y)

/-- **Test fields** as functions of the time. -/
theorem coeFn_squarePath {v : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hv : ∀ t y, v t y = V t y) : D.squarePath V =ᵐ[volume] fun t =>
      (D.sectionEquiv (v t) : Completion (SmoothSection D.pairs)) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine ((isSmooth_slicePair hV).coeFn_sliceEquiv ?_).trans (.of_forall fun t =>
    congrArg _ (path_slicePair hV (hv t)))
  filter_upwards [coeFn_pairLp (D.quaternionLp V), (coeFn_quaternionLp hU
    (IsTestField.isCompactPath hV)).trans (.of_eq (quaternionPath_eq hU V).symm)] with p h1 h2
  exact h1.trans (congrArg slicePair h2)

/-- Sums of test fields. -/
theorem squarePath_add {W : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W) :
    D.squarePath (fun t y => V t y + W t y) = D.squarePath V + D.squarePath W :=
  (congrArg D.paths (quaternionLp_add (IsTestField.isCompactPath hV)
    (IsTestField.isCompactPath hW))).trans (map_add D.paths _ _)

section Multiples

variable {A : ℝ → D.Slice → SpinorPair →L[ℝ] SpinorPair}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
    fun p : ℝ × D.Slice => A p.1 p.2)
include hA

/-- Multiples of test fields are test fields. -/
theorem isTestField_clm_apply : IsTestField univ fun t y => A t y (V t y) :=
  hV.of_eq_zero (hA.clm_apply hV.1) fun t y h => by rw [h, map_zero]

/-- **Multiples of test fields** by a bounded field of linear maps. -/
theorem fibreMul_squarePath {E : ℝ →ᵇ C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hE : ∀ t y, E t y = A t y) :
    fibreMul volume 2 (D.fieldTerm.compLeftContinuousBounded ℝ E) (D.squarePath V) =
      D.squarePath fun t y => A t y (V t y) := by
  have hW := isTestField_clm_apply hV hA
  exact (exists_frameFields hV).elim fun v hv => (exists_frameFields hW).elim fun w hw =>
    fibreMul_eq_of_ae (coeFn_squarePath hV hv) (coeFn_squarePath hW hw) fun t =>
      fieldTerm_coe fun y => by rw [hw, hv, hE]

end Multiples

section Free

/-- The derivative in the time from the free equations. -/
private theorem add_freeOperator_apply
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)} {t : ℝ}
    {v w : FrameFields D.isLocalFrameOn SpinorPair} (hv : ∀ y, v y = V t y)
    (hw : ∀ y, w y = pathHessian D.isLocalFrameOn D.field 1 0 0 V t y) (y : D.Slice) :
    (w + freeOperator hn v) y = deriv (fun s => V s y) t := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := pathHessian_one_eq hn isSmoothMap_zero rfl (z := fun _ => 0) (t := t) h0
    (IsSmoothFunctionFamily.contMDiff hV.1 t) y
  have h2 : (fun (t : ℝ) (y : D.Slice) => imQ ((0 : MonopoleFloer.Field D.Slice).1 y)) = 0 :=
    funext₂ fun _ _ => map_zero imQCLM
  have h3 : V t = ⇑v := funext fun y => (hv y).symm
  have h4 : (w + freeOperator hn v) y = w y - sliceOperator hn isSmoothMap_zero h0 v y := by
    rw [freeOperator, LinearMap.neg_apply, ← sub_eq_add_neg]
    rfl
  rw [h2, h3] at h1
  rw [h4, hw, sub_eq_iff_eq_add]
  exact h1

/-- The free equations on the slices. -/
private theorem path_deriv_add_operator {t : ℝ} {w : FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ y, w y = pathHessian D.isLocalFrameOn D.field 1 0 0 V t y) :
    (isSmooth_slicePair hV).cylinder_deriv_zero.path t +
      D.isParallelSymbol_slicePairSymbol.operator ((isSmooth_slicePair hV).path t) =
        D.sectionEquiv w := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨L, hL, hL'⟩ := D.exists_section_isometry
  let v : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk D.isLocalFrameOn (V t) (IsSmoothFunctionFamily.contMDiff hV.1 t)
  have h1 : (isSmooth_slicePair hV).cylinder_deriv_zero.path t =
      D.sectionEquiv (w + freeOperator hn v) := DFunLike.ext _ _ fun y => by
    rw [hL', add_freeOperator_apply hV (fun _ => rfl) hw]
    exact deriv_path_apply hL hV t y
  rw [h1, path_slicePair hV (v := v) fun _ => rfl, map_add, sectionEquiv_freeOperator,
    neg_add_cancel_right]

/-- The free equations as functions of the time. -/
private theorem coeFn_paths_line {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.quaternionPath V))
    {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ t y, w t y = pathHessian D.isLocalFrameOn D.field 1 0 0 V t y) :
    D.paths (D.line 0 J) =ᵐ[volume] fun t =>
      (D.sectionEquiv (w t) : Completion (SmoothSection D.pairs)) := by
  have h1 := D.isParallelSymbol_slicePairSymbol.coeFn_sliceEquiv_evolution (B := 0)
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (isJet_pairJets hJ)
  have h2 : D.paths (D.line 0 J) = D.pairs.sliceEquiv (D.pairs.evolution slicePairSymbol 0
    (D.pairJets J)) := congrArg D.pairs.sliceEquiv (evolution_pairJets 0 J).symm
  have h3 (t : ℝ) := congrArg (fun v : SmoothSection D.pairs => (v : Completion
    (SmoothSection D.pairs))) (path_deriv_add_operator hV (hw t))
  rw [h2]
  exact h1.trans (.of_eq (funext fun t => (add_zero _).trans (h3 t)))

/-- **The free equations** on test fields. -/
theorem exists_line_eq : ∃ J : D.spinc.pairs.jets, D.spinc.pairs.jetValue J = D.quaternionLp V ∧
    D.line 0 J = D.quaternionLp (pathHessian D.isLocalFrameOn D.field 1 0 0 V) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  obtain ⟨h1, h2⟩ := isSmooth_section hU hV
  obtain ⟨J, hJ⟩ := h1.exists_isJet h2
  rw [← quaternionPath_eq hU] at hJ
  refine ⟨J, Lp.ext (hJ.fst_ae_eq.trans ((coeFn_quaternionLp hU
    (IsTestField.isCompactPath hV)).trans (.of_eq (quaternionPath_eq hU V).symm)).symm), ?_⟩
  have hL := IsTestField.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
    (A := 0) (φ := 0) contMDiff_const contMDiff_const hV 1
  let w (t : ℝ) : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk D.isLocalFrameOn _ (IsSmoothFunctionFamily.contMDiff hL.1 t)
  exact D.paths.injective (Lp.ext ((coeFn_paths_line hV hJ (w := w) fun _ _ => rfl).trans
    (coeFn_squarePath hL (v := w) fun _ _ => rfl).symm))

end Free

omit hV

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
include hβ

/-- The free equations on paths. -/
private theorem exists_greenOperator_eq (hV : IsTestField univ V) :
    ∃ f, D.green β f = D.squarePath V ∧ greenOperator (D.green β) (0 - .const ℝ β) f =
      D.squarePath (pathHessian D.isLocalFrameOn D.field 1 0 0 V) := by
  obtain ⟨J, hJ, hJ'⟩ := exists_line_eq hV
  exact ⟨_, (green_paths hβ J).trans (congrArg D.paths hJ),
    (greenOperator_green hβ 0 J).trans (congrArg D.paths hJ')⟩

/-- **There are sufficiently many test fields** for the free equations with a constant term. -/
theorem exists_denseRange : ∃ f : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V} →
    SquarePaths (Completion (SmoothSection D.pairs)), DenseRange f ∧
      (∀ V, D.green β (f V) = D.squarePath V) ∧
      ∀ V, f V = D.squarePath (pathHessian D.isLocalFrameOn D.field 1 0 0 V) +
        fibreMul volume 2 (.const ℝ β) (D.squarePath V) := by
  choose f hf hf' using fun V : {V : ℝ → D.Slice → SpinorPair // IsTestField univ V} =>
    exists_greenOperator_eq hβ V.2
  refine ⟨f, (dense_green hβ).mono ?_, hf, fun V => eq_add_fibreMul (hf V) (hf' V)⟩
  rintro g ⟨V, hV, hg⟩
  exact ⟨⟨V, hV⟩, injective_green hβ ((hf ⟨V, hV⟩).trans hg.symm)⟩

end MonopoleKnot.SliceDatum

end FurtherProofs
