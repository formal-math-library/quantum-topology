/-
Forms divisible by a relative scale up to its differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Piece
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.BlowupPull
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FrontWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ScaleFactor

/-!
# Forms divisible by a relative scale up to its differential

Let `t` be the relative scale of a cluster on the compactified configurations.  The forms
`t η₀ + dt ∧ η₁`, with smooth `η₀` and `η₁`, keep this shape under products with the one-forms
`θ + t⁻¹ w dt`, which have a pole where `t` vanishes.

## Main definitions

* `QuantisationTheory.BVBFV.IsRatioForm`: these forms.

## Main results

* `QuantisationTheory.BVBFV.IsRatioForm.frontWedge_pole`: products with a pole.
* `QuantisationTheory.BVBFV.IsRatioForm.pointsPullback`: forgetting a point.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m l q k D : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- Sums of products of a relative scale, or of its differential in front, with pull-backs of forms
smooth on `O`, at the configurations in `O`. -/
inductive IsRatioForm (ε : N → EuclideanSpace ℝ (Fin D)) (o : Option (Finset (Fin m)))
    (S : Finset (Fin m)) (O : Set (BlowupSpace D m)) :
    ∀ {q : ℕ}, ((Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) → Prop
  /-- A multiple of the relative scale. -/
  | smul {q : ℕ} {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ} :
      ContDiffOn ℝ ∞ η O → IsRatioForm ε o S O fun y => ratioAt ε o S y • blowupPull ε η y
  /-- A product with its differential. -/
  | wedge {q : ℕ} {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ} :
      ContDiffOn ℝ ∞ η O →
        IsRatioForm ε o S O fun y => oneWedge (ratioDeriv ε o S y) (blowupPull ε η y)
  /-- A sum. -/
  | add {q : ℕ} {ξ ξ' : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} :
      IsRatioForm ε o S O ξ → IsRatioForm ε o S O ξ' → IsRatioForm ε o S O fun y => ξ y + ξ' y
  /-- The same form at configurations in `O`. -/
  | congr {q : ℕ} {ξ ξ' : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} :
      (∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → ξ' y = ξ y) → IsRatioForm ε o S O ξ →
        IsRatioForm ε o S O ξ'

variable {ε : N → EuclideanSpace ℝ (Fin D)} {o : Option (Finset (Fin m))} {S : Finset (Fin m)}
  {O : Set (BlowupSpace D m)}

omit [TopologicalSpace N] in
/-- Relative scales of configurations are positive. -/
theorem ratioAt_pos (hε : Injective ε) (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T) {y : Fin m → N}
    (hy : Injective y) : 0 < ratioAt ε o S y := by
  rw [ratioAt, scaleRatio_blowupMap hS ho (hε.comp hy)]
  exact div_pos (clusterScale_pos hS (hε.comp hy))
    (unitScale_pos (fun T hT => hS.trans_le (Finset.card_le_card (ho T hT))) (hε.comp hy))

/-- The same shape on smaller sets. -/
theorem IsRatioForm.mono {O' : Set (BlowupSpace D m)} (hO : O' ⊆ O)
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S O ξ) :
    IsRatioForm ε o S O' ξ := by
  induction hξ with
  | smul hη => exact .smul (hη.mono hO)
  | wedge hη => exact .wedge (hη.mono hO)
  | add _ _ h h' => exact .add h h'
  | congr he _ h => exact .congr (fun y hy hyO => he y hy (hO hyO)) h

/-- Multiples by smooth functions. -/
theorem IsRatioForm.mul {R : BlowupSpace D m → ℝ} (hR : ContDiffOn ℝ ∞ R O)
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S O ξ) :
    IsRatioForm ε o S O fun y => R (blowupMap (ε ∘ y)) • ξ y := by
  induction hξ with
  | @smul q η hη =>
    refine .congr (fun y _ _ => ?_) (.smul (hR.smul hη))
    exact smul_comm _ _ _
  | @wedge q η hη =>
    refine .congr (fun y _ _ => ?_) (.wedge (hR.smul hη))
    exact (oneWedge_smul_right _ _ _).symm
  | add _ _ h h' => exact .congr (fun y _ _ => smul_add _ _ _) (.add h h')
  | congr he _ h => exact .congr (fun y hy hO => by rw [he y hy hO]) h

/-- Cut off in `O` these forms are of the same shape everywhere. -/
theorem IsRatioForm.cutoff (hO : IsOpen O) {χ : BlowupSpace D m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχO : tsupport χ ⊆ O) {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ}
    (hξ : IsRatioForm ε o S O ξ) :
    IsRatioForm ε o S univ fun y => χ (blowupMap (ε ∘ y)) • ξ y := by
  have key : ∀ {q : ℕ} {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ},
      ContDiffOn ℝ ∞ η O → ContDiffOn ℝ ∞ (fun z => χ z • η z) univ := fun hη =>
    (contDiff_of_tsupport_subset hO (hχ.contDiffOn.smul hη)
      ((tsupport_smul_subset_left _ _).trans hχO)).contDiffOn
  induction hξ with
  | @smul q η hη => exact .congr (fun y _ _ => smul_comm _ _ _) (.smul (key hη))
  | @wedge q η hη => exact .congr (fun y _ _ => (oneWedge_smul_right _ _ _).symm) (.wedge (key hη))
  | add _ _ h h' => exact .congr (fun y _ _ => smul_add _ _ _) (.add h h')
  | congr he _ h =>
    refine .congr (fun y hy _ => ?_) h
    by_cases hyO : blowupMap (ε ∘ y) ∈ O
    · rw [he y hy hyO]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hyO (hχO h), zero_smul, zero_smul]

/-- **Products with a pole.** The product with `θ + t⁻¹ w dt` has the same shape. -/
theorem IsRatioForm.oneWedge_pole (ht : ∀ y, Injective y → ratioAt ε o S y ≠ 0)
    {θ : BlowupSpace D m → BlowupSpace D m →L[ℝ] ℝ} (hθ : ContDiffOn ℝ ∞ θ O)
    {w : BlowupSpace D m → ℝ} (hw : ContDiffOn ℝ ∞ w O)
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S O ξ) :
    IsRatioForm ε o S O fun y => oneWedge ((θ (blowupMap (ε ∘ y))).comp (blowupTangent ε y) +
      ((ratioAt ε o S y)⁻¹ * w (blowupMap (ε ∘ y))) • ratioDeriv ε o S y) (ξ y) := by
  have hpull : ∀ {q : ℕ} (η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) (y : Fin m → N),
      oneWedge ((θ (blowupMap (ε ∘ y))).comp (blowupTangent (n := n) ε y)) (blowupPull ε η y) =
        blowupPull ε (fun z => oneWedge (θ z) (η z)) y := fun η y =>
    (oneWedge_compContinuousLinearMap _ _ _).symm
  induction hξ with
  | @smul q η hη =>
    refine .congr (fun y hy _ => ?_)
      (.add (.smul (contDiff_oneWedge.comp_contDiffOn (hθ.prodMk hη))) (.wedge (hw.smul hη)))
    rw [oneWedge_smul_right, oneWedge_add_left, oneWedge_smul_left, hpull, smul_add, smul_smul,
      mul_inv_cancel_left₀ (ht y hy)]
    exact congrArg _ (oneWedge_smul_right _ _ _).symm
  | @wedge q η hη =>
    refine .congr (fun y hy _ => ?_)
      (.wedge ((contDiff_oneWedge.comp_contDiffOn (hθ.prodMk hη)).const_smul (-1 : ℝ)))
    rw [oneWedge_add_left, oneWedge_smul_left, oneWedge_self, smul_zero, add_zero, oneWedge_comm,
      hpull, ← neg_one_smul ℝ]
    exact (oneWedge_smul_right _ _ _).symm
  | add _ _ h h' => exact .congr (fun y _ _ => oneWedge_add_right _ _ _) (.add h h')
  | congr he _ h => exact .congr (fun y hy hO => by rw [he y hy hO]) h

/-- **Several products with a pole.** -/
theorem IsRatioForm.frontWedge_pole (ht : ∀ y, Injective y → ratioAt ε o S y ≠ 0)
    {θ : Fin k → BlowupSpace D m → BlowupSpace D m →L[ℝ] ℝ} (hθ : ∀ i, ContDiffOn ℝ ∞ (θ i) O)
    {w : Fin k → BlowupSpace D m → ℝ} (hw : ∀ i, ContDiffOn ℝ ∞ (w i) O)
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S O ξ) :
    IsRatioForm ε o S O fun y => frontWedge (fun i =>
      (θ i (blowupMap (ε ∘ y))).comp (blowupTangent ε y) +
        ((ratioAt ε o S y)⁻¹ * w i (blowupMap (ε ∘ y))) • ratioDeriv ε o S y) (ξ y) := by
  induction k with
  | zero => exact hξ
  | succ k ih => exact (ih (fun i => hθ i.succ) fun i => hw i.succ).oneWedge_pole ht (hθ 0) (hw 0)

/-- **Forgetting points.** If the relative scale is on configurations of more points in `O` the
product of another one and a smooth function, the forms pull back to forms of this shape for that
one. -/
theorem IsRatioForm.pointsPullback [IsManifold (𝓡 n) ∞ N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    {φ : Fin m → Fin l} (hφ : Injective φ) {o' : Option (Finset (Fin l))} {S' : Finset (Fin l)}
    {O' : Set (BlowupSpace D l)} (hO' : IsOpen O') {a : BlowupSpace D l → ℝ}
    (ha : ContDiffOn ℝ ∞ a O')
    (h : ∀ y : Fin l → N, Injective y → blowupMap (ε ∘ y) ∈ O' →
      ratioAt ε o S (y ∘ φ) = ratioAt ε o' S' y * a (blowupMap (ε ∘ y)))
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S univ ξ) :
    IsRatioForm ε o' S' O' (pointsPullback φ ξ) := by
  have hη : ∀ {q : ℕ} {η : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ},
      ContDiffOn ℝ ∞ η univ → ContDiff ℝ ∞ fun z : BlowupSpace D l =>
        (η (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ) := fun hη =>
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (forgetPoints φ) :
      (BlowupSpace D m [⋀^Fin _]→L[ℝ] ℝ) →L[ℝ] _).contDiff.comp
      ((contDiffOn_univ.1 hη).comp (forgetPoints φ).contDiff)
  let P : PowerVector n l →L[ℝ] PowerVector n m :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ i)
  induction hξ with
  | @smul q η hηs =>
    set η' := fun z : BlowupSpace D l =>
      (η (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ)
    refine .congr (fun y hy hyO => ?_) (.smul (ha.smul (hη hηs).contDiffOn))
    refine Eq.trans ?_ (smul_smul (ratioAt ε o' S' y) (a (blowupMap (ε ∘ y)))
      (blowupPull (n := n) ε η' y)).symm
    rw [← h y hy hyO, ← pointsPullback_blowupPull hφ h₂ η hy]
    rfl
  | @wedge q η hηs =>
    set η' := fun z : BlowupSpace D l =>
      (η (forgetPoints φ z)).compContinuousLinearMap (forgetPoints φ)
    refine .congr (fun y hy hyO => ?_) (.add (.smul (contDiff_oneWedge.comp_contDiffOn
      ((ha.fderiv_of_isOpen hO' (by simp)).prodMk (hη hηs).contDiffOn)))
      (.wedge (ha.smul (hη hηs).contDiffOn)))
    have hder : (ratioDeriv (n := n) ε o S (y ∘ φ)).comp P =
        ratioAt ε o' S' y • (fderiv ℝ a (blowupMap (ε ∘ y))).comp (blowupTangent ε y) +
          a (blowupMap (ε ∘ y)) • ratioDeriv ε o' S' y := by
      have hF := ((contDiff_scaleRatio (D := D) o S).differentiable (by simp)
        (forgetPoints φ (blowupMap (ε ∘ y)))).hasFDerivAt.comp (blowupMap (ε ∘ y))
          (forgetPoints φ).hasFDerivAt
      have hF' := ((contDiff_scaleRatio (D := D) o' S').differentiable (by simp)
        (blowupMap (ε ∘ y))).hasFDerivAt.mul
          (((ha.contDiffAt (hO'.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt)
      have h3 := comp_blowupTangent_eq (n := n) h₁ h₂ h₁ h₂ hy hF hF' (hO'.mem_nhds hyO)
        fun y' hy' hyO' => by
          have h4 := h y' hy' hyO'
          rw [ratioAt, ← Function.comp_assoc, ← forgetPoints_blowupMap hφ] at h4
          exact h4
      refine Eq.trans ?_ (h3.trans ?_)
      · rw [ratioDeriv, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
          forgetPoints_comp_blowupTangent hφ (h₂.comp hy), ← Function.comp_assoc,
          forgetPoints_blowupMap hφ]
      · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.smul_comp]
        rfl
    refine (oneWedge_compContinuousLinearMap _ _ _).trans ?_
    rw [hder, oneWedge_add_left, oneWedge_smul_left, oneWedge_smul_left,
      show (blowupPull ε η (y ∘ φ)).compContinuousLinearMap P = blowupPull ε η' y from
        pointsPullback_blowupPull hφ h₂ η hy]
    exact congrArg₂ (· + ·) (congrArg _ (oneWedge_compContinuousLinearMap _ _ _).symm)
      (oneWedge_smul_right _ _ _).symm
  | add _ _ h h' =>
    exact .congr (fun y _ _ => ContinuousAlternatingMap.ext fun _ => rfl) (.add h h')
  | congr he _ h =>
    exact .congr (fun y hy _ => congrArg
      (fun α : PowerVector n m [⋀^Fin _]→L[ℝ] ℝ => α.compContinuousLinearMap P)
      (he (y ∘ φ) (hy.comp hφ) (mem_univ _))) h

end QuantisationTheory.BVBFV

end
