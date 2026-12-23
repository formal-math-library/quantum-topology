/-
The inner products of the form bundles of the Seiberg-Witten operator as inner products of forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.HodgeDecomposition.Inner
import Canon.Lemmas.Manifold.RefinedIntegral
import Canon.Lemmas.Manifold.SpincFour.Operator.FormCharts

/-!
# The inner products of the form bundles

Over the charts cut down to the spinor frames the inner product of one-forms is `formInner`, and
that of pairs of a self-dual two-form and a function is twice that of the two-forms plus that of
the functions, so `d*` is adjoint to `d` on functions.

## Main results

* `Manifold.SpincStructureFour.sectionInner_oneFormCharts`,
  `Manifold.SpincStructureFour.sectionInner_selfDualCharts`: the inner products.
* `Manifold.zeroFormOf_codifferentialOne`: `d*a` as a form of degree zero.
* `Manifold.SpincStructureFour.sectionInner_codifferentialOne`: `d*` is adjoint to `d`.
* `Manifold.SpincStructureFour.sectionInner_formPart_const`: the values of `a ↦ ((da)⁺, d*a)` are
  orthogonal to the constant functions.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M} {x : M} {L : E4 →L[ℝ] TangentSpace (𝓡 4) x}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The first coefficient of a two-form and a number is the number. -/
theorem selfDualCoeff_apply_zero (L : E4 →L[ℝ] TangentSpace (𝓡 4) x)
    (w : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ) : selfDualCoeff L w 0 = w.2 := by
  show FormCoeff.selfDualProj (pointCoeff L _) 0 = _
  rw [FormCoeff.selfDualProj_apply]
  simp only [LinearMap.coprod_apply, LinearMap.comp_apply, Matrix.cons_val_zero]
  rw [pointCoeff_apply_congr L (w' := singleDegree 0 (zeroFormOf w.2)) rfl (by simp)]
  simp [pointCoeff, FormCoeff.formCoeff, zeroFormOf]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- Forms of different degrees have orthogonal coefficients. -/
theorem inner_pointCoeff_of_ne (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) {k l : ℕ} (h : k ≠ l)
    (v : TangentSpace (𝓡 4) x [⋀^Fin k]→L[ℝ] ℝ) (w : TangentSpace (𝓡 4) x [⋀^Fin l]→L[ℝ] ℝ) :
    ⟪pointCoeff L (singleDegree k v), pointCoeff L (singleDegree l w)⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases eq_or_ne S.card k with hS | hS
  · rw [show pointCoeff L (singleDegree l w) S = pointCoeff L 0 S from
      pointCoeff_apply_congr L hS (by simp [h])]
    simp
  · rw [show pointCoeff L (singleDegree k v) S = pointCoeff L 0 S from
      pointCoeff_apply_congr L rfl (by simp [hS])]
    simp

omit [IsManifold (𝓡 4) ∞ M] in
/-- The coefficients of numbers multiply as numbers. -/
theorem inner_pointCoeff_zeroFormOf (L : E4 →L[ℝ] TangentSpace (𝓡 4) x) (r s : ℝ) :
    ⟪pointCoeff L (singleDegree 0 (zeroFormOf r)), pointCoeff L (singleDegree 0 (zeroFormOf s))⟫ =
      r * s := by
  have h0 : ∀ t : ℝ, pointCoeff L (singleDegree 0 (zeroFormOf t)) ∅ = t := fun t => by
    simp [pointCoeff, FormCoeff.formCoeff, zeroFormOf]
    rfl
  rw [PiLp.inner_apply, Finset.sum_eq_single ∅ _ (by simp)]
  · rw [h0, h0]
    simp [mul_comm]
  · intro S _ hS
    rw [show pointCoeff L (singleDegree 0 (zeroFormOf r)) S = pointCoeff L 0 S from
      pointCoeff_apply_congr L rfl (by simp [Finset.card_eq_zero, hS])]
    simp

/-- The inner product of self-dual two-forms and numbers from the coefficients of the forms. -/
theorem IsPosOrthoFrame.inner_selfDualCoeff_eq (hL : IsPosOrthoFrame g o x L)
    {w w' : (TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) × ℝ}
    (hw : w.1 ∈ selfDualSubmodule g o x) (hw' : w'.1 ∈ selfDualSubmodule g o x) :
    ⟪selfDualCoeff L w, selfDualCoeff L w'⟫ =
      ⟪pointCoeff L ((2 : ℝ) • singleDegree 2 w.1 + singleDegree 0 (zeroFormOf w.2)),
        pointCoeff L (singleDegree 2 w'.1 + singleDegree 0 (zeroFormOf w'.2))⟫ := by
  rw [← FormCoeff.inner_selfDualEmbed, hL.selfDualEmbed_selfDualCoeff hw,
    hL.selfDualEmbed_selfDualCoeff hw', selfDualCoeff_apply_zero, selfDualCoeff_apply_zero,
    map_add, map_add, map_add, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    inner_pointCoeff_of_ne L two_ne_zero, inner_pointCoeff_of_ne L two_ne_zero.symm,
    inner_pointCoeff_zeroFormOf]
  ring

/-- `d*a` as a form of degree zero. -/
theorem zeroFormOf_codifferentialOne
    (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (fun y => zeroFormOf (codifferentialOne g o a y)) = codiff g o 0 a :=
  funext fun y => zeroFormOf_scalarPart (codiff g o 0 a y)

end

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- **The inner product of one-forms is that of forms of all degrees.** -/
theorem sectionInner_oneFormCharts {a b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (hb : IsSmoothForm (𝓡 4) b) :
    S.oneFormCharts.sectionInner volume (fun x => a x.base) (fun x => b x.base) =
      formInner g o a b := by
  refine S.oneFormCharts.sectionInner_eq_of_innerDensity volume (formCharts g o) _ _
    (formSection g o a ha) (formSection g o b hb) fun (x : S.Cover) => ?_
  show volumeDensity g o x.base * ⟪oneFormCoeff _ (a x.base), oneFormCoeff _ (b x.base)⟫ =
    volumeDensity g o x.base * ⟪pointCoeff _ (singleDegree 1 (a x.base)),
      pointCoeff _ (singleDegree 1 (b x.base))⟫
  rw [← FormCoeff.inner_oneEmbed, IsPosOrthoFrame.oneEmbed_oneFormCoeff,
    IsPosOrthoFrame.oneEmbed_oneFormCoeff]

/-- **The inner product of self-dual two-forms and functions.** -/
theorem sectionInner_selfDualCharts {β β' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {f f' : M → ℝ} (hβ : IsSmoothForm (𝓡 4) β) (hsd : IsSelfDual g o β)
    (hβ' : IsSmoothForm (𝓡 4) β') (hsd' : IsSelfDual g o β')
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hf' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f') :
    S.selfDualCharts.sectionInner volume (fun x => (β x.base, f x.base))
        (fun x => (β' x.base, f' x.base)) =
      2 * formInner g o β β' + formInner g o (fun x => zeroFormOf (f x))
        (fun x => zeroFormOf (f' x)) := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have h0 : ∀ {h : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h →
      IsSmoothForm (𝓡 4) fun x : M => zeroFormOf (h x) := fun hh =>
    (isSmoothForm_constOfIsEmpty_iff _).2 hh
  set B := formSection g o β hβ
  set B' := formSection g o β' hβ'
  set F := formSection g o _ (h0 hf)
  set F' := formSection g o _ (h0 hf')
  have hFB : ⟪F, B'⟫ = 0 := sectionInner_formSingle_of_ne (by decide) _ _
  have hBF : ⟪B, F'⟫ = 0 := sectionInner_formSingle_of_ne (by decide) _ _
  refine Eq.trans (S.selfDualCharts.sectionInner_eq_of_innerDensity volume (formCharts g o) _ _
    ((2 : ℝ) • B + F) (B' + F') fun (x : S.Cover) => ?_) ?_
  · have hx : ∀ {γ}, IsSelfDual g o γ → γ x.base ∈ selfDualSubmodule g o x.base := fun {γ} h =>
      (mem_selfDualSubmodule_iff γ x.base).2 (congrFun h x.base)
    have e1 : (((2 : ℝ) • B + F : (formCharts g o).sections) : ∀ y : M, FormsAt 4 y) x.base =
        (2 : ℝ) • singleDegree 2 (β x.base) + singleDegree 0 (zeroFormOf (f x.base)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
      rfl
    have e2 : ((B' + F' : (formCharts g o).sections) : ∀ y : M, FormsAt 4 y) x.base =
        singleDegree 2 (β' x.base) + singleDegree 0 (zeroFormOf (f' x.base)) := by
      simp only [Submodule.coe_add, Pi.add_apply]
      rfl
    show S.selfDualCharts.innerDensity _ _ x = (formCharts g o).innerDensity
      (((2 : ℝ) • B + F : (formCharts g o).sections) : ∀ y : M, FormsAt 4 y)
      ((B' + F' : (formCharts g o).sections) : ∀ y : M, FormsAt 4 y) x.base
    rw [DiracSystem.SectionCharts.innerDensity, DiracSystem.SectionCharts.innerDensity, e1, e2]
    show volumeDensity g o x.base * ⟪selfDualCoeff _ (β x.base, f x.base),
        selfDualCoeff _ (β' x.base, f' x.base)⟫ = volumeDensity g o x.base *
      ⟪pointCoeff _ ((2 : ℝ) • singleDegree 2 (β x.base) + singleDegree 0 (zeroFormOf (f x.base))),
        pointCoeff _ (singleDegree 2 (β' x.base) + singleDegree 0 (zeroFormOf (f' x.base)))⟫
    exact congrArg (volumeDensity g o x.base * ·)
      ((isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x.base)).inner_selfDualCoeff_eq
        (w := (β x.base, f x.base)) (w' := (β' x.base, f' x.base)) (hx hsd) (hx hsd'))
  · show ⟪(2 : ℝ) • B + F, B' + F'⟫ = 2 * ⟪B, B'⟫ + ⟪F, F'⟫
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, hFB, hBF]
    ring

/-- **`d*` is adjoint to `d` on functions.** -/
theorem sectionInner_codifferentialOne {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 4) β) (hsd : IsSelfDual g o β)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) :
    S.selfDualCharts.sectionInner volume (fun x => (β x.base, codifferentialOne g o a x.base))
        (fun x => (0, f x.base)) =
      S.oneFormCharts.sectionInner volume (fun x => a x.base)
        (fun x => extDeriv (𝓡 4) (fun y => zeroFormOf (f y)) x.base) := by
  have hF : IsSmoothForm (𝓡 4) fun y : M => zeroFormOf (f y) :=
    (isSmoothForm_constOfIsEmpty_iff _).2 hf
  have hd : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (codifferentialOne g o a) :=
    (isSmoothForm_constOfIsEmpty_iff _).1
      ((congrArg (IsSmoothForm (𝓡 4)) (zeroFormOf_codifferentialOne (g := g) (o := o) a)).mpr
        ha.codiff)
  have h0 : IsSelfDual g o (0 : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
    map_zero (hodgeStar g o 2)
  rw [S.sectionInner_oneFormCharts ha hF.extDeriv, formInner_comm ha hF.extDeriv,
    formInner_extDeriv_left hF ha, formInner_comm hF ha.codiff]
  refine (S.sectionInner_selfDualCharts hβ hsd isSmoothForm_zero h0 hd hf).trans ?_
  rw [formInner_comm hβ isSmoothForm_zero, formInner_zero_left, mul_zero, zero_add,
    zeroFormOf_codifferentialOne]

/-- **The values of `a ↦ ((da)⁺, d*a)` are orthogonal to the constant functions.** -/
theorem sectionInner_formPart_const {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) {β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsSmoothForm (𝓡 4) β) (hsd : IsSelfDual g o β) (r : ℝ) :
    S.selfDualCharts.sectionInner volume (fun x => (β x.base, codifferentialOne g o a x.base))
        (fun _ => (0, r)) = 0 := by
  have h : extDeriv (𝓡 4) (fun y : M => zeroFormOf r) = 0 := extDeriv_constOfIsEmpty_const r
  refine (S.sectionInner_codifferentialOne hβ hsd ha (contMDiff_const (c := r))).trans ?_
  rw [h]
  exact (S.sectionInner_oneFormCharts ha isSmoothForm_zero).trans
    ((formInner_comm ha isSmoothForm_zero).trans (formInner_zero_left a))

end SpincStructureFour

end Manifold

end
