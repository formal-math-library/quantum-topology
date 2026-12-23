/-
The change of a squashed form with the width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashLeaf
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral

/-!
# Changing the width of a squashed form

The squashed forms of two widths are the end slices of the form pulled back by the squashings with
a width along a line.  So they differ by the differential of the integral of that form over the line
plus the integral of the pulled-back differential, in degree zero by the latter alone.  Both
integrals vanish at points whose height exceeds the two widths.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.leafWidthPrimitive`: the integral over the widths.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.seamSquash_sub`: **the change of width.**
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.seamSquash_sub_zero`: in degree zero.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.leafWidthPrimitive_eq_zero`: its support.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}

/-- The inserted form of a smooth form is continuous along every line. -/
theorem continuous_timeInsertion_of_isSmoothForm
    {σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (x : M) :
    Continuous fun t : ℝ =>
      timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t)) := by
  have hsm : ContDiffOn ℝ ∞ (formInChartB (I.prod 𝓘(ℝ)) (x, (0 : ℝ)) σ)
      ((extChartAt I x).target ×ˢ univ) := by
    have h := hσ (x, (0 : ℝ))
    rwa [extChartAt_cylinder_target] at h
  refine ((timeInsertion E q).continuous.comp (hsm.continuousOn.comp_continuous
    (f := fun t : ℝ => ((extChartAt I x x, t) : E × ℝ)) (by fun_prop)
    fun t => ⟨mem_extChartAt_target x, mem_univ t⟩)).congr fun t => ?_
  show timeInsertion E q _ = timeInsertion E q _
  congr 1
  ext w
  refine (formInChartB_cylinder_corners σ x (mem_extChartAt_target x) t w).trans ?_
  rw [extChartAt_to_inv]
  congr 1
  funext i
  rw [tangentCoordChange_self (mem_extChartAt_source x)]

/-- The integral over the time is linear. -/
theorem timeIntegral_sum {κ : Type*} (T : Finset κ) (c : κ → ℝ)
    {σ : κ → (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : ∀ K ∈ T, IsSmoothForm (I.prod 𝓘(ℝ)) (σ K)) (a b : ℝ) :
    timeIntegral (fun p => ∑ K ∈ T, c K • σ K p) a b =
      ∑ K ∈ T, c K • timeIntegral (σ K) a b := by
  funext x
  rw [Finset.sum_apply]
  set e : κ → ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun K t => σ K (x, t)
  show (∫ t in a..b, timeInsertion E q (∑ K ∈ T, c K • e K t)) =
    ∑ K ∈ T, c K • ∫ t in a..b, timeInsertion E q (e K t)
  simp only [map_sum, map_smul]
  have hint : ∀ K ∈ T, IntervalIntegrable (fun t => c K • timeInsertion E q (e K t))
      MeasureTheory.volume a b := fun K hK => by
    have hc : Continuous fun t => timeInsertion E q (e K t) :=
      continuous_timeInsertion_of_isSmoothForm (hσ K hK) x
    exact ((continuous_const (y := c K)).smul hc).intervalIntegrable a b
  exact (intervalIntegral.integral_finsetSum hint).trans
    (Finset.sum_congr rfl fun K _ => intervalIntegral.integral_smul _ _)

/-- For a form of degree zero the integral of its differential is the difference of the slices. -/
theorem timeIntegral_extDeriv_zero
    {σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin 0]→L[ℝ] ℝ}
    (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (a b : ℝ) (x : M) :
    timeIntegral (Manifold.extDeriv (I.prod 𝓘(ℝ)) σ) a b x =
      pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, b)) σ x -
        pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) σ x := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) ∞ (fun t : ℝ => (x, t)) :=
    contMDiff_const.prodMk contMDiff_id
  set g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun t : ℝ => (x, t)) σ
    with hg
  have hgs : ContDiff ℝ ∞ g := (isSmoothForm_self_iff _).1 (hσ.pullback hγ)
  have hφ : ∀ t, HasDerivAt (fun s => g s ![]) (_root_.extDeriv g t fun _ => 1) t := fun t => by
    have hd := (hgs.differentiable (by simp) t)
    rw [_root_.extDeriv_apply hd, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [show Fin.removeNth (0 : Fin 1) (fun _ => (1 : ℝ)) = ![] from Subsingleton.elim _ _]
    exact (((ContinuousAlternatingMap.apply ℝ ℝ ℝ ![]).differentiableAt.comp t hd)).hasDerivAt
  have hval : ∀ t, _root_.extDeriv g t (fun _ => 1) = timeInsertion E 0
      (show (E × ℝ) [⋀^Fin (0 + 1)]→L[ℝ] ℝ from Manifold.extDeriv (I.prod 𝓘(ℝ)) σ (x, t))
        (fun i => i.elim0) := fun t => by
    rw [← extDeriv_self, hg, extDeriv_pullback hσ hγ]
    refine (pullback_apply _ _ _ _).trans ?_
    refine Eq.trans ?_ (timeInsertion_apply _ _).symm
    refine congrArg _ (funext fun i => ?_)
    rw [Fin.fin_one_eq_zero i, mfderiv_prod_right]
    rfl
  ext v
  rw [show v = fun i => i.elim0 from funext fun i => i.elim0]
  have hc := continuous_timeInsertion_of_isSmoothForm hσ.extDeriv x
  refine ((ContinuousAlternatingMap.apply ℝ E ℝ _).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a b)).symm.trans ?_
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => hφ t)
    ((((ContinuousAlternatingMap.apply ℝ E ℝ fun i : Fin 0 => i.elim0).continuous.comp hc).congr
      fun t => (hval t).symm).intervalIntegrable (μ := MeasureTheory.volume) a b)
  simp only [hval] at hFTC
  refine hFTC.trans ?_
  refine Eq.trans ?_ (ContinuousAlternatingMap.sub_apply _ _ _).symm
  refine congrArg₂ (· - ·) ?_ ?_ <;>
    refine (pullback_apply _ _ _ _).trans (Eq.trans ?_ (pullback_apply _ _ _ _).symm) <;>
    exact congrArg _ (funext fun i => Fin.elim0 i)

end Cylinder

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- **The integral over the line of widths** of a form pulled back by the squashings. -/
def leafWidthPrimitive (V : Set M) (B : S × ℝ → M) (p : M → S) (t : M → ℝ) (ε ε' : ℝ)
    (R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
  timeIntegral (pullback ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) _ (leafFamily V B p t ε ε') R) 0 1

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S] in
/-- **Linearity**, over finite sums of forms with smooth pull-back. -/
theorem leafWidthPrimitive_sum {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {ε ε' : ℝ}
    {κ : Type*} (T : Finset κ) (c : κ → ℝ)
    {R : κ → (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : ∀ K ∈ T, IsSmoothForm ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
      (pullback _ _ (leafFamily V B p t ε ε') (R K))) :
    leafWidthPrimitive V B p t ε ε' (∑ K ∈ T, c K • R K) =
      ∑ K ∈ T, c K • leafWidthPrimitive V B p t ε ε' (R K) := by
  unfold leafWidthPrimitive
  rw [← timeIntegral_sum T c hσ]
  refine congrArg (fun σ => timeIntegral σ 0 1) (funext fun z => ?_)
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [pullback_apply, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  rfl

variable {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε ε' : ℝ}
  [CompactSpace S] [T2Space M] (h : IsSeamCollar (k := k) seam V B p t δ)
  (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8))
include h hε hε'

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- Where the squashings stand still nothing is integrated. -/
theorem IsSeamCollar.leafWidthPrimitive_eq_zero_of_fixed {x : M}
    (hfix : ∀ s, leafFamily V B p t ε ε' (x, s) = x)
    (R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    leafWidthPrimitive V B p t ε ε' R x = 0 := by
  refine timeIntegral_eq_zero_of_insertion fun s _ => ContinuousAlternatingMap.ext fun v => ?_
  rw [timeInsertion_apply]
  refine (pullback_apply _ _ _ _).trans ?_
  refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (q + 1)) ?_
  have hF := (h.contMDiff_leafFamily hε hε').mdifferentiable (by simp) (x, s)
  have hd : MDifferentiableAt 𝓘(ℝ) ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (fun s' : ℝ => (x, s')) s :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hc := mfderiv_comp s hF hd
  rw [show (leafFamily V B p t ε ε' ∘ fun s' : ℝ => (x, s')) = fun _ => x from funext hfix,
    mfderiv_const, mfderiv_prod_right] at hc
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- Where the height exceeds both widths nothing is integrated. -/
theorem IsSeamCollar.leafWidthPrimitive_eq_zero {x : M} (h₁ : ε ≤ |t x|) (h₂ : ε' ≤ |t x|)
    (R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    leafWidthPrimitive V B p t ε ε' R x = 0 :=
  h.leafWidthPrimitive_eq_zero_of_fixed hε hε' (fun s =>
    seamSquash_of_le_abs h.param_inverse (widthBetween_mem hε hε' s).1 (by
      have h3 := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 h₂)
      have h4 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s)) (sub_nonneg.2 h₁)
      simp only [widthBetween]
      nlinarith)) R

omit [IsManifold (𝓡∂ (k + 1)) ∞ M] in
/-- Outside the middle of the collar the integral vanishes. -/
theorem IsSeamCollar.leafWidthPrimitive_eq_zero_of_notMem {x : M}
    (hx : x ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)))
    (R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    leafWidthPrimitive V B p t ε ε' R x = 0 :=
  h.leafWidthPrimitive_eq_zero_of_fixed hε hε'
    (fun s => h.middle_properties.2.2.2 _ (widthBetween_mem hε hε' s) x hx) R

/-- **The integral is smooth.** -/
theorem IsSeamCollar.isSmoothForm_leafPrimitive
    {R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : IsSmoothForm ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
      (pullback _ _ (leafFamily V B p t ε ε') R)) :
    IsSmoothForm (𝓡∂ (k + 1)) (leafWidthPrimitive V B p t ε ε' R) := by
  refine IsSmoothFormOn.isSmoothForm fun x _ => ?_
  by_cases hx : x ∈ V
  · exact isSmoothFormOn_timeIntegral h.isOpen h.isInteriorPoint (hσ.isSmoothFormOn _) 0 1 x hx
  · obtain ⟨hK, hKV, -, -⟩ := h.middle_properties
    exact (isSmoothFormOn_zero (U := (B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)))ᶜ)).congr
      hK.isOpen_compl (fun y hy => h.leafWidthPrimitive_eq_zero_of_notMem hε hε' hy R) x
        fun hxK => hx (hKV hxK)

/-- **The change of width**: the squashed forms of two widths differ by the differential of the
integral of the form plus the integral of its differential. -/
theorem IsSeamCollar.seamSquash_sub
    {R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {R' : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
    (hR : IsLeafRegular seam V p t δ R R') :
    pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t ε') R -
        pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t ε) R =
      Manifold.extDeriv (𝓡∂ (k + 1)) (leafWidthPrimitive V B p t ε ε' R) +
        leafWidthPrimitive V B p t ε ε' R' := by
  obtain ⟨hσ, hd⟩ := h.isSmoothForm_pullback_leafFamily hR hε hε'
  funext x
  rw [Pi.sub_apply, Pi.add_apply]
  by_cases hx : x ∈ V
  · have hF := (h.contMDiff_leafFamily hε hε').mdifferentiable (by simp)
    have hs : ∀ a : ℝ, MDifferentiable (𝓡∂ (k + 1)) ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
        fun y : M => (y, a) := fun a => (contMDiff_slice a).mdifferentiable (by simp)
    have key := extDeriv_timeIntegral_add (a := (0 : ℝ)) (b := 1) h.isOpen h.isInteriorPoint
      (hσ.isSmoothFormOn _) hx
    rw [hd, ← pullback_comp hF (hs 1), ← pullback_comp hF (hs 0)] at key
    rw [leafWidthPrimitive, leafWidthPrimitive, key]
    congr 2 <;> funext y <;> simp [leafFamily, widthBetween]
  · obtain ⟨hK, hKV, -, hfix⟩ := h.middle_properties
    have hxK : x ∈ (B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)))ᶜ := fun hc => hx (hKV hc)
    have hid : ∀ e ∈ Ioo 0 (δ / 8), seamSquash V B p t e =ᶠ[𝓝 x] id := fun e he =>
      eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun y hy => hfix e he y hy
    have hpb : ∀ e ∈ Ioo 0 (δ / 8),
        pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t e) R x = R x := fun e he => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, (hid e he).mfderiv_eq, mfderiv_id, (hid e he).self_of_nhds]
      rfl
    have hzero : Manifold.extDeriv (𝓡∂ (k + 1)) (leafWidthPrimitive V B p t ε ε' R) x = 0 := by
      rw [extDeriv_congr_of_eventuallyEq (η' := 0) (eventually_of_mem
        (hK.isOpen_compl.mem_nhds hxK) fun y hy =>
          h.leafWidthPrimitive_eq_zero_of_notMem hε hε' hy R)]
      simpa using congrFun (Manifold.extDeriv_smul (I := 𝓡∂ (k + 1)) 0
        (0 : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ)) x
    rw [hzero, h.leafWidthPrimitive_eq_zero_of_notMem hε hε' hxK R', hpb ε hε, hpb ε' hε', sub_self,
      add_zero]

/-- **The change of width in degree zero** is the integral of the differential. -/
theorem IsSeamCollar.seamSquash_sub_zero
    {R : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin 0]→L[ℝ] ℝ}
    {R' : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ}
    (hR : IsLeafRegular seam V p t δ R R') :
    pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t ε') R -
        pullback (𝓡∂ (k + 1)) _ (seamSquash V B p t ε) R =
      leafWidthPrimitive V B p t ε ε' R' := by
  obtain ⟨hσ, hd⟩ := h.isSmoothForm_pullback_leafFamily hR hε hε'
  funext x
  rw [Pi.sub_apply]
  have hF := (h.contMDiff_leafFamily hε hε').mdifferentiable (by simp)
  have hs : ∀ a : ℝ, MDifferentiable (𝓡∂ (k + 1)) ((𝓡∂ (k + 1)).prod 𝓘(ℝ))
      fun y : M => (y, a) := fun a => (contMDiff_slice a).mdifferentiable (by simp)
  have key := timeIntegral_extDeriv_zero hσ 0 1 x
  rw [hd, ← pullback_comp hF (hs 1), ← pullback_comp hF (hs 0)] at key
  rw [leafWidthPrimitive, key]
  congr 2 <;> funext y <;> simp [leafFamily, widthBetween]

end QuantisationTheory.BVBFV.SeamRegularisation
