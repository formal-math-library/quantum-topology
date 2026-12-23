/-
A form whose integral over the last point is a polynomial in the logarithm of a relative scale.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.NewPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RadialFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RadialIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RatioForm
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RelativeChart

/-!
# Logarithms of relative scales as integrals over a further point

A form on configurations of `m` points times the volume form of a further point, divided by the
power `n` of its distance to a cluster, in units of a larger cluster, and cut off between the two
clusters, has as integral over the further point the form times a polynomial in the logarithm of the
relative scale of the clusters.

## Main definitions

* `QuantisationTheory.BVBFV.radialForm`: the form on configurations with the further point.

## Main results

* `QuantisationTheory.BVBFV.lastPointIntegral_radialForm`: its integral.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV
open _root_.BVBFV (PowerVector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ}

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {oN : Manifold.Orientation (𝓡 n) N} {ε : N → EuclideanSpace ℝ (Fin D)}
  {c : N}

open Classical in
/-- The form `Z` of the first points times the volume form of the last point, weighted by a function
of its distance to the point `s` in units of the scale of `o`. -/
def radialForm (C : RelativeChart oN ε c) (K : ℝ) (s : Fin m) (o : Option (Finset (Fin m)))
    (S : Finset (Fin m)) (p : ℕ) (Z : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
    (y : Fin (m + 1) → N) : PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ :=
  if ε (y (Fin.last m)) ∈ C.domain then
    (radialWeight p (ratioAt ε o S (y ∘ Fin.castSucc))
        ‖newPosition C.rel K s o S (blowupMap (ε ∘ y))‖ *
      (‖newPosition C.rel K s o S (blowupMap (ε ∘ y))‖ ^ n)⁻¹) •
      frontWedge (fun i => (EuclideanSpace.proj i).comp
        ((fderiv ℝ (newPosition C.rel K s o S) (blowupMap (ε ∘ y))).comp (blowupTangent ε y)))
        (pointsPullback Fin.castSucc Z y)
  else 0

/-- The relative position of the last point in the chart. -/
theorem newPosition_snoc (h₂ : Injective ε) (C : RelativeChart oN ε c) (K : ℝ) {s : Fin m}
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hs : s ∈ S) (hS : 1 < S.card)
    (ho : ∀ T ∈ o, S ⊆ T) {y : Fin m → N} (hy : Injective y) (hys : ε (y s) ∈ C.domain) {x : N}
    (hx : x ∉ range y) (hxd : ε x ∈ C.domain) :
    newPosition C.rel K s o S (blowupMap (ε ∘ Fin.snoc y x)) = (K / unitScale o (ε ∘ y)) •
      (extChartAt (𝓡 n) c x - extChartAt (𝓡 n) c (y s)) := by
  rw [newPosition_blowupMap K C.chart_add_smul hs hS ho
    (h₂.comp (Fin.snoc_injective_iff.2 ⟨hy, hx⟩)) (by simpa using hys) (by simpa using hxd)]
  have hc : (ε ∘ Fin.snoc y x) ∘ Fin.castSucc = ε ∘ y := funext fun i => by simp
  rw [hc, comp_apply, comp_apply, Fin.snoc_last, Fin.snoc_castSucc, (C.chart_apply _ hys).2,
    (C.chart_apply _ hxd).2]

/-- **The derivative in the direction of the last point.** -/
theorem fderiv_newPosition_last [T2Space N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (C : RelativeChart oN ε c) (K : ℝ) {s : Fin m}
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hs : s ∈ S) (hS : 1 < S.card)
    (ho : ∀ T ∈ o, S ⊆ T) {y : Fin m → N} (hy : Injective y) (hys : ε (y s) ∈ C.domain) {x : N}
    (hx : x ∉ range y) (hxd : ε x ∈ C.domain) (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (newPosition C.rel K s o S) (blowupMap (ε ∘ Fin.snoc y x))
      (blowupTangent ε (Fin.snoc y x)
        (Fin.snoc 0 (tangentCoordChange (𝓡 n) c x x w : EuclideanSpace ℝ (Fin n)))) =
      (K / unitScale o (ε ∘ y)) • w := by
  have hy' : Injective (Fin.snoc y x : Fin (m + 1) → N) := Fin.snoc_injective_iff.2 ⟨hy, hx⟩
  have hxs := (C.chart_apply x hxd).1
  set u := extChartAt (𝓡 n) c x with hu
  have hut : u ∈ (extChartAt (𝓡 n) c).target := (extChartAt (𝓡 n) c).map_source hxs
  have hux : (extChartAt (𝓡 n) c).symm u = x := (extChartAt (𝓡 n) c).left_inv hxs
  have hT : (extChartAt (𝓡 n) c).target ∈ 𝓝 u := (isOpen_extChartAt_target c).mem_nhds hut
  have hg : DifferentiableAt ℝ (chartImmersion (n := n) ε c) u :=
    ((contDiffOn_chartImmersion h₁ c).contDiffAt hT).differentiableAt (by simp)
  have hgu : chartImmersion (n := n) ε c u = ε x := congrArg ε hux
  set X : EuclideanSpace ℝ (Fin n) → Fin (m + 1) → EuclideanSpace ℝ (Fin D) := fun v =>
    appendLast m (EuclideanSpace ℝ (Fin D)) (ε ∘ y, chartImmersion ε c v)
  have hX : ∀ v, X v = ε ∘ Fin.snoc y ((extChartAt (𝓡 n) c).symm v) := fun v => by
    simp only [X, appendLast_apply]
    funext i
    induction i using Fin.lastCases <;> simp [chartImmersion]
  have hXd : HasFDerivAt X ((appendLast m (EuclideanSpace ℝ (Fin D))).comp
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin D)).prod
        (fderiv ℝ (chartImmersion ε c) u))) u :=
    ((appendLast m (EuclideanSpace ℝ (Fin D))).hasFDerivAt
      (x := (ε ∘ y, chartImmersion ε c u))).comp u
        ((hasFDerivAt_const (ε ∘ y) u).prodMk hg.hasFDerivAt)
  have hXu : X u = ε ∘ Fin.snoc y x := by rw [hX, hux]
  have hV : HasFDerivAt (fun v => newPosition C.rel K s o S (blowupMap (X v)))
      ((fderiv ℝ (newPosition C.rel K s o S) (blowupMap (ε ∘ Fin.snoc y x))).comp
        ((fderiv ℝ blowupMap (ε ∘ Fin.snoc y x)).comp
          ((appendLast m (EuclideanSpace ℝ (Fin D))).comp
          ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin D)).prod
            (fderiv ℝ (chartImmersion ε c) u))))) u := by
    have hinj : Injective (ε ∘ Fin.snoc y x) := h₂.comp hy'
    have h0 : HasFDerivAt blowupMap (fderiv ℝ blowupMap (ε ∘ Fin.snoc y x)) (X u) := by
      rw [hXu]
      exact ((contDiffAt_blowupMap hinj).differentiableAt (by simp)).hasFDerivAt
    refine HasFDerivAt.comp (g := newPosition C.rel K s o S) u ?_ (h0.comp u hXd)
    rw [hXu]
    exact ((contDiffAt_newPosition K C.contDiff_rel (oldUnit_blowupMap_pos (fun T hT =>
      hS.trans_le (Finset.card_le_card (ho T hT))) hinj).ne').differentiableAt
        (by simp)).hasFDerivAt
  have hev : (fun v => newPosition C.rel K s o S (blowupMap (X v))) =ᶠ[𝓝 u]
      fun v => (K / unitScale o (ε ∘ y)) • (v - extChartAt (𝓡 n) c (y s)) := by
    have hc : ContinuousAt (extChartAt (𝓡 n) c).symm u :=
      (continuousOn_extChartAt_symm c).continuousAt hT
    filter_upwards [hT, hg.continuousAt.preimage_mem_nhds (hgu.symm ▸ C.isOpen_domain.mem_nhds hxd),
      hc.preimage_mem_nhds (hux.symm ▸ (finite_range y).isClosed.isOpen_compl.mem_nhds hx)]
      with v hv hvd hvy
    rw [hX, newPosition_snoc h₂ C K hs hS ho hy hys hvy hvd, (extChartAt (𝓡 n) c).right_inv hv]
  have haff : HasFDerivAt (fun v => (K / unitScale o (ε ∘ y)) • (v - extChartAt (𝓡 n) c (y s)))
      ((K / unitScale o (ε ∘ y)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u :=
    ((hasFDerivAt_id u).sub_const (extChartAt (𝓡 n) c (y s))).const_smul (K / unitScale o (ε ∘ y))
  have hd := hV.unique (haff.congr_of_eventuallyEq hev)
  refine Eq.trans ?_ (congrArg (fun L => L w) hd)
  refine congrArg (fderiv ℝ (newPosition C.rel K s o S) (blowupMap (ε ∘ Fin.snoc y x)))
    (congrArg (fderiv ℝ blowupMap (ε ∘ Fin.snoc y x)) ?_)
  have hw : fderiv ℝ (chartImmersion (n := n) ε c) u w =
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x) (tangentCoordChange (𝓡 n) c x x w) := by
    have h : ∀ x', x' = x → (show EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x' (tangentCoordChange (𝓡 n) c x' x' w)) =
          mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x (tangentCoordChange (𝓡 n) c x x w) := by
      rintro _ rfl
      rfl
    exact (fderiv_comp_extChartAt_symm h₁ c hut w).trans (h _ hux)
  funext i
  refine Eq.trans ?_ (congrFun (appendLast_apply ((0 : Fin m → EuclideanSpace ℝ (Fin D)),
    fderiv ℝ (chartImmersion ε c) u w)) i).symm
  induction i using Fin.lastCases with
  | last =>
    refine (embeddingTangent_apply_of_eq (Fin.snoc_last (α := fun _ => N) x y)
      (Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin n)) _ _)).trans (hw.symm.trans ?_)
    simp
  | cast i =>
    refine (embeddingTangent_apply_of_eq (Fin.snoc_castSucc (α := fun _ => N) x y i)
      (Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin n)) _ _ i)).trans ?_
    rw [Fin.snoc_castSucc]
    exact map_zero _

variable [T2Space N] [CompactSpace N]

/-- **The integral over the last point** is the form times the integral of the weight. -/
theorem lastPointIntegral_radialForm (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (C : RelativeChart oN ε c) {K : ℝ} (hK : 0 < K) {s : Fin m} {o : Option (Finset (Fin m))}
    {S : Finset (Fin m)} (hs : s ∈ S) (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T) (p : ℕ)
    (Z : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) {y : Fin m → N} (hy : Injective y)
    (hys : ε (y s) ∈ C.domain)
    (hyb : extChartAt (𝓡 n) c (y s) ∈ ball (extChartAt (𝓡 n) c c) C.radius)
    (hu : unitScale o (ε ∘ y) ≤ K * C.radius) :
    lastPointIntegral oN (radialForm C K s o S p Z) y =
      (C.sign * (-1) ^ (r * n) * ∫ v : EuclideanSpace ℝ (Fin n),
        radialWeight p (ratioAt ε o S y) ‖v‖ * (‖v‖ ^ n)⁻¹) • Z y := by
  have hpos : 0 < unitScale o (ε ∘ y) :=
    unitScale_pos (fun T hT => hS.trans_le (Finset.card_le_card (ho T hT))) (h₂.comp hy)
  set ρ := unitScale o (ε ∘ y) / K with hρ
  have hρ0 : 0 < ρ := div_pos hpos hK
  have hρr : ρ ≤ C.radius := (div_le_iff₀ hK).2 (by rwa [mul_comm])
  have hρi : K / unitScale o (ε ∘ y) = ρ⁻¹ := (inv_div _ _).symm
  set u₀ := extChartAt (𝓡 n) c (y s)
  have hsub : ball u₀ ρ ⊆ ball (extChartAt (𝓡 n) c c) (2 * C.radius) := fun u hu => by
    rw [mem_ball] at hu hyb ⊢
    linarith [dist_triangle u u₀ (extChartAt (𝓡 n) c c)]
  have hc : ∀ x, (Fin.snoc y x : Fin (m + 1) → N) ∘ Fin.castSucc = y := fun x =>
    funext fun i => by simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 1) fun v hv => by
    rw [radialWeight_eq_zero _ _ (by simpa using hv), zero_mul]]
  refine lastPointIntegral_eq_smul oN hn hρ0
    (fun u hu => ⟨C.ball_subset (hsub hu), C.chartSign_eq u (hsub hu)⟩)
    (integrable_radialWeight hn p (ratioAt_pos h₂ hS ho hy)).integrableOn (Z y)
    (fun x hx hxr hxb => ?_) fun x hxr hx => ?_
  · have hxd : ε x ∈ C.domain := by
      have h := C.core_subset (C.mem_core _ (hsub hxb))
      rwa [(extChartAt (𝓡 n) c).left_inv hx] at h
    refine ⟨fun i => (EuclideanSpace.proj i).comp ((fderiv ℝ (newPosition C.rel K s o S)
      (blowupMap (ε ∘ Fin.snoc y x))).comp (blowupTangent ε (Fin.snoc y x))), ?_, fun i w => ?_⟩
    · rw [radialForm, if_pos (by rwa [Fin.snoc_last]),
        newPosition_snoc h₂ C K hs hS ho hy hys hxr hxd, hρi, hc, pointsPullback, hc]
    · refine (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
        (fderiv_newPosition_last h₁ h₂ C K hs hS ho hy hys hxr hxd w)).trans ?_
      rw [hρi, PiLp.smul_apply, smul_eq_mul]
  · have hxd : ε x ∈ C.domain := by
      by_contra h
      exact hx (by rw [radialForm, if_neg (by rwa [Fin.snoc_last])])
    refine ⟨(C.chart_apply x hxd).1, ?_⟩
    by_contra h
    refine hx ?_
    rw [radialForm, if_pos (by rwa [Fin.snoc_last]),
      newPosition_snoc h₂ C K hs hS ho hy hys hxr hxd, radialWeight_eq_zero, zero_mul, zero_smul]
    rw [hρi, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, ← div_eq_inv_mul, le_div_iff₀ hρ0,
      one_mul]
    rwa [mem_ball, not_lt, dist_eq_norm] at h

end QuantisationTheory.BVBFV

end
