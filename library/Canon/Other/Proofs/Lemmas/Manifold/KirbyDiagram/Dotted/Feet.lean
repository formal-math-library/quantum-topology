import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.RadialGerm
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBijection
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Feet of the saddles of a low system

Near a point of the axis of a saddle of index one the linear flow gives a box whose first
coordinate is the time. Read in the chart of the basin of the source it is a radial germ, and the
germs at different halves of axes have different directions.

## Main definitions

* `Canon.footSlab`: the flow box at a point of the axis.
* `Canon.footGerm`: the flow box read in the basin of the source.

## Main results

* `Canon.IsLowSystem.isRadialGerm_footGerm`
* `Canon.IsLowSystem.injective_footDir`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {m : ℕ}

/-- The sign of a coordinate of the flow box, chosen to make the box positive. -/
def footSign (σ : ℝ) (l : Fin (m + 1)) : ℝ := if 0 < σ ∧ (l : ℕ) = 1 then -1 else 1

/-- The flow box at the point `σ` of the first axis: a point of the slice at height `σ`, moved by
the linear flow, one coordinate of the slice reversed if that makes the box positive. -/
def footSlab (σ : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun l =>
    if l = 0 then exp (-z 0) * σ else exp (z 0) * (footSign σ l * z l)

/-- The first coordinate of the flow box. -/
@[simp]
theorem footSlab_apply_zero (σ : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    footSlab σ z 0 = exp (-z 0) * σ := by
  simp [footSlab]

/-- The other coordinates of the flow box. -/
@[simp]
theorem footSlab_apply_succ (σ : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) (l : Fin m) :
    footSlab σ z l.succ = exp (z 0) * (footSign σ l.succ * z l.succ) := by
  simp [footSlab, Fin.succ_ne_zero]

/-- The signs are units. -/
theorem abs_footSign (σ : ℝ) (l : Fin (m + 1)) : |footSign σ l| = 1 := by
  unfold footSign; split_ifs <;> simp

/-- The flow box starts at the point of the axis. -/
theorem footSlab_zero (σ : ℝ) :
    footSlab σ (0 : EuclideanSpace ℝ (Fin (m + 1))) = EuclideanSpace.single 0 σ := by
  ext l; refine Fin.cases ?_ ?_ l <;> simp [Fin.succ_ne_zero]

/-- The first coordinate of the flow box is the time. -/
theorem footSlab_eq_linFlow (σ : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    footSlab σ z = linFlow 1 (z 0) (footSlab σ (sliceIncl m (sliceProj m z))) := by
  ext l
  refine Fin.cases ?_ ?_ l <;> simp [linFlow_apply, morseSign]

/-- The flow box is a positive parametrisation near its centre. -/
theorem footSlab_positive (hm : 1 ≤ m) {σ : ℝ} (hσ : σ ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (footSlab (m := m) σ) 0 ∧
      PreservesOrientationAt (standardOrientation (m + 1)) (standardOrientation (m + 1))
        (footSlab (m := m) σ) 0 := by
  classical
  set d : Fin (m + 1) → ℝ := fun l => if l = 0 then -σ else footSign σ l
  set D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => WithLp.toLp 2 fun l => d l * z l
        map_add' := fun z w => by ext l; simp [mul_add]
        map_smul' := fun a z => by ext l; simp; ring }
  have hp : ∀ l, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (m + 1)) => z l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hs : ContDiff ℝ ∞ (footSlab (m := m) σ) := by
    refine (contDiff_piLp 2).2 fun l => ?_
    refine Fin.cases ?_ (fun c => ?_) l
    · simpa only [footSlab_apply_zero] using (hp 0).neg.exp.mul contDiff_const
    · simpa only [footSlab_apply_succ] using (hp 0).exp.mul (contDiff_const.mul (hp c.succ))
  have hder : HasFDerivAt (footSlab (m := m) σ) D 0 := by
    refine (hasStrictFDerivAt_euclidean.2 fun l => ?_).hasFDerivAt
    have hl := fun l' : Fin (m + 1) =>
      (EuclideanSpace.proj (𝕜 := ℝ) l').hasStrictFDerivAt
          (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
    refine Fin.cases ?_ (fun c => ?_) l
    · refine (((hl 0).neg.exp.mul_const σ).congr_fderiv ?_).congr_of_eventuallyEq
        (.of_forall fun z => ?_)
      · ext z; simp [D, d]
      · simp
    · refine (((hl 0).exp.mul ((hl c.succ).const_mul (footSign σ c.succ))).congr_fderiv
        ?_).congr_of_eventuallyEq (.of_forall fun z => ?_)
      · ext z; simp [D, d, Fin.succ_ne_zero]
      · simp
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    set b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b D.toLinearMap = Matrix.diagonal d := by
      ext i j
      rcases eq_or_ne i j with rfl | h <;>
        simp_all [LinearMap.toMatrix_apply, b, D]
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_succ,
      show d 0 = -σ from if_pos rfl,
      show (fun c : Fin m => d c.succ) = fun c => footSign σ c.succ from
        funext fun c => if_neg (Fin.succ_ne_zero c)]
    rcases lt_or_gt_of_ne hσ with h | h
    · simp [footSign, h.not_gt, neg_pos.2 h]
    · rw [Finset.prod_eq_single (⟨0, hm⟩ : Fin m) (fun c _ hc => ?_) (by simp)]
      · simp [footSign, h]
      · simp [footSign, show (c : ℕ) ≠ 0 from fun e => hc (Fin.ext e)]
  refine ⟨isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hs.contMDiff.contMDiffOn
    (mem_univ _) ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hder.fderiv]
    exact ((LinearMap.equivOfDetNeZero _ hdet.ne').bijective)
  · unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, hder.fderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet

/-- A point off the hyperplane of the other coordinates flows backwards to a slice at distance `η`
on its side, without the other coordinates growing. -/
theorem exists_slice {η : ℝ} {y : EuclideanSpace ℝ (Fin (m + 1))} (hy0 : y 0 ≠ 0)
    (hy : |y 0| ≤ η) :
    ∃ (b : Bool) (s : ℝ) (z : EuclideanSpace ℝ (Fin (m + 1))), (∀ l, |z l| ≤ |y l|) ∧ z 0 = 0 ∧
      0 ≤ s ∧ linFlow 1 s (footSlab (cond b η (-η)) z) = y := by
  have hpos : 0 < |y 0| := abs_pos.2 hy0
  set s := log (η / |y 0|)
  have hexp : exp s = η / |y 0| := exp_log (div_pos (hpos.trans_le hy) hpos)
  have hs : 0 ≤ s := log_nonneg ((one_le_div hpos).2 hy)
  have hη : η ≠ 0 := (hpos.trans_le hy).ne'
  set b := decide (0 < y 0)
  set σ := cond b η (-η)
  refine ⟨b, s, sliceIncl m (WithLp.toLp 2 fun l => exp (-s) * (footSign σ l.succ * y l.succ)),
    fun l => ?_, sliceIncl_zero _, hs, ?_⟩
  · refine Fin.cases (by simp) (fun c => ?_) l
    rw [sliceIncl_succ, WithLp.ofLp_toLp, abs_mul, abs_mul, abs_footSign, one_mul, abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 hs))
  · ext l
    refine Fin.cases ?_ (fun c => ?_) l
    · simp only [linFlow_apply, footSlab_apply_zero, sliceIncl_zero, neg_zero, exp_zero, one_mul,
        morseSign, Fin.val_zero, zero_lt_one, if_true, neg_mul, exp_neg, hexp]
      rcases lt_or_gt_of_ne hy0 with h | h
      · simp [b, not_lt_of_gt h, abs_of_neg h]; field_simp
      · simp [b, h, abs_of_pos h]; field_simp
    · simp only [linFlow_apply, footSlab_apply_succ, sliceIncl_zero, exp_zero, one_mul,
        sliceIncl_succ, morseSign, Fin.val_succ]
      have hsq : footSign σ c.succ * footSign σ c.succ = 1 := by
        rw [← abs_mul_abs_self, abs_footSign, one_mul]
      simp only [show ¬((c : ℕ) + 1 < 1) by omega, if_false, one_mul, exp_neg]
      field_simp
      linear_combination (y c.succ) * hsq

/-- The points of the first axis in a box. -/
theorem single_mem_coordBox {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : |σ| ≤ r) :
    (EuclideanSpace.single 0 σ : EuclideanSpace ℝ (Fin (m + 1))) ∈ coordBox r := fun l => by
  refine Fin.cases ?_ (fun c => ?_) l <;> simp [hσ, hr.le, Fin.succ_ne_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M]

/-- The flow box at a point of the axis of a saddle, read in the basin of the source. -/
def footGerm (E : EuclideanSpace ℝ (Fin (m + 1)) → M)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  invFun E (c.symm (footSlab σ z))

namespace IsLowSystem

variable [T2Space M] {o : ManifoldOrientation (𝓡 (m + 1)) M}
  {X : M → EuclideanSpace ℝ (Fin (m + 1))} {φ : ℝ → M → M} {p : M} {κ : Type*} {v : κ → M}
  (h : IsLowSystem X φ p v)
include h

section Saddle

variable {u : κ} {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))}
  (hc : IsLinearChart X (v u) 1 c) {r : ℝ} (hr : 0 < r) (hsub : coordBox r ⊆ c.target)
include hc hr hsub

/-- The points of the first axis tend to the saddle. -/
theorem tendsto_atTop_single {σ : ℝ} (hσ : |σ| ≤ r) :
    Tendsto (fun t => φ t (c.symm (EuclideanSpace.single 0 σ))) atTop (𝓝 (v u)) := by
  have hb := single_mem_coordBox (m := m) hr hσ
  refine (hc.tendsto_atTop_iff h.isFlow h.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  rw [h.isFlow.map_zero]
  refine ⟨c.map_target (hsub hb), by rw [c.right_inv (hsub hb)]; exact hb, fun l hl => ?_⟩
  rw [c.right_inv (hsub hb)]
  rw [morseSign_eq_one_iff] at hl
  have : l ≠ 0 := fun e => by simp [e] at hl
  simp [this]

/-- The points of the first axis, other than the origin, come from the source and differ from
it. -/
theorem tendsto_atBot_single {σ : ℝ} (hσ : |σ| ≤ r) (h0 : σ ≠ 0) :
    Tendsto (fun t => φ t (c.symm (EuclideanSpace.single 0 σ))) atBot (𝓝 p) ∧
      c.symm (EuclideanSpace.single 0 σ) ≠ p := by
  have hlim := h.tendsto_atTop_single hc hr hsub hσ
  have hne : c.symm (EuclideanSpace.single 0 σ) ≠ v u := fun e => h0 (by
    have H := congrArg c e
    rw [c.right_inv (hsub (single_mem_coordBox (m := m) hr hσ)), hc.map_center] at H
    simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y 0) H)
  refine ⟨h.branch u _ hne hlim, fun e => ?_⟩
  rw [e] at hlim
  simp only [h.flow_source] at hlim
  exact h.saddle_ne_source u (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- In a box, the points with first coordinate zero come from the saddle. -/
theorem tendsto_atBot_slice {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ coordBox r)
    (h0 : y 0 = 0) : Tendsto (fun t => φ t (c.symm y)) atBot (𝓝 (v u)) := by
  refine (hc.tendsto_atBot_iff h.isFlow h.contMDiff_field hr hsub).2 ⟨0, ?_⟩
  rw [h.isFlow.map_zero]
  refine ⟨c.map_target (hsub hy), by rw [c.right_inv (hsub hy)]; exact hy, fun l hl => ?_⟩
  rw [c.right_inv (hsub hy)]
  rw [morseSign_eq_neg_one_iff] at hl
  rwa [show l = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]

/-- On one orbit there are no points of both halves of the axis. -/
theorem pos_of_flow_single {σ τ t : ℝ} (hσ : |σ| ≤ r) (hτ : |τ| ≤ r) (hτ0 : τ ≠ 0)
    (he : c.symm (EuclideanSpace.single 0 σ) = φ t (c.symm (EuclideanSpace.single 0 τ))) :
    0 < σ * τ := by
  have hbs := single_mem_coordBox (m := m) hr hσ
  have hbt := single_mem_coordBox (m := m) hr hτ
  have hz : ∀ (ρ : ℝ) (l : Fin (m + 1)), morseSign 1 l = 1 →
      (EuclideanSpace.single 0 ρ : EuclideanSpace ℝ (Fin (m + 1))) l = 0 := fun ρ l hl => by
    rw [morseSign_eq_one_iff] at hl
    have : l ≠ 0 := fun e => by simp [e] at hl
    simp [this]
  rcases le_total 0 t with ht | ht
  · have hm := linFlow_mem_coordBox_of_zero (d := 1) (t := t) (.inl rfl) hbt (hz τ) (by simpa)
    rw [hc.flow_symm h.isFlow h.contMDiff_field hsub hbt hm] at he
    have := congrArg (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y 0)
      (c.symm.injOn (hsub hbs) (hsub hm) he)
    simp [morseSign] at this
    rw [this, mul_assoc]
    exact mul_pos (exp_pos _) (mul_self_pos.2 hτ0)
  · have hm := linFlow_mem_coordBox_of_zero (d := 1) (t := -t) (.inl rfl) hbs (hz σ) (by simpa)
    have he' := congrArg (φ (-t)) he
    rw [h.isFlow.neg_apply, hc.flow_symm h.isFlow h.contMDiff_field hsub hbs hm] at he'
    have := congrArg (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y 0)
      (c.symm.injOn (hsub hm) (hsub hbt) he')
    simp [morseSign] at this
    have hσ0 : σ ≠ 0 := fun e => hτ0 (by rw [← this, e, mul_zero])
    rw [← this, ← mul_assoc, mul_comm σ, mul_assoc]
    exact mul_pos (exp_pos _) (mul_self_pos.2 hσ0)

omit [T2Space M] h in
/-- The chart inverse of a positive chart is positive on the box. -/
theorem preservesOrientationAt_symm
    (hpos : PreservesOrientationAt (standardOrientation (m + 1)) o c.symm 0)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ coordBox r) :
    PreservesOrientationAt (standardOrientation (m + 1)) o c.symm y := by
  have hconv : Convex ℝ (coordBox r : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [show coordBox r = ⋂ l, (EuclideanSpace.proj (𝕜 := ℝ) l :
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap ⁻¹' Icc (-r) r from by
        ext y; simp [coordBox, abs_le]]
    exact convex_iInter fun l => (convex_Icc _ _).linear_preimage _
  exact PreservesOrientationAt.of_isPreconnected hconv.isPreconnected
    (fun w hw => (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas
      (hsub hw)).contMDiffAt.of_le (by simp))
    (fun w hw => bijective_differential
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hsub hw)) (by simp))
    (fun l => by simpa using hr.le) hpos hy

/-- The flow box at a foot, read in the basin, is a radial germ. -/
theorem isRadialGerm_footGerm (hm : 1 ≤ m) {E : EuclideanSpace ℝ (Fin (m + 1)) → M}
    (hE : IsPositiveBasinMap o φ p E)
    (hpos : PreservesOrientationAt (standardOrientation (m + 1)) o c.symm 0)
    {σ : ℝ} (hσ : |σ| < r) (h0 : σ ≠ 0) : IsRadialGerm (footGerm E c σ) := by
  have hb : footSlab σ (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ coordBox r := by
    rw [footSlab_zero]; exact single_mem_coordBox (m := m) hr hσ.le
  have hbot := h.tendsto_atBot_single hc hr hsub hσ.le h0
  have hrange : c.symm (footSlab σ 0) ∈ range E := by
    rw [footSlab_zero, hE.range_eq]; exact hbot.1
  have hs : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c.symm (footSlab σ 0) :=
    isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hsub hb)
  obtain ⟨hfd, hfo⟩ := footSlab_positive (m := m) hm h0
  have h2 : IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (c.symm ∘ footSlab σ) 0 :=
    hfd.comp (K := 𝓡 (m + 1)) (P := M) (g := c.symm) (hg := hs)
  refine ⟨h2.comp (K := 𝓡 (m + 1)) (P := EuclideanSpace ℝ (Fin (m + 1))) (g := invFun E)
    (hg := hE.isLocalDiffeomorphAt_invFun hrange), fun e => hbot.2 ?_, ?_, ?_⟩
  · have := congrArg E e
    rwa [footGerm, invFun_eq hrange, hE.map_zero, footSlab_zero] at this
  · have hop : IsOpen {y : EuclideanSpace ℝ (Fin (m + 1)) | ∀ l, |y l| < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs continuous_const
    have hz : footSlab σ (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ {y | ∀ l, |y l| < r} := by
      rw [footSlab_zero]
      intro l
      refine Fin.cases ?_ (fun c => ?_) l <;> simp [hσ, hr, Fin.succ_ne_zero]
    have hfc := hfd.contMDiffAt.continuousAt
    have h3 : Tendsto (fun z => sliceIncl m (sliceProj m z)) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((sliceIncl m).continuous.comp (sliceProj m).continuous).tendsto 0
    filter_upwards [hfc.eventually (hop.mem_nhds hz),
      h3.eventually (hfc.eventually (hop.mem_nhds hz)),
      h3.eventually (h2.contMDiffAt.continuousAt.preimage_mem_nhds
        (hE.isLocalDiffeomorph.isOpen_range.mem_nhds hrange))] with z hz1 hz2 hz3
    change invFun E (c.symm (footSlab σ z)) = exp (z 0) • invFun E (c.symm _)
    have e := footSlab_eq_linFlow σ z
    rw [← hE.invFun_flow (x := c.symm (footSlab σ (sliceIncl m (sliceProj m z)))) hz3 (z 0),
      hc.flow_symm h.isFlow h.contMDiff_field hsub (fun l => (hz2 l).le)
        (e ▸ fun l => (hz1 l).le), ← e]
  · exact (hE.preservesOrientationAt_invFun hrange).comp (f := c.symm ∘ footSlab σ)
      ((preservesOrientationAt_symm hc hr hsub hpos hb).comp hfo
        (hs.mdifferentiableAt (by simp)) (hfd.mdifferentiableAt (by simp)))
      ((hE.isLocalDiffeomorphAt_invFun hrange).mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))

end Saddle

/-- Feet of different halves of axes have different directions. -/
theorem injective_footDir {E : EuclideanSpace ℝ (Fin (m + 1)) → M} (hE : IsPositiveBasinMap o φ p E)
    {c : κ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))} {r η : κ → ℝ}
    (hc : ∀ u, IsLinearChart X (v u) 1 (c u)) (hsub : ∀ u, coordBox (r u) ⊆ (c u).target)
    (hη : ∀ u, 0 < η u) (hηr : ∀ u, η u ≤ r u) :
    Injective fun i : κ × Bool =>
      sphereDir (footGerm E (c i.1) (cond i.2 (η i.1) (-η i.1)) 0) := by
  have hr : ∀ u, 0 < r u := fun u => (hη u).trans_le (hηr u)
  set σ : κ × Bool → ℝ := fun i => cond i.2 (η i.1) (-η i.1)
  have habs : ∀ i, |σ i| ≤ r i.1 := fun i => by
    rcases i with ⟨u, _ | _⟩ <;> simp [σ, abs_of_pos (hη u), hηr u]
  have hne : ∀ i, σ i ≠ 0 := fun i => by
    rcases i with ⟨u, _ | _⟩ <;> simp [σ, (hη u).ne']
  set P := fun i : κ × Bool => footGerm E (c i.1) (σ i) 0
  have hbot := fun i => h.tendsto_atBot_single (hc i.1) (hr i.1) (hsub i.1) (habs i) (hne i)
  have hval : ∀ i, E (P i) = (c i.1).symm (EuclideanSpace.single 0 (σ i)) := fun i => by
    simp only [P, footGerm, footSlab_zero]
    exact invFun_eq (show _ ∈ range E by rw [hE.range_eq]; exact (hbot i).1)
  have hP0 : ∀ i, P i ≠ 0 := fun i e => (hbot i).2 (by rw [← hval, e, hE.map_zero])
  intro a₁ a₂ e
  change sphereDir (P a₁) = sphereDir (P a₂) at e
  obtain ⟨t, ht⟩ : ∃ t, P a₁ = exp t • P a₂ := by
    refine ⟨log (‖P a₁‖ / ‖P a₂‖), ?_⟩
    have h1 := norm_pos_iff.2 (hP0 a₁)
    have h2 := norm_pos_iff.2 (hP0 a₂)
    rw [exp_log (div_pos h1 h2)]
    calc P a₁ = ‖P a₁‖ • (sphereDir (P a₂) : EuclideanSpace ℝ (Fin (m + 1))) := by
          rw [← e, norm_smul_sphereDir]
      _ = (‖P a₁‖ / ‖P a₂‖) • ‖P a₂‖ • (sphereDir (P a₂) : EuclideanSpace ℝ (Fin (m + 1))) := by
          rw [smul_smul, div_mul_cancel₀ _ h2.ne']
      _ = _ := by rw [norm_smul_sphereDir]
  have hxy := congrArg E ht
  rw [hE.map_exp_smul, hval, hval] at hxy
  have hlim := h.tendsto_atTop_single (hc a₂.1) (hr a₂.1) (hsub a₂.1) (habs a₂)
  rw [← h.isFlow.tendsto_atTop_iff_flow t, ← hxy] at hlim
  obtain ⟨u, b⟩ := a₁
  obtain ⟨u', b'⟩ := a₂
  obtain rfl : u = u' := h.injective (tendsto_nhds_unique
    (h.tendsto_atTop_single (hc u) (hr u) (hsub u) (habs (u, b))) hlim)
  have hpos := h.pos_of_flow_single (hc u) (hr u) (hsub u) (habs (u, b)) (habs (u, b'))
    (hne (u, b')) hxy
  have := hη u
  cases b <;> cases b' <;> simp only [σ, cond_false, cond_true] at hpos <;>
    first | rfl | nlinarith

end IsLowSystem

end Canon

end
