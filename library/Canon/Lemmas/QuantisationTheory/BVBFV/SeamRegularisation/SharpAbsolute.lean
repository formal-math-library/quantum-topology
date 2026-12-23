/-
Smooth forms of heights and their absolute values have sharp orders.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpStrata

/-!
# Smooth forms at the absolute heights

Let a form be smooth in a parameter, heights and their absolute values.  On each stratum the
absolute values are linear in the heights, so the form read in the heights alone is the pull-back
by a linear map which is constant on the stratum.  Each part vanishes to first order in the
heights which do not occur among the vectors, so the form has sharp orders at order zero, and
off the strata its differential is read from that of the given form.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.signLift`: the heights and their multiples.
* `QuantisationTheory.BVBFV.SeamRegularisation.signFamily`: a form at the absolute heights.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_of_eq_zero`: a smooth function vanishing
  with some of the heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.isSharp_signFamily`: the sharp orders.
* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffAt_signFamily`: off the strata.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} {p : ℕ} {U : Set X}

section Vanishing

variable [Fintype ι] [DecidableEq ι] {f : X × (ι → ℝ) → W}

omit [NormedSpace ℝ X] [NormedSpace ℝ W] [Fintype ι] [DecidableEq ι] in
/-- A function smooth for all heights is bounded on boxes of them, locally in the point. -/
theorem exists_bound_box (hU : IsOpen U) (hf : ContinuousOn f (U ×ˢ univ)) {x : X} (hx : x ∈ U)
    (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ᶠ u in 𝓝 x, ∀ t : ι → ℝ, (∀ i, t i ∈ Icc 0 B) → ‖f (u, t)‖ ≤ C := by
  have hK : IsCompact (({x} : Set X) ×ˢ univ.pi fun _ : ι => Icc (0 : ℝ) B) :=
    isCompact_singleton.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.mono (prod_mono (singleton_subset_iff.2 hx) (subset_univ _)))
  have hO : IsOpen (U ×ˢ univ ∩ (fun z => ‖f z‖) ⁻¹' Iio (max M 0 + 1)) :=
    hf.norm.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Iio
  obtain ⟨A, T, hA, -, hxA, hT, hAT⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := B)) hO fun z hz => by
      refine ⟨⟨(mem_singleton_iff.1 hz.1) ▸ hx, mem_univ _⟩, ?_⟩
      exact lt_of_le_of_lt ((hM z hz).trans (le_max_left _ _)) (lt_add_one _)
  refine ⟨max M 0 + 1, by positivity, (hA.eventually_mem (hxA rfl)).mono fun u hu t ht => ?_⟩
  exact (hAT (show (u, t) ∈ A ×ˢ T from ⟨hu, hT fun i _ => ht i⟩)).2.le

omit [DecidableEq ι] in
/-- A smooth function vanishing with each height of a set has no derivative along the others
there. -/
theorem fderiv_eq_zero_of_eq_zero (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) {i : ι}
    (h0 : ∀ z ∈ U ×ˢ (univ : Set (ι → ℝ)), z.2 i = 0 → f z = 0) {z : X × (ι → ℝ)}
    (hz : z ∈ U ×ˢ (univ : Set (ι → ℝ))) (hzi : z.2 i = 0) {d : X × (ι → ℝ)} (hd : d.2 i = 0) :
    fderiv ℝ f z d = 0 := by
  have hO : IsOpen (U ×ˢ (univ : Set (ι → ℝ))) := hU.prod isOpen_univ
  have hl : HasDerivAt (fun s : ℝ => f (z + s • d)) (fderiv ℝ f z d) 0 :=
    ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt d
  refine hl.unique ((hasDerivAt_const (0 : ℝ) (0 : W)).congr_of_eventuallyEq ?_)
  have hc : Continuous fun s : ℝ => z + s • d := by fun_prop
  filter_upwards [(hO.preimage hc).mem_nhds (show (0 : ℝ) ∈ _ by simpa using hz)] with s hs
  exact h0 _ hs (by simp [hzi, hd])

/-- A smooth function vanishing with each height of a set is bounded by their product. -/
theorem exists_bound_prod (hU : IsOpen U) {x : X} (hx : x ∈ U) (B : ℝ) (A : Finset ι) :
    ∀ {f : X × (ι → ℝ) → W}, ContDiffOn ℝ ∞ f (U ×ˢ univ) →
      (∀ i ∈ A, ∀ z ∈ U ×ˢ (univ : Set (ι → ℝ)), z.2 i = 0 → f z = 0) →
      ∃ C, 0 ≤ C ∧ ∀ᶠ u in 𝓝 x, ∀ t : ι → ℝ, (∀ i, t i ∈ Icc 0 B) →
        ‖f (u, t)‖ ≤ C * ∏ i ∈ A, t i := by
  induction A using Finset.induction_on with
  | empty =>
    intro f hf _
    simpa using exists_bound_box hU hf.continuousOn hx B
  | insert j A hj ih =>
    intro f hf h0
    have hO : IsOpen (U ×ˢ (univ : Set (ι → ℝ))) := hU.prod isOpen_univ
    obtain ⟨C, hC0, hC⟩ := ih (f := fun z => fderiv ℝ f z ((0 : X), Pi.single j 1))
      ((hf.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const) fun i hi z hz hzi =>
        fderiv_eq_zero_of_eq_zero hU hf (h0 i (Finset.mem_insert_of_mem hi)) hz hzi
          (Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj) _)
    refine ⟨C, hC0, (hC.and (hU.eventually_mem hx)).mono fun u ⟨hu, huU⟩ t ht => ?_⟩
    have hd : ∀ a ∈ Icc 0 (t j), HasDerivWithinAt (fun a => f (u, update t j a))
        (fderiv ℝ f (u, update t j a) ((0 : X), Pi.single j 1)) (Icc 0 (t j)) a := fun a _ => by
      have hp : HasDerivAt (fun a : ℝ => ((u, update t j a) : X × (ι → ℝ)))
          ((0 : X), Pi.single j (1 : ℝ)) a :=
        (hasDerivAt_const a u).prodMk (hasDerivAt_pi.2 fun i => by
          by_cases hi : i = j
          · subst hi
            simpa using hasDerivAt_id' a
          · simpa [hi] using hasDerivAt_const a (t i))
      exact (((hf.contDiffAt (hO.mem_nhds ⟨huU, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt a hp).hasDerivWithinAt
    have hprod : ∀ a, ∏ i ∈ A, update t j a i = ∏ i ∈ A, t i := fun a =>
      Finset.prod_congr rfl fun i hi => update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (C := C * ∏ i ∈ A, t i) (fun a ha => by
        rw [← hprod a]
        refine hu _ fun i => ?_
        by_cases hi : i = j
        · subst hi
          rw [update_self]
          exact ⟨ha.1, ha.2.le.trans (ht i).2⟩
        · rw [update_of_ne hi]
          exact ht i) (t j) (right_mem_Icc.2 (ht j).1)
    rw [update_eq_self, h0 j (Finset.mem_insert_self j A) (u, update t j 0)
      ⟨huU, mem_univ _⟩ (update_self j 0 t), sub_zero, sub_zero] at hb
    rwa [Finset.prod_insert hj, mul_comm (t j), ← mul_assoc]

/-- **A smooth function vanishing with some of the heights** grows of every order at least `-1`
which is not negative in the others. -/
theorem hasOrder_of_eq_zero (hU : IsOpen U) :
    ∀ {r : ℕ} {k : ι → ℝ} {f : X × (ι → ℝ) → W}, ContDiffOn ℝ ∞ f (U ×ˢ univ) →
      (∀ i, -1 ≤ k i) →
      (∀ i, k i < 0 → ∀ z ∈ U ×ˢ (univ : Set (ι → ℝ)), z.2 i = 0 → f z = 0) →
      HasOrder U r k f
  | 0, k, f, hf, hk, h0 => hasOrder_zero.2 fun x hx B => by
    classical
    set A := Finset.univ.filter fun i => k i < 0 with hA
    obtain ⟨C, hC0, hC⟩ :=
      exists_bound_prod hU hx B A hf fun i hi => h0 i (Finset.mem_filter.1 hi).2
    refine ⟨C * ∏ i, B ^ (if k i < 0 then 1 + k i else k i), hC.mono fun u hu t ht => ?_⟩
    refine (hu t fun i => ⟨(ht i).1.le, (ht i).2⟩).trans ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [hA, Finset.prod_filter]
    refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
    · split_ifs
      exacts [(ht i).1.le, zero_le_one]
    have hpos := Real.rpow_nonneg (ht i).1.le (-k i)
    by_cases hi : k i < 0
    · simp only [hi, if_true]
      calc t i = t i ^ ((1 + k i) + -k i) := by simp
        _ = t i ^ (1 + k i) * t i ^ (-k i) := Real.rpow_add (ht i).1 _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ht i).1.le (ht i).2 (by linarith [hk i])) hpos
    · simp only [hi, if_false]
      calc (1 : ℝ) = t i ^ (k i + -k i) := by simp
        _ = t i ^ k i * t i ^ (-k i) := Real.rpow_add (ht i).1 _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ht i).1.le (ht i).2 (not_lt.1 hi)) hpos
  | r + 1, k, f, hf, hk, h0 => by
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) (U ×ˢ univ) := fun v =>
      (hf.fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_apply contDiffOn_const
    refine hasOrder_succ.2 ⟨hasOrder_of_eq_zero hU hf hk h0,
      fun v => hasOrder_of_eq_zero hU (hd _) hk fun i hi z hz hzi =>
        fderiv_eq_zero_of_eq_zero hU hf (h0 i hi) hz hzi rfl,
      fun j => hasOrder_of_eq_zero hU (hd _) (fun i => ?_) fun i hi z hz hzi => ?_⟩
    · rw [Pi.add_apply, Pi.single_apply]
      split <;> linarith [hk i]
    · have hij : i ≠ j := fun e => by
        subst e
        simp only [Pi.add_apply, Pi.single_eq_same] at hi
        linarith [hk i]
      simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hi
      exact fderiv_eq_zero_of_eq_zero hU hf (h0 i hi) hz hzi (Pi.single_eq_of_ne hij _)

end Vanishing

variable {κ : Type*} {b : Basis κ ℝ X} [Fintype ι] [DecidableEq ι]

/-- **The parts of a smooth form have sharp orders.** -/
theorem hasOrder_strataPart_of_contDiffOn
    {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (S : Finset ι) (c : S → Bool) (w : Fin p → κ ⊕ S)
    (r : ℕ) :
    HasOrder U r (sharpOrder 0 w) fun z => strataPart S c F z fun s => heightVector b (w s) := by
  classical
  have hn : ∀ (s : Fin p) (i : S), 0 ≤ normalOrder (w s) i := fun s i => by
    rcases w s with a | a
    · simp [normalOrder]
    · simp only [normalOrder, Sum.elim_inr, Pi.single_apply]
      split <;> norm_num
  refine hasOrder_of_eq_zero hU ?_ (fun i => ?_) fun j hj z hz hzj => ?_
  · have hS : ContDiffOn ℝ ∞ (strataPart S c F) (U ×ˢ univ) := by
      rw [strataPart_eq_sum]
      refine ContDiffOn.sum fun T _ => ContDiffOn.const_smul _ ?_
      rw [linearPullback_comp]
      exact contDiffOn_linearPullback _ hF fun y hy => ⟨hy.1, mem_univ _⟩
    exact (ContinuousAlternatingMap.apply ℝ (X × (S → ℝ)) ℝ
      fun s => heightVector b (w s)).contDiff.comp_contDiffOn hS
  · simp only [sharpOrder, normalCount, Finset.sum_apply, zero_sub]
    linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hn s i]
  -- a height which does not occur
  have hw : ∀ s, w s ≠ Sum.inr j := fun s hs => by
    have h1 := Finset.single_le_sum (fun s (_ : s ∈ Finset.univ) => hn s j) (Finset.mem_univ s)
    simp only [sharpOrder, normalCount, Finset.sum_apply] at hj
    simp only [hs, normalOrder, Sum.elim_inr, Pi.single_eq_same] at h1 hj
    linarith
  have hkeep : ∀ (T : Finset ι) (v : X × (S → ℝ)), (j : ι) ∉ T → v.2 j = 0 →
      keepHeights (insert (j : ι) T) (signedHeights S c v) =
        (keepHeights T (signedHeights S c v) : X × (ι → ℝ)) := fun T v hT hv => by
    rw [keepHeights_apply, keepHeights_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i = j
    · subst hi
      simp [hT, signedHeights_apply, hv]
    · simp [hi]
  have hv : ∀ s, (heightVector b (w s) : X × (S → ℝ)).2 j = 0 := fun s => by
    rcases hs : w s with a | a
    · simp [heightVector]
    · exact Pi.single_eq_of_ne (fun e => hw s (hs.trans (congrArg Sum.inr e.symm))) _
  set g : Finset ι → ℝ := fun T => F (keepHeights T (signedHeights S c z))
    fun s => keepHeights T (signedHeights S c (heightVector b (w s))) with hg
  have hsum : strataPart S c F z (fun s => heightVector b (w s)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * g T := by
    simp only [strataPart, stratumSum, linearPullback,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hg, comp_def]
  rw [hsum]
  conv_lhs => rw [← Finset.insert_erase j.2]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase (j : ι) S), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  have hjT : (j : ι) ∉ T := fun h => Finset.notMem_erase (j : ι) S (hT h)
  have hgT : g (insert (j : ι) T) = g T := by
    simp only [hg, hkeep T z hjT hzj, fun s => hkeep T _ hjT (hv s)]
  rw [hgT, Finset.insert_erase j.2, Finset.sdiff_insert,
    ← Finset.card_erase_add_one (show (j : ι) ∈ S \ T from Finset.mem_sdiff.2 ⟨j.2, hjT⟩)]
  ring

/-- The heights and their multiples by `σ`. -/
def signLift (σ : ι → ℝ) : X × (ι → ℝ) →L[ℝ] X × ((ι → ℝ) × (ι → ℝ)) :=
  (ContinuousLinearMap.id ℝ X).prodMap ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod
    (ContinuousLinearMap.pi fun i => σ i • ContinuousLinearMap.proj i))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signLift_apply (σ : ι → ℝ) (z : X × (ι → ℝ)) :
    signLift σ z = (z.1, (z.2, fun i => σ i * z.2 i)) :=
  rfl

/-- A form of heights and their absolute values, read in the heights: on each stratum its
pull-back by the signs there. -/
def signFamily (J : X × ((ι → ℝ) × (ι → ℝ)) → (X × ((ι → ℝ) × (ι → ℝ))) [⋀^Fin p]→L[ℝ] ℝ)
    (z : X × (ι → ℝ)) : (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  linearPullback (signLift fun i => (SignType.sign (z.2 i) : ℝ)) J z

variable {J : X × ((ι → ℝ) × (ι → ℝ)) → (X × ((ι → ℝ) × (ι → ℝ))) [⋀^Fin p]→L[ℝ] ℝ}

/-- **Smooth forms at the absolute heights have sharp orders.** -/
theorem isSharp_signFamily (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J (U ×ˢ univ)) :
    IsSharp b U 0 (signFamily J) := by
  classical
  -- the signs on a stratum
  set σ : (S : Finset ι) → (S → Bool) → ι → ℝ := fun S c i =>
    if h : i ∈ S then (if c ⟨i, h⟩ then 1 else -1) else 0
  have hFl : ∀ S c, ContDiffOn ℝ ∞ (linearPullback (signLift (σ S c)) J)
      (U ×ˢ (univ : Set (ι → ℝ))) := fun S c =>
    contDiffOn_linearPullback _ hJ fun y hy => ⟨hy.1, mem_univ _⟩
  -- both forms on the strata below
  have hat : ∀ (S : Finset ι) (c : S → Bool) (T : Finset ι) (y : X × (S → ℝ)), T ⊆ S →
      (∀ i, 0 < y.2 i) → ∀ v : Fin p → X × (S → ℝ),
      signFamily J (keepHeights T (signedHeights S c y))
          (fun s => keepHeights T (signedHeights S c (v s))) =
        linearPullback (signLift (σ S c)) J (keepHeights T (signedHeights S c y))
          (fun s => keepHeights T (signedHeights S c (v s))) := by
    intro S c T y hT hy v
    have hkey : ∀ u : X × (S → ℝ),
        signLift (fun i => (SignType.sign ((keepHeights T (signedHeights S c y)).2 i) : ℝ))
            (keepHeights T (signedHeights S c u)) =
          signLift (σ S c) (keepHeights T (signedHeights S c u)) := fun u => by
      simp only [signLift_apply, keepHeights_apply, signedHeights_apply]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
      by_cases hi : i ∈ T
      · have hiS := hT hi
        by_cases hc : c ⟨i, hiS⟩ <;>
          simp [σ, hi, hiS, hc, hy ⟨i, hiS⟩, sign_pos, sign_neg]
      · simp [hi]
    simp only [signFamily, linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      comp_def, hkey]
  refine ⟨hU, fun S c => ?_, fun S c w r => ?_⟩
  · refine ((contDiffOn_linearPullback (signedHeights S c) (hFl S c)
      fun y hy => ⟨hy.1, mem_univ _⟩).congr fun y hy => ?_)
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hS : ∀ u : X × (S → ℝ), keepHeights S (signedHeights S c u) = signedHeights S c u :=
      fun u => by
        rw [keepHeights_apply, signedHeights_apply]
        exact Prod.ext rfl (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
    have h := hat S c S y subset_rfl (fun i => hy.2 i (mem_univ _)) v
    simp only [hS] at h
    exact h
  · refine (hasOrder_strataPart_of_contDiffOn (b := b) hU (hFl S c) S c w r).congr hU fun y hy => ?_
    simp only [strataPart, stratumSum, linearPullback,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, comp_def]
    refine Finset.sum_congr rfl fun T hT => congrArg _ ?_
    exact (hat S c T y (Finset.mem_powerset.1 hT) (fun i => hy.2 i (mem_univ _)) _).symm

omit [DecidableEq ι] in
/-- Off the strata the form is near each point a pull-back by constant signs. -/
theorem eventuallyEq_signFamily {z : X × (ι → ℝ)} (hz : ∀ i, z.2 i ≠ 0) :
    signFamily J =ᶠ[𝓝 z] linearPullback (signLift fun i => (SignType.sign (z.2 i) : ℝ)) J := by
  have h : ∀ᶠ y in 𝓝 z, ∀ i, SignType.sign (y.2 i) = SignType.sign (z.2 i) :=
    eventually_all.2 fun i => by
      have hc : Continuous fun y : X × (ι → ℝ) => y.2 i := by fun_prop
      rcases lt_or_gt_of_ne (hz i) with hi | hi
      · exact (hc.continuousAt.eventually_lt continuousAt_const hi).mono fun y hy => by
          simp [sign_neg hy, sign_neg hi]
      · exact (continuousAt_const.eventually_lt hc.continuousAt hi).mono fun y hy => by
          simp [sign_pos hy, sign_pos hi]
  exact h.mono fun y hy => by simp only [signFamily, linearPullback, hy]

omit [DecidableEq ι] in
/-- **Off the strata the form is smooth and its differential is that of the given form, at the
absolute heights.** -/
theorem contDiffAt_signFamily (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J (U ×ˢ univ))
    {z : X × (ι → ℝ)} (hzU : z.1 ∈ U) (hz : ∀ i, z.2 i ≠ 0) :
    ContDiffAt ℝ ∞ (signFamily J) z ∧ extDeriv (signFamily J) z = signFamily (extDeriv J) z := by
  set Λ := (signLift fun i => (SignType.sign (z.2 i) : ℝ) :
    X × (ι → ℝ) →L[ℝ] X × ((ι → ℝ) × (ι → ℝ)))
  have hm : U ×ˢ (univ : Set ((ι → ℝ) × (ι → ℝ))) ∈ 𝓝 (Λ z) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hzU, mem_univ _⟩
  have he := eventuallyEq_signFamily (J := J) hz
  refine ⟨(((contDiffOn_linearPullback Λ hJ fun y (hy : y ∈ U ×ˢ (univ : Set (ι → ℝ))) =>
      ⟨hy.1, mem_univ _⟩).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hzU, mem_univ _⟩)
      ).congr_of_eventuallyEq he), ?_⟩
  rw [he.extDeriv_eq, extDeriv_linearPullback Λ ((hJ.contDiffAt hm).differentiableAt (by simp))]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation

end
