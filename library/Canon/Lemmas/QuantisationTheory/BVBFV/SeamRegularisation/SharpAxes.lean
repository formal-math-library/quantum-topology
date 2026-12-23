/-
Forms with sharp orders along two axes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpAxis
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpSides

/-!
# Two axes

A form with two heights which in each quadrant is the sum of two sides, each singular in one
height only and smooth in the other as a parameter, and which on the faces has the limits of
these, has sharp orders along the strata.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.heightParameter`: a height as a parameter.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isSharp_of_axes`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The height `j` as a parameter. -/
def heightParameter (j : ι) : X × (ι → ℝ) →L[ℝ] X × ℝ :=
  (ContinuousLinearMap.fst ℝ X (ι → ℝ)).prod
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X (ι → ℝ)))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem heightParameter_apply (j : ι) (z : X × (ι → ℝ)) :
    heightParameter j z = (z.1, z.2 j) :=
  rfl

variable {j : ι} (hall : ∀ l, l = j) (hU : IsOpen U)

include hall hU in
/-- Growth passes to parameter zero. -/
theorem hasOrder_comp_axisFace :
    ∀ {r : ℕ} {K : ι → ℝ} {g : (X × ℝ) × (Unit → ℝ) → W},
      ContDiffOn ℝ ∞ g ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) →
        HasOrder (U ×ˢ univ) r (fun _ => K j) g → HasOrder U r K (g ∘ axisFace j)
  | 0, K, g, _, h => hasOrder_zero.2 fun x hx B => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h (x, 0) ⟨hx, mem_univ _⟩ B
    have hc : Continuous fun u : X => ((u, (0 : ℝ)) : X × ℝ) := by fun_prop
    refine ⟨C, ((hc.tendsto x).eventually hC).mono fun u hu t ht => ?_⟩
    rw [Fintype.prod_eq_single j fun l hl => absurd (hall l) hl]
    simpa using hu (fun _ => t j) fun _ => ht j
  | r + 1, K, g, hg, h => by
    have hO := isOpen_axisDomain (X := X) hU
    have he : ∀ v, EqOn ((fun z => fderiv ℝ g z (axisFace j v)) ∘ axisFace j)
        (fun z => fderiv ℝ (g ∘ axisFace j) z v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v z hz => by
      simp only [comp_apply]
      rw [fderiv_comp z ((hg.contDiffAt (hO.mem_nhds (show axisFace j z ∈ _ from
        ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 j (mem_univ _)⟩))).differentiableAt (by simp))
          (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
      rfl
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v)
        ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
      (hg.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨hasOrder_comp_axisFace hg h0, fun v => ?_, fun l => ?_⟩
    · exact (hasOrder_comp_axisFace (K := K) (hd ((v, 0), 0)) (h1 (v, 0))).congr hU
        fun z hz => he (v, 0) hz
    · rw [hall l]
      refine (hasOrder_comp_axisFace (K := K + Pi.single j 1) (hd (0, Pi.single () 1)) ?_).congr
        hU fun z hz => ?_
      · convert h2 () using 1
        funext l
        simp
      · refine Eq.trans ?_ (he (0, Pi.single j 1) hz)
        simp only [comp_apply]
        congr 1
        exact Prod.ext (Prod.ext rfl (by simp)) (funext fun _ => by simp)

omit [Fintype ι] [DecidableEq ι] in
include hU in
/-- A smooth function is bounded on segments, locally in the point. -/
theorem exists_bound_smooth {f : X × ℝ → W} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) {x : X}
    (hx : x ∈ U) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ᶠ u in 𝓝 x, ∀ s ∈ Icc 0 B, ‖f (u, s)‖ ≤ C := by
  rcases le_total B 0 with hB | hB
  · refine ⟨‖f (x, 0)‖ + 1, by positivity, ?_⟩
    have hc : ContinuousAt (fun u => ‖f (u, 0)‖) x :=
      ((hf.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).comp
        (continuousAt_id.prodMk continuousAt_const)).norm
    refine (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun u hu s hs => ?_
    rw [show s = 0 from le_antisymm (hs.2.trans hB) hs.1]
    exact hu.le
  · have h0 : HasOrder (U ×ˢ (univ : Set ℝ)) 0 (0 : Unit → ℝ)
        (fun z : (X × ℝ) × (Unit → ℝ) => f z.1) := hasOrder_zero.2 fun z hz b => by
      have hc := (hf.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds hz)).norm
      refine ⟨‖f z‖ + 1, (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun u hu t _ => ?_⟩
      simpa using hu.le
    obtain ⟨C, hC0, hC⟩ := exists_bound_segment h0 hx (B + 1)
    refine ⟨C, hC0, hC.mono fun u hu s hs => ?_⟩
    simpa using hu s ⟨hs.1, hs.2.trans (by linarith)⟩ (fun _ => B + 1)
      fun _ => ⟨by linarith, le_rfl⟩

include hall hU in
/-- A smooth function of the parameter and the height grows of every order not negative. -/
theorem hasOrder_comp_heightParameter :
    ∀ {r : ℕ} {K : ι → ℝ} {f : X × ℝ → W}, ContDiffOn ℝ ∞ f (U ×ˢ univ) → 0 ≤ K j →
      HasOrder U r K (f ∘ heightParameter j)
  | 0, K, f, hf, hK => hasOrder_zero.2 fun x hx B => by
    obtain ⟨C, hC0, hC⟩ := exists_bound_smooth hU hf hx B
    refine ⟨C * B ^ K j, hC.mono fun u hu t ht => ?_⟩
    rw [Fintype.prod_eq_single j fun l hl => absurd (hall l) hl]
    have htj := ht j
    refine (hu (t j) ⟨htj.1.le, htj.2⟩).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC0 ?_
    rw [Real.rpow_neg htj.1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos htj.1 _)]
    exact Real.rpow_le_rpow htj.1.le htj.2 hK
  | r + 1, K, f, hf, hK => by
    have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) (U ×ˢ univ) := fun v =>
      (hf.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn ((fun z => fderiv ℝ f z (heightParameter j v)) ∘ heightParameter j)
        (fun z => fderiv ℝ (f ∘ heightParameter j) z v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v z hz => by
      simp only [comp_apply]
      rw [fderiv_comp z ((hf.contDiffAt (hO.mem_nhds ⟨hz.1, mem_univ _⟩)).differentiableAt
        (by simp)) (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
      rfl
    refine hasOrder_succ.2 ⟨hasOrder_comp_heightParameter hf hK, fun v => ?_, fun l => ?_⟩
    · exact (hasOrder_comp_heightParameter (hd _) hK).congr hU (he (v, 0))
    · rw [hall l]
      exact (hasOrder_comp_heightParameter (hd _) (by simp; linarith)).congr hU
        (he (0, Pi.single j 1))

include hall hU in
/-- Less its value at zero it vanishes of order one. -/
theorem hasOrder_sub_heightParameter :
    ∀ {r : ℕ} {K : ι → ℝ} {f : X × ℝ → W}, ContDiffOn ℝ ∞ f (U ×ˢ univ) → -1 ≤ K j →
      HasOrder U r K fun z => f (heightParameter j z) - f (z.1, 0)
  | 0, K, f, hf, hK => hasOrder_zero.2 fun x hx B => by
    have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    obtain ⟨C, hC0, hC⟩ := exists_bound_smooth hU
      (f := fun z => fderiv ℝ f z ((0 : X), (1 : ℝ)))
      ((hf.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const) hx B
    refine ⟨C * B ^ (1 + K j), (hC.and (hU.eventually_mem hx)).mono fun u ⟨hu, huU⟩ t ht => ?_⟩
    rw [Fintype.prod_eq_single j fun l hl => absurd (hall l) hl]
    have htj := ht j
    have hd : ∀ a ∈ Icc 0 (t j), HasDerivWithinAt (fun a => f (u, a))
        (fderiv ℝ f (u, a) ((0 : X), (1 : ℝ))) (Icc 0 (t j)) a := fun a _ => by
      have hp : HasDerivAt (fun a : ℝ => ((u, a) : X × ℝ)) ((0 : X), (1 : ℝ)) a :=
        (hasDerivAt_const a u).prodMk (hasDerivAt_id' a)
      exact (((hf.contDiffAt (hO.mem_nhds ⟨huU, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt a hp).hasDerivWithinAt
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (C := C) hd
      (fun a ha => hu a ⟨ha.1, ha.2.le.trans htj.2⟩) (t j) (right_mem_Icc.2 htj.1.le)
    rw [sub_zero] at hb
    refine hb.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc t j = t j ^ ((1 + K j) + -K j) := by simp
      _ = t j ^ (1 + K j) * t j ^ (-K j) := Real.rpow_add htj.1 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow htj.1.le htj.2 (by linarith))
        (Real.rpow_nonneg htj.1.le _)
  | r + 1, K, f, hf, hK => by
    have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) (U ×ˢ univ) := fun v =>
      (hf.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn (fun z => fderiv ℝ f (heightParameter j z) (heightParameter j v) -
          fderiv ℝ f (z.1, 0) (v.1, 0))
        (fun z => fderiv ℝ (fun z => f (heightParameter j z) - f (z.1, 0)) z v)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun v z hz => by
      have hd1 := ((hf.contDiffAt (hO.mem_nhds (show heightParameter j z ∈ _ from
        ⟨hz.1, mem_univ _⟩))).differentiableAt
          (by simp)).hasFDerivAt.comp z (heightParameter (X := X) j).hasFDerivAt
      have hd2 := ((hf.contDiffAt (hO.mem_nhds (show ((z.1, 0) : X × ℝ) ∈ _ from
        ⟨hz.1, mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt.comp z
          (((ContinuousLinearMap.fst ℝ X (ι → ℝ)).prod
            (0 : X × (ι → ℝ) →L[ℝ] ℝ)).hasFDerivAt (x := z))
      exact (DFunLike.congr_fun (hd1.sub hd2).fderiv v).symm
    refine hasOrder_succ.2 ⟨hasOrder_sub_heightParameter hf hK, fun v => ?_, fun l => ?_⟩
    · exact (hasOrder_sub_heightParameter (hd (v, 0)) hK).congr hU (he (v, 0))
    · rw [hall l]
      refine (hasOrder_comp_heightParameter hall hU (hd (heightParameter j (0, Pi.single j 1)))
        (by simp; linarith)).congr hU fun z hz => ?_
      refine Eq.trans ?_ (he (0, Pi.single j 1) hz)
      simp only [Function.comp_apply]
      rw [show (((0 : X), (Pi.single j 1 : ι → ℝ)).1, (0 : ℝ)) = (0 : X × ℝ) from rfl, map_zero,
        sub_zero]

section Axes

variable {U : Set X} {p : ℕ} {δ : ℝ} {κ : Type*} {b : Basis κ ℝ X}
  {F : X × (Fin 2 → ℝ) → (X × (Fin 2 → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {H : (Fin 2 → Bool) → Fin 2 →
    (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
  {L : (Fin 2 → Bool) → Fin 2 → X × ℝ → (X × ℝ) [⋀^Fin p]→L[ℝ] ℝ}

/-- The index in the set of all of `Fin 2`. -/
def axisIndex (j : Fin 2) : (Finset.univ : Finset (Fin 2)) :=
  ⟨j, Finset.mem_univ j⟩

/-- The index in its singleton. -/
def edgeIndex (j : Fin 2) : ({j} : Finset (Fin 2)) :=
  ⟨j, Finset.mem_singleton_self j⟩

/-- **Sharp orders from axes.** -/
theorem isSharp_of_axes (hU : IsOpen U) (hδ₀ : 0 ≤ δ) (hδ : δ < 1)
    (hH : ∀ c j, HasSideLimit (b.prod (Basis.singleton Unit ℝ)) (U ×ˢ univ) δ (H c j) (L c j))
    (hL : ∀ c j, ContDiffOn ℝ ∞ (L c j) (U ×ˢ univ))
    (hquad : ∀ c : Fin 2 → Bool, ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      linearPullback (signedHeights Finset.univ fun i => c i.1) F y =
        ∑ j, linearPullback (axisCoordinates (axisIndex j) (axisIndex j.rev)) (H c j) y)
    (hedge : ∀ (c : Fin 2 → Bool) (j : Fin 2), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      linearPullback (signedHeights {j} fun i => c i.1) F y =
        linearPullback (axisFace (edgeIndex j)) (H c j) y +
          linearPullback (heightParameter (edgeIndex j)) (L c j.rev) y)
    (hcorner : ∀ (c : Fin 2 → Bool) (y : X × ((∅ : Finset (Fin 2)) → ℝ)), y.1 ∈ U →
      linearPullback (signedHeights ∅ fun i => c i.1) F y = ∑ j, linearPullback
        ((ContinuousLinearMap.fst ℝ X _).prod 0 : X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ)
          (L c j) y) :
    IsSharp b U δ F := by
  classical
  have hUu : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  set G : (Fin 2 → Bool) → Fin 2 → (X × ℝ) × (Unit → ℝ) →
      ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ := fun c j z =>
    H c j z - (L c j z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ (X × ℝ) (Unit → ℝ))
  have hG : ∀ c j, ContDiffOn ℝ ∞ (G c j) ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) := fun c j =>
    (hH c j).smooth.sub (((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ContinuousLinearMap.fst ℝ (X × ℝ) (Unit → ℝ)) : ((X × ℝ) [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ]
        ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ).contDiff.comp_contDiffOn (hL c j)).comp
          contDiff_fst.contDiffOn fun z hz => hz.1)
  have hGord : ∀ c j (w : Fin p → (κ ⊕ Unit) ⊕ Unit) (r : ℕ),
      HasOrder (U ×ˢ univ) r (sharpOrder δ w) fun z =>
        G c j z fun s => heightVector (b.prod (Basis.singleton Unit ℝ)) (w s) := fun c j w r =>
    (hH c j).hasOrder_sharp hUu hδ (hL c j) w r
  have hcases : ∀ S : Finset (Fin 2), S = ∅ ∨ (∃ j, S = {j}) ∨ S = Finset.univ := by decide
  have hext : ∀ {S : Finset (Fin 2)} (d : S → Bool), ∃ c : Fin 2 → Bool, d = fun i => c i.1 :=
    fun {S} d => ⟨fun i => if h : i ∈ S then d ⟨i, h⟩ else true, funext fun i => by simp [i.2]⟩
  -- the parts
  have hP0 : ∀ (c : Fin 2 → Bool) (y : X × ((∅ : Finset (Fin 2)) → ℝ)), y.1 ∈ U →
      strataPart ∅ (fun i => c i.1) F y = ∑ j, linearPullback
        ((ContinuousLinearMap.fst ℝ X _).prod 0 : X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ)
          (L c j) y := fun c y hy => by
    rw [← hcorner c y hy]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [strataPart, stratumSum, linearPullback, keepHeights_apply, signedHeights_apply, comp_def]
  have hP1 : ∀ (c : Fin 2 → Bool) (j : Fin 2), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      strataPart {j} (fun i => c i.1) F y =
        linearPullback (axisFace (edgeIndex j)) (G c j) y +
          (linearPullback (heightParameter (edgeIndex j)) (L c j.rev) y - linearPullback
            ((ContinuousLinearMap.fst ℝ X _).prod 0 :
              X × (({j} : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (L c j.rev) y) := fun c j y hy => by
    have h0 : (∅ : Finset (Fin 2)) ⊆ {j} := Finset.empty_subset _
    refine ContinuousAlternatingMap.ext fun v => ?_
    have e1 := congrArg (fun A => A v) (hedge c j y hy)
    have e0 := congrArg (fun A => A fun s => restrictHeights h0 (v s))
      (hcorner c (restrictHeights h0 y) hy.1)
    have hk : ∀ z : X × (({j} : Finset (Fin 2)) → ℝ),
        keepHeights ∅ (signedHeights {j} (fun i => c i.1) z) =
          signedHeights ∅ (fun i => c i.1) (restrictHeights h0 z) := fun z =>
      DFunLike.congr_fun (keepHeights_comp_signedHeights h0 (fun i => c i.1) (X := X)) z
    have hkj : ∀ z : X × (({j} : Finset (Fin 2)) → ℝ),
        keepHeights {j} (signedHeights {j} (fun i => c i.1) z) =
          signedHeights {j} (fun i => c i.1) z := fun z => by
      rw [keepHeights_apply, signedHeights_apply]
      exact Prod.ext rfl (funext fun i => by by_cases hi : i = j <;> simp [hi])
    have hp : ({j} : Finset (Fin 2)).powerset = {∅, {j}} := by fin_cases j <;> decide
    simp only [strataPart, stratumSum, linearPullback, hp,
      Finset.sum_pair (Finset.singleton_ne_empty j).symm, Finset.sdiff_empty, Finset.sdiff_self,
      Finset.card_singleton, Finset.card_empty, pow_one, pow_zero,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, comp_def, hk, hkj, smul_eq_mul, one_mul]
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply] at e1 e0
    rw [e1, e0]
    simp only [G, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def]
    fin_cases j <;> simp [Fin.sum_univ_two, restrictHeights, edgeIndex] <;> ring
  have hP2 : ∀ (c : Fin 2 → Bool), ∀ y ∈ U ×ˢ univ.pi fun _ => Ioi (0 : ℝ),
      strataPart Finset.univ (fun i => c i.1) F y = ∑ j,
        (linearPullback (axisCoordinates (axisIndex j) (axisIndex j.rev)) (G c j) y -
          linearPullback (axisFace (axisIndex j)) (G c j) y) := fun c y hy => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have e2 := congrArg (fun A => A v) (hquad c y hy)
    have e1 := fun j : Fin 2 => congrArg (fun A => A fun s =>
        restrictHeights (Finset.subset_univ ({j} : Finset (Fin 2))) (v s))
      (hedge c j (restrictHeights (Finset.subset_univ _) y) (mapsTo_restrictHeights _ hy))
    have e0 := congrArg (fun A => A fun s => restrictHeights (Finset.subset_univ ∅) (v s))
      (hcorner c (restrictHeights (Finset.subset_univ ∅) y) hy.1)
    have hk : ∀ (T : Finset (Fin 2)) (z : X × (↥(Finset.univ : Finset (Fin 2)) → ℝ)),
        keepHeights T (signedHeights Finset.univ (fun i => c i.1) z) =
          signedHeights T (fun i => c i.1) (restrictHeights (Finset.subset_univ T) z) := fun T z =>
      DFunLike.congr_fun (keepHeights_comp_signedHeights (Finset.subset_univ T)
        (fun i => c i.1) (X := X)) z
    have hku : ∀ z : X × (↥(Finset.univ : Finset (Fin 2)) → ℝ),
        restrictHeights (Finset.subset_univ Finset.univ) z = z := fun z => rfl
    have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, Finset.univ} := by decide
    simp only [strataPart, stratumSum, linearPullback, hp,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, comp_def, hk, smul_eq_mul]
    simp only [linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply] at e2 e1 e0
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), e0, e1 0, e1 1]
    simp only [hku, e2, G, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def, Fin.sum_univ_two]
    simp [restrictHeights, edgeIndex, axisIndex,
      show ((Finset.univ : Finset (Fin 2)) \ {0}).card = 1 by decide,
      show ((Finset.univ : Finset (Fin 2)) \ {1}).card = 1 by decide]
    ring
  refine ⟨hU, fun S d => ?_, fun S d w r => ?_⟩ <;>
    obtain ⟨c, rfl⟩ := hext d <;> rcases hcases S with rfl | ⟨j, rfl⟩ | rfl
  · exact (ContDiffOn.sum fun j _ => contDiffOn_linearPullback _ (hL c j)
      fun z hz => ⟨hz.1, mem_univ _⟩).congr fun y hy => hcorner c y hy.1
  · exact ((contDiffOn_linearPullback _ (hH c j).smooth fun z hz =>
      ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 _ (mem_univ _)⟩).add (contDiffOn_linearPullback _
        (hL c j.rev) fun z hz => ⟨hz.1, mem_univ _⟩)).congr fun y hy => hedge c j y hy
  · exact (ContDiffOn.sum fun j _ => contDiffOn_linearPullback _ (hH c j).smooth fun z hz =>
      ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 _ (mem_univ _)⟩).congr fun y hy => hquad c y hy
  · rw [show sharpOrder δ w = (0 : (∅ : Finset (Fin 2)) → ℝ) from Subsingleton.elim _ _]
    refine hasOrder_of_isEmpty hU (((ContinuousAlternatingMap.apply ℝ
      (X × ((∅ : Finset (Fin 2)) → ℝ)) ℝ fun s => heightVector b (w s)).contDiff.comp_contDiffOn
        (ContDiffOn.sum (s := Finset.univ) fun j _ => contDiffOn_linearPullback
          ((ContinuousLinearMap.fst ℝ X _).prod 0 : X × ((∅ : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ)
          (hL c j) fun (z : X × ((∅ : Finset (Fin 2)) → ℝ)) (hz : z ∈ U ×ˢ univ) =>
            ⟨hz.1, mem_univ _⟩)).congr fun y hy => ?_)
    exact congrArg (fun A : (X × ((∅ : Finset (Fin 2)) → ℝ)) [⋀^Fin p]→L[ℝ] ℝ =>
      A fun s => heightVector b (w s)) (hP0 c y hy.1)
  · have hall : ∀ l : ({j} : Finset (Fin 2)), l = edgeIndex j := fun l =>
      Subtype.ext (Finset.mem_singleton.1 l.2)
    set o : κ ⊕ ({j} : Finset (Fin 2)) → (κ ⊕ Unit) ⊕ Unit :=
      Sum.elim (fun a => Sum.inl (Sum.inl a)) fun _ => Sum.inr ()
    have ho : ∀ a, axisFace (edgeIndex j) (heightVector b a) =
        heightVector (b.prod (Basis.singleton Unit ℝ)) (o a) := fun a => by
      rcases a with a | l
      · refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;> simp [o, heightVector]
      · rw [hall l]
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;> simp [o, heightVector]
    have hk : sharpOrder δ (fun s => o (w s)) = fun _ => sharpOrder δ w (edgeIndex j) :=
      funext fun _ => by
      simp only [sharpOrder, normalCount, Finset.sum_apply]
      refine congrArg (· + (δ - 1)) (Finset.sum_congr rfl fun s _ => ?_)
      rcases w s with a | l
      · simp [o, normalOrder]
      · simp [o, normalOrder, hall l]
    set g : (X × ℝ) × (Unit → ℝ) → ℝ := fun z =>
      G c j z fun s => heightVector (b.prod (Basis.singleton Unit ℝ)) (o (w s))
    have hgs : ContDiffOn ℝ ∞ g ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) :=
      (ContinuousAlternatingMap.apply ℝ ((X × ℝ) × (Unit → ℝ)) ℝ fun s =>
        heightVector (b.prod (Basis.singleton Unit ℝ)) (o (w s))).contDiff.comp_contDiffOn (hG c j)
    have h1 := hasOrder_comp_axisFace hall hU (K := sharpOrder δ w) hgs
      (hk ▸ hGord c j (fun s => o (w s)) r)
    set f : X × ℝ → ℝ := fun z => L c j.rev z fun s =>
      heightParameter (edgeIndex j) (heightVector b (w s))
    have hf : ContDiffOn ℝ ∞ f (U ×ˢ univ) :=
      (ContinuousAlternatingMap.apply ℝ (X × ℝ) ℝ fun s =>
        heightParameter (edgeIndex j) (heightVector b (w s))).contDiff.comp_contDiffOn (hL c j.rev)
    have hs1 : ContDiffOn ℝ ∞ (g ∘ axisFace (edgeIndex j)) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      hgs.comp (axisFace (X := X) (edgeIndex j)).contDiff.contDiffOn fun z hz =>
        ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 _ (mem_univ _)⟩
    have hs2 : ContDiffOn ℝ ∞ (f ∘ heightParameter (edgeIndex j))
        (U ×ˢ univ.pi fun _ => Ioi 0) :=
      hf.comp (heightParameter (X := X) (edgeIndex j)).contDiff.contDiffOn
        fun z hz => ⟨hz.1, mem_univ _⟩
    by_cases hj : ∃ s, w s = Sum.inr (edgeIndex j)
    · obtain ⟨s, hs⟩ := hj
      have hle : 0 ≤ sharpOrder δ w (edgeIndex j) := by
        have : (1 : ℝ) ≤ normalCount w (edgeIndex j) := by
          rw [normalCount, Finset.sum_apply]
          refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) (Finset.mem_univ s))
          · simp [normalOrder, hs]
          · rcases w a with l | l
            · simp [normalOrder]
            · simp only [normalOrder, Sum.elim_inr, Pi.single_apply]
              split <;> norm_num
        simp only [sharpOrder]
        linarith
      refine (HasOrder.add hU hs1 hs2 h1 (hasOrder_comp_heightParameter hall hU hf hle)).congr hU
        fun y hy => ?_
      show _ = strataPart {j} _ F y fun s => heightVector b (w s)
      rw [hP1 c j y hy, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
        show linearPullback ((ContinuousLinearMap.fst ℝ X _).prod 0 :
          X × (({j} : Finset (Fin 2)) → ℝ) →L[ℝ] X × ℝ) (L c j.rev) y
            (fun s => heightVector b (w s)) = 0 from (L c j.rev _).map_coord_zero s (by
              refine Prod.ext ?_ ?_ <;> simp [heightVector, hs]), sub_zero]
      simp [g, f, linearPullback, comp_def, ho]
    · push Not at hj
      have hle : -1 ≤ sharpOrder δ w (edgeIndex j) := by
        have : (0 : ℝ) ≤ normalCount w (edgeIndex j) := by
          rw [normalCount, Finset.sum_apply, Finset.sum_eq_zero fun s _ => ?_]
          rcases hs : w s with a | l
          · simp [normalOrder]
          · exact absurd (hall l ▸ hs) (hj s)
        simp only [sharpOrder]
        linarith
      have hzero : ∀ s, heightParameter (edgeIndex j) (heightVector b (w s)) =
          ((heightVector b (w s)).1, 0) := fun s => by
        rcases hs : w s with a | l
        · simp [heightVector]
        · exact absurd (hall l ▸ hs) (hj s)
      refine (HasOrder.add hU hs1 (hs2.sub (hf.comp ((ContinuousLinearMap.fst ℝ X
          (({j} : Finset (Fin 2)) → ℝ)).prod (0 : _ →L[ℝ] ℝ)).contDiff.contDiffOn
            fun z hz => ⟨hz.1, mem_univ _⟩)) h1
        (hasOrder_sub_heightParameter hall hU (r := r) hf hle)).congr hU fun y hy => ?_
      show _ = strataPart {j} _ F y fun s => heightVector b (w s)
      rw [hP1 c j y hy]
      simp [g, f, linearPullback, comp_def, ho, hzero]
  · set T : Fin 2 → X × (↥(Finset.univ : Finset (Fin 2)) → ℝ) → ℝ := fun j y =>
      (linearPullback (axisCoordinates (axisIndex j) (axisIndex j.rev)) (G c j) y -
        linearPullback (axisFace (axisIndex j)) (G c j) y) fun s => heightVector b (w s)
    have hT : ∀ j, ContDiffOn ℝ ∞ (T j) (U ×ˢ univ.pi fun _ => Ioi 0) := fun j =>
      (ContinuousAlternatingMap.apply ℝ (X × (↥(Finset.univ : Finset (Fin 2)) → ℝ)) ℝ
        fun s => heightVector b (w s)).contDiff.comp_contDiffOn
        ((contDiffOn_linearPullback _ (hG c j) fun z hz =>
          ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 _ (mem_univ _)⟩).sub
          (contDiffOn_linearPullback _ (hG c j) fun z hz =>
            ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 _ (mem_univ _)⟩))
    have hne : ∀ j : Fin 2, axisIndex j.rev ≠ axisIndex j := by decide
    have hall : ∀ (j : Fin 2) (l : (Finset.univ : Finset (Fin 2))),
        l = axisIndex j ∨ l = axisIndex j.rev := by decide
    refine (HasOrder.add hU (hT 0) (hT 1)
      (hasOrder_sharp_axis (hne 0) (hall 0) hU hδ₀ (hG c 0) (hGord c 0) w r)
      (hasOrder_sharp_axis (hne 1) (hall 1) hU hδ₀ (hG c 1) (hGord c 1) w r)).congr hU
        fun y hy => ?_
    show _ = strataPart Finset.univ _ F y fun s => heightVector b (w s)
    rw [hP2 c y hy, Fin.sum_univ_two]
    rfl

end Axes


end QuantisationTheory.BVBFV.SeamRegularisation

end
