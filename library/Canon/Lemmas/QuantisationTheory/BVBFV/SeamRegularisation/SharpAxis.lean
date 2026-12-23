/-
Sides depending smoothly on a second height.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SharpStrata

/-!
# A side with a second height

A function of moderate growth at a face which depends smoothly on a further parameter grows, as a
function of two heights, of the same order in the first and of order zero in the second; less its
value at parameter zero it vanishes of order one in the second.  So a side with sharp orders,
less its value at second height zero, has sharp orders in the two heights.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.axisCoordinates`: the parameter and height.
* `QuantisationTheory.BVBFV.SeamRegularisation.axisFace`: the parameter zero and height.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_comp_axisCoordinates`
* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_sub_axisFace`
* `QuantisationTheory.BVBFV.SeamRegularisation.hasOrder_sharp_axis`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set X} {ι : Type*}

/-- The height `i` as a parameter and the height `j`. -/
def axisCoordinates (j i : ι) : X × (ι → ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ) :=
  ((ContinuousLinearMap.fst ℝ X (ι → ℝ)).prod
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ X (ι → ℝ)))).prod
    (ContinuousLinearMap.pi fun _ : Unit =>
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X (ι → ℝ)))

/-- The parameter zero and the height `j`. -/
def axisFace (j : ι) : X × (ι → ℝ) →L[ℝ] (X × ℝ) × (Unit → ℝ) :=
  ((ContinuousLinearMap.fst ℝ X (ι → ℝ)).prod 0).prod
    (ContinuousLinearMap.pi fun _ : Unit =>
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ X (ι → ℝ)))

variable [Fintype ι]

omit [Fintype ι] in
@[simp] theorem axisCoordinates_apply (j i : ι) (z : X × (ι → ℝ)) :
    axisCoordinates j i z = ((z.1, z.2 i), fun _ => z.2 j) :=
  rfl

omit [Fintype ι] in
@[simp] theorem axisFace_apply (j : ι) (z : X × (ι → ℝ)) :
    axisFace j z = ((z.1, 0), fun _ => z.2 j) :=
  rfl

/-- A bound at a face is uniform on compact sets of the parameter. -/
theorem exists_bound_segment {k : Unit → ℝ} {g : (X × ℝ) × (Unit → ℝ) → W}
    (h : HasOrder (U ×ˢ univ) 0 k g) {x : X} (hx : x ∈ U) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ u in 𝓝 x, ∀ s ∈ Icc 0 B, ∀ t : Unit → ℝ, (∀ l, t l ∈ Ioc 0 B) →
      ‖g ((u, s), t)‖ ≤ C * t () ^ (-k ()) := by
  classical
  have hloc : ∀ s : ℝ, ∃ (C : ℝ) (N : Set X) (J : Set ℝ), 0 ≤ C ∧ N ∈ 𝓝 x ∧ J ∈ 𝓝 s ∧
      ∀ u ∈ N, ∀ a ∈ J, ∀ t : Unit → ℝ, (∀ l, t l ∈ Ioc 0 B) →
        ‖g ((u, a), t)‖ ≤ C * t () ^ (-k ()) := fun s => by
    obtain ⟨C, hC⟩ := hasOrder_zero.1 h (x, s) ⟨hx, mem_univ _⟩ B
    rw [nhds_prod_eq, eventually_prod_iff] at hC
    obtain ⟨pN, hN, pJ, hJ, hb⟩ := hC
    refine ⟨max C 0, {u | pN u}, {a | pJ a}, le_max_right _ _, hN, hJ, fun u hu a ha t ht => ?_⟩
    refine (hb hu ha t ht).trans ?_
    rw [Finset.univ_unique, Finset.prod_singleton]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ht ()).1.le _)
  choose C N J hC hN hJ hb using hloc
  obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).elim_nhds_subcover J fun s _ => hJ s
  refine ⟨∑ s ∈ T, C s, Finset.sum_nonneg fun s _ => hC s,
    mem_of_superset ((biInter_finset_mem T).2 fun s _ => hN s) fun u hu a ha t ht => ?_⟩
  obtain ⟨s, hs, has⟩ := mem_iUnion₂.1 (hT ha)
  exact (hb s u (mem_iInter₂.1 hu s hs) a has t ht).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun l _ => hC l) hs) (Real.rpow_nonneg (ht ()).1.le _))

variable [DecidableEq ι] {j i : ι} (hij : i ≠ j) (hall : ∀ l, l = j ∨ l = i) (hU : IsOpen U)

omit [DecidableEq ι] in
include hij hall in
/-- A product over two indices. -/
theorem prod_two (f : ι → ℝ) : ∏ l, f l = f j * f i := by
  classical
  rw [show (Finset.univ : Finset ι) = {j, i} from Finset.ext fun l => by simp [hall l],
    Finset.prod_pair hij.symm]

omit [DecidableEq ι] [NormedSpace ℝ X] in
include hU in
/-- Positive heights are an open set over the parameters. -/
theorem isOpen_axisDomain :
    IsOpen (((U ×ˢ univ) : Set (X × ℝ)) ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
  (hU.prod isOpen_univ).prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)

variable {g : (X × ℝ) × (Unit → ℝ) → W}

include hij hall hU in
/-- **The growth with a second height**: the same in the first, of any order not negative in the
second. -/
theorem hasOrder_comp_axisCoordinates :
    ∀ {r : ℕ} {K : ι → ℝ} {g : (X × ℝ) × (Unit → ℝ) → W},
      ContDiffOn ℝ ∞ g ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) →
        HasOrder (U ×ˢ univ) r (fun _ => K j) g → 0 ≤ K i →
          HasOrder U r K (g ∘ axisCoordinates j i)
  | 0, K, g, _, h, hK => hasOrder_zero.2 fun x hx B => by
    obtain ⟨C, hC0, hC⟩ := exists_bound_segment h hx B
    refine ⟨C * B ^ K i, hC.mono fun u hu t ht => ?_⟩
    rw [prod_two hij hall]
    have hti := ht i
    refine (hu (t i) ⟨hti.1.le, hti.2⟩ (fun _ => t j) fun _ => ht j).trans ?_
    have h1 : 1 ≤ B ^ K i * t i ^ (-K i) := by
      rw [Real.rpow_neg hti.1.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hti.1 _)]
      exact Real.rpow_le_rpow hti.1.le hti.2 hK
    calc C * t j ^ (-K j) ≤ C * t j ^ (-K j) * (B ^ K i * t i ^ (-K i)) :=
          le_mul_of_one_le_right (mul_nonneg hC0 (Real.rpow_nonneg (ht j).1.le _)) h1
      _ = _ := by ring
  | r + 1, K, g, hg, h, hK => by
    have hO := isOpen_axisDomain hU
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v)
        ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
      (hg.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn ((fun z => fderiv ℝ g z (axisCoordinates j i v)) ∘ axisCoordinates j i)
        (fun z => fderiv ℝ (g ∘ axisCoordinates j i) z v) (U ×ˢ univ.pi fun _ => Ioi 0) :=
      fun v z hz => by
      simp only [comp_apply]
      rw [fderiv_comp z ((hg.contDiffAt (hO.mem_nhds
        ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 j (mem_univ _)⟩)).differentiableAt (by simp))
          (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
      rfl
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨hasOrder_comp_axisCoordinates hg h0 hK, fun v => ?_, fun l => ?_⟩
    · exact (hasOrder_comp_axisCoordinates (K := K) (hd ((v, 0), 0)) (h1 (v, 0)) hK).congr hU
        fun z hz => he (v, 0) hz
    obtain hl | hl := hall l <;> rw [hl]
    · refine (hasOrder_comp_axisCoordinates (K := K + Pi.single j 1)
        (hd (0, Pi.single () 1)) ?_ (by simpa [hij] using hK)).congr hU fun z hz => ?_
      · convert h2 () using 1
        funext l
        simp
      · refine Eq.trans ?_ (he (0, Pi.single j 1) hz)
        simp only [comp_apply]
        congr 1
        exact Prod.ext (Prod.ext rfl (by simp [hij])) (funext fun _ => by simp)
    · refine (hasOrder_comp_axisCoordinates (K := K + Pi.single i 1)
        (hd ((0, 1), 0)) ?_ (by simp; linarith)).congr hU fun z hz => ?_
      · convert h1 (0, 1) using 1
        funext l
        simp [hij.symm]
      · refine Eq.trans ?_ (he (0, Pi.single i 1) hz)
        simp only [comp_apply]
        congr 1
        exact Prod.ext (Prod.ext rfl (by simp)) (funext fun _ => by simp [hij.symm])

include hij hall hU in
/-- **The growth less the value at second height zero**: one less in the second. -/
theorem hasOrder_sub_axisFace [CompleteSpace W] :
    ∀ {r : ℕ} {K : ι → ℝ} {g : (X × ℝ) × (Unit → ℝ) → W},
      ContDiffOn ℝ ∞ g ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) →
        HasOrder (U ×ˢ univ) (r + 1) (fun _ => K j) g → -1 ≤ K i →
          HasOrder U r K fun z => g (axisCoordinates j i z) - g (axisFace j z)
  | 0, K, g, hg, h, hK => hasOrder_zero.2 fun x hx B => by
    have hO := isOpen_axisDomain hU
    obtain ⟨C, hC0, hC⟩ := exists_bound_segment ((hasOrder_succ.1 h).2.1 (0, 1)) hx B
    refine ⟨C * B ^ (1 + K i), (hC.and (hU.eventually_mem hx)).mono fun u ⟨hu, huU⟩ t ht => ?_⟩
    rw [prod_two hij hall]
    have hti := ht i
    have htj := ht j
    have hd : ∀ a ∈ Icc 0 (t i), HasDerivWithinAt (fun a => g ((u, a), fun _ : Unit => t j))
        (fderiv ℝ g ((u, a), fun _ : Unit => t j) ((0, 1), 0)) (Icc 0 (t i)) a := fun a _ => by
      have hp : HasDerivAt (fun a : ℝ => (((u, a), fun _ : Unit => t j) : (X × ℝ) × (Unit → ℝ)))
          (((0 : X), (1 : ℝ)), (0 : Unit → ℝ)) a :=
        ((hasDerivAt_const a u).prodMk (hasDerivAt_id' a)).prodMk (hasDerivAt_const a _)
      exact (((hg.contDiffAt (hO.mem_nhds (show ((u, a), fun _ : Unit => t j) ∈ _ from
        ⟨⟨huU, mem_univ _⟩, fun _ _ => htj.1⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt a hp).hasDerivWithinAt
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * t j ^ (-K j)) hd
      (fun a ha => hu a ⟨ha.1, ha.2.le.trans hti.2⟩ (fun _ => t j) fun _ => htj)
      (t i) (right_mem_Icc.2 hti.1.le)
    rw [sub_zero] at hb
    refine hb.trans ?_
    have h1 : t i ≤ B ^ (1 + K i) * t i ^ (-K i) := by
      calc t i = t i ^ ((1 + K i) + -K i) := by simp
        _ = t i ^ (1 + K i) * t i ^ (-K i) := Real.rpow_add hti.1 _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hti.1.le hti.2 (by linarith))
          (Real.rpow_nonneg hti.1.le _)
    calc C * t j ^ (-K j) * t i ≤ C * t j ^ (-K j) * (B ^ (1 + K i) * t i ^ (-K i)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 (Real.rpow_nonneg htj.1.le _))
      _ = _ := by ring
  | r + 1, K, g, hg, h, hK => by
    have hO := isOpen_axisDomain hU
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v)
        ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) := fun v =>
      (hg.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
    have he : ∀ v, EqOn (fun z => fderiv ℝ g (axisCoordinates j i z) (axisCoordinates j i v) -
          fderiv ℝ g (axisFace j z) (axisFace j v))
        (fun z => fderiv ℝ (fun z => g (axisCoordinates j i z) - g (axisFace j z)) z v)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun v z hz => by
      have hd1 := ((hg.contDiffAt (hO.mem_nhds (show axisCoordinates j i z ∈ _ from
        ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 j (mem_univ _)⟩))).differentiableAt
          (by simp)).hasFDerivAt.comp z (axisCoordinates (X := X) j i).hasFDerivAt
      have hd2 := ((hg.contDiffAt (hO.mem_nhds (show axisFace j z ∈ _ from
        ⟨⟨hz.1, mem_univ _⟩, fun _ _ => hz.2 j (mem_univ _)⟩))).differentiableAt
          (by simp)).hasFDerivAt.comp z (axisFace (X := X) j).hasFDerivAt
      exact (DFunLike.congr_fun (hd1.sub hd2).fderiv v).symm
    obtain ⟨h0, h1, h2⟩ := hasOrder_succ.1 h
    refine hasOrder_succ.2 ⟨hasOrder_sub_axisFace hg h.of_succ hK |>.zero, fun v => ?_,
      fun l => ?_⟩
    · exact (hasOrder_sub_axisFace (K := K) (hd ((v, 0), 0)) (h1 (v, 0)) hK).congr hU
        fun z hz => he (v, 0) hz
    obtain hl | hl := hall l <;> rw [hl]
    · refine (hasOrder_sub_axisFace (K := K + Pi.single j 1)
        (hd (0, Pi.single () 1)) ?_ (by simpa [hij] using hK)).congr hU fun z hz => ?_
      · convert h2 () using 1
        funext l
        simp
      · refine Eq.trans ?_ (he (0, Pi.single j 1) hz)
        have e1 : axisCoordinates j i ((0 : X), (Pi.single j 1 : ι → ℝ)) =
            (0, Pi.single () (1 : ℝ)) :=
          Prod.ext (Prod.ext rfl (by simp [hij])) (funext fun _ => by simp)
        have e2 : axisFace j ((0 : X), (Pi.single j 1 : ι → ℝ)) = (0, Pi.single () (1 : ℝ)) :=
          Prod.ext rfl (funext fun _ => by simp)
        simp only [e1, e2]
    · refine (hasOrder_comp_axisCoordinates hij hall hU (K := K + Pi.single i 1)
        (hd ((0, 1), 0)) ?_ (by simp; linarith)).congr hU fun z hz => ?_
      · convert (h1 (0, 1)).of_succ using 1
        funext l
        simp [hij.symm]
      · refine Eq.trans ?_ (he (0, Pi.single i 1) hz)
        have e1 : axisCoordinates j i ((0 : X), (Pi.single i 1 : ι → ℝ)) = ((0, 1), 0) :=
          Prod.ext (Prod.ext rfl (by simp)) (funext fun _ => by simp [hij.symm])
        have e2 : axisFace j ((0 : X), (Pi.single i 1 : ι → ℝ)) = 0 :=
          Prod.ext rfl (funext fun _ => by simp [hij.symm])
        simp only [e1, e2, map_zero, sub_zero, comp_apply]

variable {κ : Type*} {b : Basis κ ℝ X} {p : ℕ} {δ : ℝ}

include hij hall hU in
/-- **Sharp orders in two heights** of a side less its value at second height zero. -/
theorem hasOrder_sharp_axis (hδ₀ : 0 ≤ δ)
    {G : (X × ℝ) × (Unit → ℝ) → ((X × ℝ) × (Unit → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0))
    (hord : ∀ (w : Fin p → (κ ⊕ Unit) ⊕ Unit) (r : ℕ), HasOrder (U ×ˢ univ) r (sharpOrder δ w)
      fun z => G z fun s => heightVector (b.prod (Basis.singleton Unit ℝ)) (w s))
    (w : Fin p → κ ⊕ ι) (r : ℕ) : HasOrder U r (sharpOrder δ w) fun z =>
      (linearPullback (axisCoordinates j i) G z - linearPullback (axisFace j) G z)
        fun s => heightVector b (w s) := by
  set o : κ ⊕ ι → (κ ⊕ Unit) ⊕ Unit :=
    Sum.elim (fun a => Sum.inl (Sum.inl a)) fun l =>
      if l = j then Sum.inr () else Sum.inl (Sum.inr ())
  have ho : ∀ a, axisCoordinates j i (heightVector b a) =
      heightVector (b.prod (Basis.singleton Unit ℝ)) (o a) := fun a => by
    rcases a with a | l
    · refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;> simp [o, heightVector]
    · obtain hl | hl := hall l <;> rw [hl]
      · refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;>
          simp [o, heightVector, hij]
      · refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;>
          simp [o, heightVector, hij, hij.symm]
  have hj : sharpOrder δ (fun s => o (w s)) = fun _ => sharpOrder δ w j := funext fun _ => by
    simp only [sharpOrder, normalCount, Finset.sum_apply]
    refine congrArg (· + (δ - 1)) (Finset.sum_congr rfl fun s _ => ?_)
    rcases w s with a | l
    · simp [o, normalOrder]
    · obtain hl | hl := hall l <;> rw [hl] <;> simp [o, normalOrder, hij, hij.symm]
  set g : (X × ℝ) × (Unit → ℝ) → ℝ := fun z =>
    G z fun s => heightVector (b.prod (Basis.singleton Unit ℝ)) (o (w s))
  have hgs : ContDiffOn ℝ ∞ g ((U ×ˢ univ) ×ˢ univ.pi fun _ => Ioi 0) :=
    (ContinuousAlternatingMap.apply ℝ ((X × ℝ) × (Unit → ℝ)) ℝ
      fun s => heightVector (b.prod (Basis.singleton Unit ℝ)) (o (w s))).contDiff.comp_contDiffOn hG
  have hg : ∀ r, HasOrder (U ×ˢ univ) r (fun _ => sharpOrder δ w j) g := fun r =>
    hj ▸ hord (fun s => o (w s)) r
  by_cases hi : ∃ s, w s = Sum.inr i
  · obtain ⟨s, hs⟩ := hi
    have hle : 0 ≤ sharpOrder δ w i := by
      have : (1 : ℝ) ≤ normalCount w i := by
        rw [normalCount, Finset.sum_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) (Finset.mem_univ s))
        · simp [normalOrder, hs]
        · rcases w a with l | l
          · simp [normalOrder]
          · simp only [normalOrder, Sum.elim_inr, Pi.single_apply]
            split <;> norm_num
      simp only [sharpOrder]
      linarith
    refine (hasOrder_comp_axisCoordinates hij hall hU hgs (hg r) hle).congr hU fun z _ => ?_
    rw [ContinuousAlternatingMap.sub_apply, show linearPullback (axisFace j) G z
      (fun s => heightVector b (w s)) = 0 from (G (axisFace j z)).map_coord_zero s (by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun _ => ?_) <;>
          simp [heightVector, hs, hij.symm]), sub_zero]
    simp [g, linearPullback, comp_def, ho]
  · push Not at hi
    have hle : -1 ≤ sharpOrder δ w i := by
      have : (0 : ℝ) ≤ normalCount w i := by
        rw [normalCount, Finset.sum_apply, Finset.sum_eq_zero fun s _ => ?_]
        rcases hs : w s with a | l
        · simp [normalOrder]
        · simp [normalOrder, show i ≠ l from fun e => hi s (e ▸ hs)]
      simp only [sharpOrder]
      linarith
    have hface : ∀ s, axisFace j (heightVector b (w s)) =
        heightVector (b.prod (Basis.singleton Unit ℝ)) (o (w s)) := fun s => by
      rw [← ho]
      refine Prod.ext (Prod.ext (by simp) ?_) (by simp)
      rcases hs : w s with a | l
      · simp [heightVector]
      · obtain hl | hl := hall l
        · simp [heightVector, hl, hij]
        · exact absurd (hl ▸ hs) (hi s)
    refine (hasOrder_sub_axisFace hij hall hU hgs (hg (r + 1)) hle).congr hU fun z _ => ?_
    simp [g, linearPullback, comp_def, ho, hface]

end QuantisationTheory.BVBFV.SeamRegularisation

end
