/-
Free forms times powers of logarithms of relative scales.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RadialFree

/-!
# Powers of logarithms of relative scales

A smooth form on the compactified configurations times a relative scale, or its differential, and a
power of the logarithm of the relative scale is a sum of integrals over further points of smooth
forms.

## Main results

* `QuantisationTheory.BVBFV.isLogFree`: the products of smooth forms are free.
* `QuantisationTheory.BVBFV.IsFreeForm.ratio_log`,
  `QuantisationTheory.BVBFV.IsFreeForm.log_ratio_wedge`: so are those of free forms.
-/

open Function Set Filter Metric
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- Forms divisible by a relative scale up to its differential are free. -/
theorem IsRatioForm.isFreeForm (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)}
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S univ ξ) :
    IsFreeForm oN ξ := by
  induction hξ with
  | @smul q η hη =>
    exact isFreeForm_blowupPull h₁ h₂ h₃ ((contDiff_scaleRatio o S).smul (contDiffOn_univ.1 hη))
  | @wedge q η hη =>
    exact .congr (fun y _ => (oneWedge_compContinuousLinearMap _ _ _).symm)
      (isFreeForm_blowupPull h₁ h₂ h₃ (contDiff_oneWedge.comp
        (((contDiff_scaleRatio o S).fderiv_right (by simp)).prodMk (contDiffOn_univ.1 hη))))
  | add _ _ h h' => exact h.add h'
  | congr he _ h => exact .congr (fun y hy => he y hy (mem_univ _)) h

omit [T2Space N] in
/-- The scales of configurations of a compact manifold are bounded. -/
theorem exists_unitScale_le (hε : Continuous ε) (o : Option (Finset (Fin m))) :
    ∃ B : ℝ, ∀ y : Fin m → N, unitScale o (ε ∘ y) ≤ B := by
  rcases o with _ | T
  · exact ⟨1, fun _ => le_rfl⟩
  · have hc : Continuous fun y : Fin m → N => clusterScale (ε ∘ y) T :=
      Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (continuous_centredPositions (by fun_prop) T i).norm.pow 2)
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    exact ⟨B, fun y => hB (mem_image_of_mem _ (mem_univ y))⟩

/-- **Powers of logarithms of relative scales.** The product of such a power with a form divisible
by the relative scale up to its differential is free. -/
theorem isLogFree (hn : n ≠ 0) (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (p : ℕ) :
    IsLogFree oN ε p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro m q o S hS ho ξ hξ
  rcases p with _ | p
  · exact .congr (fun y _ => by rw [pow_zero, one_smul]) (hξ.isFreeForm h₁ h₂.injective h₃)
  refine .of_local h₁.continuous fun z₀ hz₀ => ?_
  have hτ : ContDiff ℝ ∞ (scaleRatio (D := D) o S) := contDiff_scaleRatio o S
  by_cases hz : scaleRatio o S z₀ = 0
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 (zero_lt_one.trans hS)
    obtain ⟨c, hc⟩ := exists_eq_of_mem_closure h₁.continuous hz₀ s
    obtain ⟨C⟩ := nonempty_relativeChart oN h₁ h₂ h₃ c
    obtain ⟨B, hB⟩ := exists_unitScale_le h₁.continuous o
    have hr := C.radius_pos
    set K := max B 1 / C.radius
    have hK : 0 < K := div_pos (zero_lt_one.trans_le (le_max_right _ _)) hr
    have hKB : ∀ y, unitScale o (ε ∘ y) ≤ K * C.radius := fun y => by
      rw [div_mul_cancel₀ _ hr.ne']
      exact (hB y).trans (le_max_left _ _)
    obtain ⟨O₁, hO₁, hO₁e⟩ := h₂.isInducing.isOpen_iff.1
      ((continuousOn_extChartAt (I := 𝓡 n) c).isOpen_inter_preimage (isOpen_extChartAt_source c)
        (isOpen_ball (x := extChartAt (𝓡 n) c c) (ε := C.radius)))
    have hmem : ∀ x, ε x ∈ O₁ ↔ x ∈ (extChartAt (𝓡 n) c).source ∧
        extChartAt (𝓡 n) c x ∈ ball (extChartAt (𝓡 n) c c) C.radius := fun x => by
      rw [← mem_preimage, hO₁e]
      rfl
    have hsign : C.sign ≠ 0 := by
      have h : ∀ x, |chartSign oN c x| = 1 := fun x => _root_.BVBFV.abs_frameSign _ _
      rw [← C.chartSign_eq _ (mem_ball_self (by linarith)), ← abs_pos, h]
      exact one_pos
    obtain ⟨k, hk, hint⟩ := exists_integral_radialWeight hn p
    set O : Set (BlowupSpace D m) := (fun z => z.1 s) ⁻¹' O₁ ∩ scaleRatio o S ⁻¹' Iio (1 / 8)
    have hO : IsOpen O := (hO₁.preimage ((continuous_apply s).comp continuous_fst)).inter
      (isOpen_Iio.preimage hτ.continuous)
    refine ⟨O, hO, ⟨show z₀.1 s ∈ O₁ from ?_, show scaleRatio o S z₀ < 1 / 8 by rw [hz]; norm_num⟩,
      fun χ hχ hχs => ?_⟩
    · rw [← hc, hmem]
      exact ⟨mem_extChartAt_source c, mem_ball_self hr⟩
    have hχξ : IsRatioForm ε o S univ fun y => χ (blowupMap (ε ∘ y)) • ξ y := hξ.mul hχ.contDiffOn
    have hyO : ∀ y, χ (blowupMap (ε ∘ y)) ≠ 0 → (y s ∈ (extChartAt (𝓡 n) c).source ∧
        extChartAt (𝓡 n) c (y s) ∈ ball (extChartAt (𝓡 n) c c) C.radius) ∧
          ratioAt ε o S y < 1 / 8 := fun y h0 => by
      obtain ⟨h1, h2⟩ := hχs (subset_tsupport χ h0)
      exact ⟨(hmem _).1 h1, h2⟩
    set a := (C.sign * (-1) ^ (q * n) * k (p + 1))⁻¹
    have hL := isFreeForm_radialForm h₁ h₂.injective C hK hs hS ho
      (fun j hj => ih j (Nat.lt_succ_iff.2 hj)) (hχξ.mul (R := fun _ => a) contDiffOn_const)
      fun y hy h0 => ?_
    · refine .congr (fun y hy => ?_) ((IsFreeForm.integral hL).add
        (isFreeForm_sum (Finset.range (p + 1)) fun j hj => ih j (Finset.mem_range.1 hj) o S hS ho _
          (hχξ.mul (R := fun _ => -(k j / k (p + 1))) contDiffOn_const)))
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases h0 : χ (blowupMap (ε ∘ y)) = 0
      · rw [lastPointIntegral_eq_zero, zero_add, h0, zero_smul]
        · exact (Finset.sum_eq_zero fun j _ => by rw [zero_smul, smul_zero, smul_zero]).symm
        · intro x
          have hx : (Fin.snoc y x : Fin (m + 1) → N) ∘ Fin.castSucc = y := funext fun i => by simp
          rw [radialForm, pointsPullback, hx, h0, zero_smul, smul_zero]
          split_ifs
          · exact smul_eq_zero_of_right _ (frontWedge_zero _)
          · rfl
      · obtain ⟨⟨hys, hyb⟩, hτy⟩ := hyO y h0
        rw [lastPointIntegral_radialForm hn h₁ h₂.injective C hK hs hS ho p _ hy
          (C.core_subset ?_) hyb (hKB y), hint _ (ratioAt_pos h₂.injective hS ho hy) hτy]
        · set X := χ (blowupMap (ε ∘ y)) • ξ y
          set L := Real.log (ratioAt ε o S y)
          have hσ : C.sign * (-1) ^ (q * n) * a = (k (p + 1))⁻¹ := by
            simp only [a]
            field_simp
          refine (smul_comm _ _ _).trans ?_
          change L ^ (p + 1) • X = _
          clear_value X
          simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
          congr 1
          rw [mul_right_comm, hσ, Finset.sum_range_succ _ (p + 1), mul_add,
            inv_mul_cancel_left₀ hk, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib,
            Finset.sum_eq_zero fun j _ => by ring, zero_add]
        · have h := C.mem_core _ (ball_subset_ball (by linarith) hyb)
          rwa [(extChartAt (𝓡 n) c).left_inv hys] at h
    · exact ⟨(hyO y fun h => h0 (by rw [h, zero_smul, smul_zero])).1.1,
        (hyO y fun h => h0 (by rw [h, zero_smul, smul_zero])).1.2, hKB y⟩
  · set O : Set (BlowupSpace D m) := scaleRatio o S ⁻¹' {0}ᶜ
    have hO : IsOpen O := isOpen_compl_singleton.preimage hτ.continuous
    have hlog : ContDiffOn ℝ ∞ (fun z => Real.log (scaleRatio (D := D) o S z) ^ (p + 1)) O :=
      (hτ.contDiffOn.log fun z hz => hz).pow (p + 1)
    exact ⟨O, hO, hz, fun χ hχ hχs => (((hξ.mono (subset_univ O)).mul hlog).cutoff hO hχ
      hχs).isFreeForm h₁ h₂.injective h₃⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- Relative scales do not see a further point. -/
theorem ratioAt_snoc {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (y : Fin m → N) (x : N) :
    ratioAt ε (o.map (Finset.image Fin.castSucc)) (S.image Fin.castSucc) (Fin.snoc y x) =
      ratioAt ε o S y := by
  have hc : (Fin.snoc y x : Fin (m + 1) → N) ∘ Fin.castSucc = y := funext fun i => by simp
  rw [ratioAt, ← scaleRatio_forgetPoints (Fin.castSucc_injective m),
    forgetPoints_blowupMap (Fin.castSucc_injective m), Function.comp_assoc, hc]
  rfl

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- Nor do their differentials. -/
theorem ratioDeriv_snoc (h₂ : Injective ε) {o : Option (Finset (Fin m))} {S : Finset (Fin m)}
    {y : Fin m → N} (hy : Injective y) {x : N} (hx : x ∉ range y) :
    ratioDeriv (n := n) ε (o.map (Finset.image Fin.castSucc)) (S.image Fin.castSucc)
        (Fin.snoc y x) =
      (ratioDeriv ε o S y).comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc) := by
  have hc : (Fin.snoc y x : Fin (m + 1) → N) ∘ Fin.castSucc = y := funext fun i => by simp
  have h := ((contDiff_scaleRatio (D := D) o S).differentiable (by simp)
    (forgetPoints Fin.castSucc (blowupMap (ε ∘ (Fin.snoc y x : Fin (m + 1) → N))))).hasFDerivAt.comp
      (blowupMap (ε ∘ (Fin.snoc y x : Fin (m + 1) → N))) (forgetPoints Fin.castSucc).hasFDerivAt
  rw [ratioDeriv, ← funext (scaleRatio_forgetPoints (Fin.castSucc_injective m) o S)]
  refine (congrArg (fun T => ContinuousLinearMap.comp T (blowupTangent (n := n) ε (Fin.snoc y x)))
    h.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_assoc, forgetPoints_comp_blowupTangent (Fin.castSucc_injective m)
    (h₂.comp (Fin.snoc_injective_iff.2 ⟨hy, hx⟩)),
    forgetPoints_blowupMap (Fin.castSucc_injective m), Function.comp_assoc, hc]
  rfl

/-- **A relative scale and a power of its logarithm times free forms.** -/
theorem IsFreeForm.ratio_log (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ) (p : ℕ) :
    IsFreeForm oN fun y => (ratioAt ε o S y * Real.log (ratioAt ε o S y) ^ p) • κ y := by
  induction hκ with
  | smooth h =>
    obtain ⟨Θ, hΘ, he⟩ := h D ε h₁ h₂ h₃
    refine .congr (fun y hy => ?_) (isLogFree hn h₁ h₂ h₃ p o S hS ho _ (.smul hΘ.contDiffOn))
    rw [mul_comm, ← smul_smul]
    exact congrArg (_ • _ • ·) (ContinuousAlternatingMap.ext fun w => he y hy w)
  | add _ _ ih ih' =>
    exact .congr (fun y _ => smul_add _ _ _) ((ih hS ho).add (ih' hS ho))
  | @integral m r κ h ih =>
    refine .congr (fun y hy => ?_) (.integral (ih (S := S.image Fin.castSucc)
      (o := o.map (Finset.image Fin.castSucc)) ?_ ?_))
    · refine (lastPointIntegral_eq_apply h.isLogForm hy
        ((ratioAt ε o S y * Real.log (ratioAt ε o S y) ^ p) • ContinuousLinearMap.id ℝ _)
          fun x _ => ?_).symm
      rw [ratioAt_snoc]
      exact ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply]
    · rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
    · simpa using fun T hT => Finset.image_subset_image (ho T hT)
  | congr he _ ih => exact .congr (fun y hy => by rw [he y hy]) (ih hS ho)

/-- **The differential of a relative scale and a power of its logarithm times free forms.** -/
theorem IsFreeForm.log_ratio_wedge (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsFreeForm oN κ) (p : ℕ) :
    IsFreeForm oN fun y =>
      Real.log (ratioAt ε o S y) ^ p • oneWedge (ratioDeriv ε o S y) (κ y) := by
  induction hκ with
  | smooth h =>
    obtain ⟨Θ, hΘ, he⟩ := h D ε h₁ h₂ h₃
    refine .congr (fun y hy => ?_) (isLogFree hn h₁ h₂ h₃ p o S hS ho _ (.wedge hΘ.contDiffOn))
    exact congrArg (fun α => _ • oneWedge _ α) (ContinuousAlternatingMap.ext fun w => he y hy w)
  | add _ _ ih ih' =>
    refine .congr (fun y _ => ?_) ((ih hS ho).add (ih' hS ho))
    exact (congrArg _ (oneWedge_add_right _ _ _)).trans (smul_add _ _ _)
  | @integral m r κ h ih =>
    refine .congr (fun y hy => ?_) (.integral ((ih (S := S.image Fin.castSucc)
      (o := o.map (Finset.image Fin.castSucc)) ?_ ?_).recast (by omega : r + n + 1 = r + 1 + n)))
    · rw [← oneWedge_smul_left, ← lastPointIntegral_oneWedge h.isLogForm
        (L := fun y' => Real.log (ratioAt ε (o.map (Finset.image Fin.castSucc))
          (S.image Fin.castSucc) y') ^ p • ratioDeriv ε (o.map (Finset.image Fin.castSucc))
            (S.image Fin.castSucc) y') hy fun x hx => ?_]
      · simp only [oneWedge_smul_left]
      · rw [ratioAt_snoc, ratioDeriv_snoc h₂.injective hy hx, ContinuousLinearMap.smul_comp]
    · rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
    · simpa using fun T hT => Finset.image_subset_image (ho T hT)
  | congr he _ ih => exact .congr (fun y hy => by rw [he y hy]) (ih hS ho)

end QuantisationTheory.BVBFV

end
