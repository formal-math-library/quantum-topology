/-
The linear estimate in a tube near a pair of sections without zeros.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.PairLine
import Canon.Lemmas.SeibergWitten.VortexLine.TubeEstimate

/-!
# Pairs of sections without zeros in a tube

In a tube about a closed orbit the extended Hessian at a pair near a large multiple of two
holomorphic sections without common zeros is bounded below.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_le_pair`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_sq)
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

section Point

variable {κ : ℝ} {q α β : ℂ → ℂ} {ρ t B R : ℝ} {z : ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ}
  {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {D : EuclideanSpace ℂ (Fin 2)}

/-- The extended Hessian at a pair with a section of the second type. -/
theorem operator_add_pair (hy : y t z = D + !₂[0, β z]) :
    operatorFirst κ q α ρ ν μ x y x' y' t z = operatorFirst κ q α ρ ν μ x (fun _ _ => D) x' y' t z +
        (ρ : ℂ) • bracketFirst κ (x' t z) !₂[0, β z] ∧
      operatorSecond κ q α ρ ν μ x y x' y' t z =
        operatorSecond κ q α ρ ν μ x (fun _ _ => D) x' y' t z - (ρ : ℂ) •
          (√(2 * κ) : ℂ) • !₂[I * β z * conj (y' t z 1), I * β z * conj (y' t z 0)] := by
  constructor
  · rw [operatorFirst, operatorFirst, hy]
    ext i
    fin_cases i <;> simp [bracketFirst] <;> ring
  · rw [operatorSecond, operatorSecond, hy]
    ext i
    fin_cases i <;> simp <;> ring

/-- The extended Hessian is near the linearised equations at the pair of sections. -/
theorem norm_sub_pair_sq_le (hκ : 0 ≤ κ) (hν : |ν t| ≤ B) (hμ : ‖μ t‖ ≤ B) (hz : ‖z‖ ≤ R)
    (hy : y t z = D + !₂[0, β z]) :
    ‖I • deriv (fun s => x' s z) t + (ρ : ℂ) • pairFirst κ q α β (x' t) (y' t) z -
        operatorFirst κ q α ρ ν μ x y x' y' t z‖ ^ 2 +
      ‖(ρ : ℂ) • pairSecond κ q α β (x' t) (y' t) z - I • deriv (fun s => y' s z) t -
        operatorSecond κ q α ρ ν μ x y x' y' t z‖ ^ 2 ≤
      24 * B ^ 2 * (1 + R) ^ 2 * (planeEnergy q (x' t) z + planeEnergy q (y' t) z) +
        32 * κ * ρ ^ 2 * ((‖x t z‖ ^ 2 + ‖D‖ ^ 2) * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2)) := by
  have h := norm_sub_operator_sq_le_mul (q := q) (α := α) (ρ := ρ) (r := 0) hκ hν hμ hz x
    (fun _ _ => D) x' y' 0
  rw [norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [(operator_add_pair hy).1, (operator_add_pair hy).2, pairFirst, pairSecond]
  congr 3
  · module
  · module

/-- The pair of sections along the orbit in terms of the vortex. -/
theorem vortexSection_add_pair (κ : ℝ) (q α β : ℂ → ℂ) (ρ s ν : ℝ) (μ z : ℂ) :
    vortexSection κ q (fun w => s * α w) ρ ν μ z +
        (ρ * √(2 * κ)) • pairValue 0 !₂[0, s * β (ρ * z)] =
      pairValue !₂[ρ * q (ρ * z), s * ρ * √(2 * κ) * α (ρ * z)]
          !₂[0, s * ρ * √(2 * κ) * β (ρ * z)] +
        pairValue 0 !₂[I * ((conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2 : ℝ), 0] := by
  rw [vortexSection, ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _),
    ← pairEquiv_apply (_, _), ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp
    ring
  · ext i
    fin_cases i <;> simp
    ring

/-- The size of the connection of the vortex along the orbit. -/
theorem abs_lineForm_le {C ν : ℝ} {μ : ℂ} (hρ : 0 < ρ) (hC : ‖q (ρ * z)‖ ≤ C) (hν : |ν| ≤ B)
    (hμ : ‖μ‖ ≤ B) (hz : ‖z‖ ≤ R / ρ) :
    |(conj (ρ * q (ρ * z)) * flow ν μ z).re + ν / 2| ≤ 2 * B * C * R + B := by
  have hB : 0 ≤ B := (norm_nonneg μ).trans hμ
  have hC' : 0 ≤ C := (norm_nonneg _).trans hC
  refine (abs_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans ?_) ?_)
  · rw [norm_mul, RCLike.norm_conj, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hC hρ.le) (norm_flow_le hν hμ hz)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · rw [abs_div, abs_two]
    linarith

end Point

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {q α β : ℂ → ℂ} [T2Space Y]

/-- In the tube the extended Hessian is near the linearised equations at the pair of sections. -/
theorem LinearTube.IsAdapted.norm_sub_pair_sq_le {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (hκ : 0 < κ) {ρ s : ℝ} (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {R B C ε : ℝ} (hR : R / ρ < T.radius)
    (hB : ∀ t, |T.rotation t| ≤ B ∧ ‖T.shear t‖ ≤ B) (hC : ∀ z, ‖q z‖ ≤ C)
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {V : FrameFields he SpinorPair}
    (hwv : ∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
      pairValue !₂[ρ * q (ρ * p.2), s * ρ * √(2 * κ) * α (ρ * p.2)]
        !₂[0, s * ρ * √(2 * κ) * β (ρ * p.2)]‖ ≤ ε * (s * ρ))
    (hV : ∀ y ∉ T.image (R / ρ), V y = 0) (t : ℝ) (z : ℂ) :
    ‖I • deriv (fun s => firstPart (T.pull V (s, z / ρ))) t + (ρ : ℂ) •
        pairFirst κ q (fun w => s * α w) (fun w => s * β w)
          (fun z => firstPart (T.pull V (t, z / ρ))) (fun z => secondPart (T.pull V (t, z / ρ))) z -
        firstPart (T.pull (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ))‖ ^ 2 +
      ‖(ρ : ℂ) • pairSecond κ q (fun w => s * α w) (fun w => s * β w)
          (fun z => firstPart (T.pull V (t, z / ρ))) (fun z => secondPart (T.pull V (t, z / ρ))) z -
        I • deriv (fun s => secondPart (T.pull V (s, z / ρ))) t -
        secondPart (T.pull (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ))‖ ^ 2 ≤
      24 * B ^ 2 * (1 + R) ^ 2 * (planeEnergy q (fun z => firstPart (T.pull V (t, z / ρ))) z +
          planeEnergy q (fun z => secondPart (T.pull V (t, z / ρ))) z) +
        32 * (ε ^ 2 * (s * ρ) ^ 2 + (2 * B * C * R + B) ^ 2) *
          (‖firstPart (T.pull V (t, z / ρ))‖ ^ 2 + ‖secondPart (T.pull V (t, z / ρ))‖ ^ 2) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hzρ : ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  rcases le_or_gt ‖z‖ R with hz | hz
  · have hz' : ‖z / (ρ : ℂ)‖ < T.radius := by
      rw [hzρ]
      exact (div_le_div_of_nonneg_right hz hρ.le).trans_lt hR
    have hs2 : (0 : ℝ) < ρ * √(2 * κ) := by positivity
    set r : ℝ × ℂ → ℝ := fun p => (conj (ρ * q (ρ * p.2)) *
      flow (T.rotation p.1) (T.shear p.1) p.2).re + T.rotation p.1 / 2
    set D : ℝ × ℂ → SpinorPair := fun p => (ρ * √(2 * κ))⁻¹ • (extendedSection (0, w) (T p) -
      pairValue !₂[ρ * q (ρ * p.2), s * ρ * √(2 * κ) * α (ρ * p.2)]
        !₂[0, s * ρ * √(2 * κ) * β (ρ * p.2)] - pairValue 0 !₂[I * r p, 0]) with hD
    have hLt := hT.sliceOperator_eq (κ := κ) (q := q) (α := fun w => s * α w) hρ hn hw
      (x := fun t z => firstPart (D (t, z / ρ)))
      (y := fun t z => secondPart (D (t, z / ρ)) + !₂[0, s * β z])
      (V := V) (x' := fun t z => firstPart (T.pull V (t, z / ρ)))
      (y' := fun t z => secondPart (T.pull V (t, z / ρ))) (p := (t, z / ρ))
      (fun p hp => by
        have h1 := vortexSection_add_pair κ q α β ρ s (T.rotation p.1) (T.shear p.1) p.2
        have h2 := pairValue_add_smul (firstPart (D p)) (secondPart (D p)) 0
          !₂[0, s * β (ρ * p.2)] 1
        rw [ofReal_one, one_smul, one_smul, one_smul, add_zero, pairValue_parts] at h2
        rw [mul_div_cancel_left₀ _ hρ0, ← h2, smul_add, add_left_comm, h1, hD,
          smul_inv_smul₀ hs2.ne']
        abel)
      (fun p hp => by
        rw [mul_div_cancel_left₀ _ hρ0, pairValue_parts, T.pull_apply hp]) hz'
    simp only [mul_div_cancel₀ _ hρ0] at hLt
    rw [T.pull_apply hz', hLt, firstPart_pairValue, secondPart_pairValue]
    have h1 := VortexLine.norm_sub_pair_sq_le (q := q) (α := fun w => s * α w)
      (β := fun w => s * β w) (ρ := ρ) hκ.le (hB t).1 (hB t).2 hz
      (x := fun t z => firstPart (D (t, z / ρ)))
      (y := fun t z => secondPart (D (t, z / ρ)) + !₂[0, s * β z])
      (x' := fun t z => firstPart (T.pull V (t, z / ρ)))
      (y' := fun t z => secondPart (T.pull V (t, z / ρ))) (D := secondPart (D (t, z / ρ))) rfl
    refine h1.trans (add_le_add_right ?_ _)
    rcases lt_or_ge ‖z‖ R with h | h
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hz1 : ‖z / (ρ : ℂ)‖ < R / ρ := by
        rw [hzρ]
        exact div_lt_div_of_pos_right h hρ
      have h2 := hwv (t, z / ρ) hz1
      have h3 : |r (t, z / ρ)| ≤ 2 * B * C * R + B :=
        abs_lineForm_le hρ (hC _) (hB t).1 (hB t).2 hz1.le
      have h4 : ‖pairValue 0 !₂[I * (r (t, z / ρ) : ℂ), 0]‖ ^ 2 ≤ (2 * B * C * R + B) ^ 2 := by
        refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (abs_nonneg _) h3 2)
        rw [norm_pairValue_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp
      have h5 (x y : SpinorPair) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]
      have h6 := h5 (extendedSection (0, w) (T (t, z / ρ)) -
        pairValue !₂[ρ * q (ρ * (z / ρ)), s * ρ * √(2 * κ) * α (ρ * (z / ρ))]
          !₂[0, s * ρ * √(2 * κ) * β (ρ * (z / ρ))]) (pairValue 0 !₂[I * (r (t, z / ρ) : ℂ), 0])
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [norm_parts_sq, hD, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs2.le, inv_pow,
        mul_pow, Real.sq_sqrt (by positivity)]
      have h8 (N : ℝ) : 32 * κ * ρ ^ 2 * ((ρ ^ 2 * (2 * κ))⁻¹ * N) = 16 * N := by
        field_simp
        ring
      rw [h8, ← mul_pow]
      linarith
    · rw [T.pull_eq_zero hR.le hV (by rw [hzρ]; exact div_le_div_of_nonneg_right h hρ.le)]
      simp [firstPart_zero, secondPart_zero]
  · have e0 (t : ℝ) : T.pull V (t, z / ρ) = 0 :=
      T.pull_eq_zero hR.le hV (by rw [hzρ]; exact div_le_div_of_nonneg_right hz.le hρ.le)
    have e1 : (fun z => T.pull V (t, z / ρ)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with z' hz'
      refine T.pull_eq_zero hR.le hV ?_
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
      exact div_le_div_of_nonneg_right (le_of_lt hz') hρ.le
    have e2 : T.pull (sliceOperator hn isSmoothMap_zero hw V) (t, z / ρ) = 0 := by
      by_cases h : ‖z / (ρ : ℂ)‖ < T.radius
      · rw [T.pull_apply h]
        refine sliceOperator_eq_zero hn hw (T.eventuallyEq_zero hR hV fun ⟨p, hp, hp'⟩ => ?_)
        have h2 := ((T.eq_iff p (t, z / ρ) (lt_of_le_of_lt hp hR) h).1 hp').1
        have h3 : ‖z / (ρ : ℂ)‖ ≤ R / ρ := le_of_eq_of_le (congrArg norm h2.symm) hp
        rw [hzρ] at h3
        exact hz.not_ge ((div_le_div_iff_of_pos_right hρ).1 h3)
      · exact Set.indicator_of_notMem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) h _
    have e5 : (fun z => firstPart (T.pull V (t, z / ρ))) =ᶠ[𝓝 z] 0 :=
      e1.mono fun w hw => (congrArg firstPart hw).trans firstPart_zero
    have e6 : (fun z => secondPart (T.pull V (t, z / ρ))) =ᶠ[𝓝 z] 0 :=
      e1.mono fun w hw => (congrArg secondPart hw).trans secondPart_zero
    rw [(pair_of_eventuallyEq_zero e5 e6).1, (pair_of_eventuallyEq_zero e5 e6).2,
      planeEnergy_of_eventuallyEq_zero e5, planeEnergy_of_eventuallyEq_zero e6]
    simp [e0, e2, firstPart_zero, secondPart_zero]

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The linear estimate in a tube near a pair of sections without zeros.** -/
theorem LinearTube.IsAdapted.exists_le_pair {T : LinearTube e} (hT : T.IsAdapted he u v b)
    (h : IsHolomorphicPair q α β) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ R, ∀ᶠ ρ in Filter.atTop, ∀ s : ℝ, 1 ≤ s →
      ∀ (w : MonopoleFloer.Field Y) (hw : IsSmoothField w) (V : FrameFields he SpinorPair),
      (∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T p) -
        pairValue !₂[ρ * q (ρ * p.2), s * ρ * √(2 * κ) * α (ρ * p.2)]
          !₂[0, s * ρ * √(2 * κ) * β (ρ * p.2)]‖ ≤ ε * (s * ρ)) →
      (∀ y ∉ T.image (R / ρ), V y = 0) →
      c * (s * ρ) ^ 2 * ‖V‖ ^ 2 ≤ ‖sliceOperator hn isSmoothMap_zero hw V‖ ^ 2 := by
  obtain ⟨c, hc, hA⟩ := h.exists_le_line hκ
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨C, hC⟩ := h.exists_norm_le
  refine ⟨√(c / 32), c, by positivity, hc, fun R => ?_⟩
  have h1 : Filter.Tendsto (fun ρ : ℝ => R / ρ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  filter_upwards [Filter.eventually_gt_atTop 0, h1.eventually (gt_mem_nhds T.radius_pos),
    ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop hc).eventually_ge_atTop
      (24 * B ^ 2 * (1 + R) ^ 2 + 32 * (2 * B * C * R + B) ^ 2)] with ρ hρ hR hBR s hs w hw V hwv hV
  set L := sliceOperator hn isSmoothMap_zero hw V with hL
  obtain ⟨d, hd1, hd2⟩ := exists_between hR
  have hLd : ∀ y ∉ T.image d, L y = 0 := fun y hy => sliceOperator_eq_zero hn hw
    (T.eventuallyEq_zero hR hV fun ⟨p, hp, h⟩ => hy ⟨p, (lt_of_le_of_lt hp hd1 : ‖p.2‖ < d), h⟩)
  have hX := T.contDiff_pull V.contMDiff hR hV
  have hF := T.contDiff_pull L.contMDiff hd2 hLd
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, p.2 / ρ) : ℝ × ℂ) :=
    contDiff_fst.prodMk (contDiff_snd.div_const _)
  have h0 (t : ℝ) (z : ℂ) (hz : ρ * T.radius ≤ ‖z‖) :
      T.pull V (t, z / ρ) = 0 ∧ T.pull L (t, z / ρ) = 0 := by
    have h1 : T.radius ≤ ‖z / (ρ : ℂ)‖ := by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hρ.le, le_div_iff₀ hρ, mul_comm]
    exact ⟨T.pull_eq_zero hR.le hV (hR.le.trans h1), T.pull_eq_zero hd2.le hLd (hd2.le.trans h1)⟩
  have h2 (W : FrameFields he SpinorPair) {r : ℝ} (hr : r < T.radius)
      (hW : ∀ y ∉ T.image r, W y = 0) : ∫ t in 0..T.period,
        ∫ z, (‖firstPart (T.pull W (t, z / ρ))‖ ^ 2 + ‖secondPart (T.pull W (t, z / ρ))‖ ^ 2) =
          ρ ^ 2 * ‖W‖ ^ 2 := by
    have h3 := T.sq_mul_integral_eq he (f := fun y => ‖W y‖ ^ 2) (W.contMDiff.continuous.norm.pow 2)
      (fun y hy => by simp [hW y fun ⟨p, hp, h⟩ => hy ⟨p, lt_trans hp hr, h⟩]) ρ
    simp only [norm_parts_sq]
    rw [FrameFields.norm_eq, meanNorm_sq he W.contMDiff.continuous, h3]
    simp only [T.pull_comp (f := W) (φ := fun v => ‖v‖ ^ 2) (by simp)]
  have h3 := hA ρ s T.period (ρ * T.radius) (fun t z => firstPart (T.pull V (t, z / ρ)))
    (fun t z => secondPart (T.pull V (t, z / ρ))) (fun t z => firstPart (T.pull L (t, z / ρ)))
    (fun t z => secondPart (T.pull L (t, z / ρ))) hs T.period_pos
    (contDiff_firstPart.comp (hX.comp hσ)) (contDiff_secondPart.comp (hX.comp hσ))
    (contDiff_firstPart.continuous.comp (hF.continuous.comp hσ.continuous))
    (contDiff_secondPart.continuous.comp (hF.continuous.comp hσ.continuous))
    (fun t => by simp only [T.pull_add_period]) (fun t => by simp only [T.pull_add_period])
    (fun t z hz => by
      obtain ⟨e1, e2⟩ := h0 t z hz
      simp only [e1, e2, firstPart_zero, secondPart_zero, and_self]) fun t z => ?_
  · rw [h2 V hR hV, h2 L hd2 hLd] at h3
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h3) (show 0 < ρ ^ 2 by positivity)
    ring
  · refine (hT.norm_sub_pair_sq_le hκ hρ hn hR hB (fun z => (hC z).1) hw hwv hV t z).trans ?_
    have h4 := add_le_add
      (norm_sq_le_planeEnergy (q := q) (z := z) fun z => firstPart (T.pull V (t, z / ρ)))
      (norm_sq_le_planeEnergy (q := q) (z := z) fun z => secondPart (T.pull V (t, z / ρ)))
    have h5 := add_nonneg
      (planeEnergy_nonneg (q := q) (fun z => firstPart (T.pull V (t, z / ρ))) z)
      (planeEnergy_nonneg (q := q) (fun z => secondPart (T.pull V (t, z / ρ))) z)
    have h6 := mul_le_mul_of_nonneg_right hBR h5
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 32 * (2 * B * C * R + B) ^ 2 by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith

end SeibergWitten.VortexLine
