/-
The gain of a difference of each order along the boundary of a constrained system.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.DifferenceGain

/-!
# The gain of each order

Differences of high order gain any given power of the step.  A difference of order `q` at the step
`2 s` is `2 ^ q` times the one at `s` up to higher differences, so a power `a` gained by these is
gained by the difference of order `q` when `a ≤ q - 1 / 2`: differences of order `p ≥ 1` gain
`p - 1 / 2`.

## Main results

* `KapustinWitten.StatementNotions.IsConstrainedSystem.isGain_order`: the gain.
-/

open MeasureTheory Set Filter Topology Finset
open scoped ContDiff RealInnerProductSpace fwdDiff ENNReal

noncomputable section

namespace KapustinWitten.StatementNotions

variable {F : Type*} [NormedAddCommGroup F]

/-- The mass of a sum, with a parameter. -/
theorem weightMass_add_le_of_pos {lam : ℝ} {K : Set Coord} (hK : MeasurableSet K) {v : Coord → F}
    (hv : ContinuousOn v (K ∩ upperPart)) (w : Coord → F) {ρ : ℝ} (hρ : 0 < ρ) :
    weightMass lam K (fun z => v z + w z) ≤
      ENNReal.ofReal (1 + ρ) * weightMass lam K v +
        ENNReal.ofReal (1 + ρ⁻¹) * weightMass lam K w := by
  have hm := hK.inter isOpen_upperPart.measurableSet
  have hc : ContinuousOn (fun z : Coord => z 3 ^ (-2 * lam - 1)) (K ∩ upperPart) :=
    (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (ne_of_gt hz.2)
  have ha : AEMeasurable (fun z => ENNReal.ofReal (1 + ρ) *
      ENNReal.ofReal (z 3 ^ (-2 * lam - 1) * ‖v z‖ ^ 2)) (volume.restrict (K ∩ upperPart)) :=
    ((hc.mul (hv.norm.pow 2)).aemeasurable hm).ennreal_ofReal.const_mul _
  simp only [weightMass]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' ha]
  refine setLIntegral_mono' hm fun z hz => ?_
  have hy : 0 ≤ z 3 ^ (-2 * lam - 1) := Real.rpow_nonneg (le_of_lt hz.2) _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (‖v z‖ + ‖w z‖) ^ 2 ≤ (1 + ρ) * ‖v z‖ ^ 2 + (1 + ρ⁻¹) * ‖w z‖ ^ 2 := by
    have h2 : 0 ≤ ρ⁻¹ * (ρ * ‖v z‖ - ‖w z‖) ^ 2 := by positivity
    have e : ρ⁻¹ * (ρ * ‖v z‖ - ‖w z‖) ^ 2 =
        ρ * ‖v z‖ ^ 2 - 2 * ‖v z‖ * ‖w z‖ + ρ⁻¹ * ‖w z‖ ^ 2 := by
      field_simp
      ring
    linarith [h2.trans_eq e]
  have := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v z) (w z)) 2).trans h1) hy
  linarith

variable [InnerProductSpace ℝ F] {Ω : Set Coord} {ε : ℝ} {A P : F →L[ℝ] F}
  {a : Fin 3 → Coord → F →L[ℝ] F} {L : Coord → F →L[ℝ] F} {Q : F →L[ℝ] F →L[ℝ] F}
  {f U : Coord → F} {K : Set Coord}

/-- One step down in the order. -/
theorem IsConstrainedSystem.isGain_of_higher (h : IsConstrainedSystem Ω ε A P a L Q f U)
    {w : Coord} (hw : w 3 = 0) {q : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r + 1 / 2 ≤ q)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hhigh : ∀ l, IsGain (ε / 2 - 1) r K fun s z => ‖Δ_[s • w]^[q + (l + 1)] U z‖) :
    IsGain (ε / 2 - 1) r K fun s z => ‖Δ_[s • w]^[q] U z‖ := by
  set lam := ε / 2 - 1 with hlam
  set v : ℝ → Coord → ℝ := fun s z => ‖Δ_[s • w]^[q] U z‖
  set H : ℝ → Coord → ℝ := fun s z => ∑ l ∈ range q,
    ((2 : ℝ) ^ (q - (l + 1)) * q.choose (l + 1) * ((2 : ℝ) ^ q)⁻¹) *
      ‖Δ_[s • w]^[q + (l + 1)] U z‖
  obtain ⟨CH, hCH0, hH⟩ : IsGain lam r K H :=
    IsGain.sum hK.measurableSet _ fun l _ => (hhigh l).smul _
  obtain ⟨Cu, -, hCu⟩ := h.exists_fwdDiff_dirIter_bound hK hKΩ hw hw q 0
  obtain ⟨s₁, hs₁, hev⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hH.and (hCu.and (h.eventually_contDiffAt hK hKΩ hw q)))
  have hm : weightMass lam K (fun z => Cu * z 3 ^ (3 * ε / 4 - 1)) ≠ ⊤ := by
    rw [weightMass_const_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (weightMass_rpow_ne_top hK (by linarith [h.exponent]))
  set M₀ := (weightMass lam K fun z => Cu * z 3 ^ (3 * ε / 4 - 1)).toReal
  set B := max (M₀ / (s₁ / 2) ^ (2 * r)) (12 * CH) with hB
  have hB0 : 0 ≤ B := le_max_of_le_right (by linarith)
  have hpt : ∀ s ∈ Set.Ioo 0 s₁, ∀ z ∈ K ∩ upperPart,
      v s z ≤ ((2 : ℝ) ^ q)⁻¹ * v (2 * s) z + H s z := fun s _ z _ => by
    have e : Δ_[(2 * s) • w]^[q] U z = (2 : ℝ) ^ q • Δ_[s • w]^[q] U z +
        ∑ l ∈ range q, ((2 : ℝ) ^ (q - (l + 1)) * q.choose (l + 1)) •
          Δ_[s • w]^[q + (l + 1)] U z := by
      rw [mul_comm 2 s, mul_smul, two_smul, smul_add, fwdDiff_iter_double, Finset.sum_range_succ']
      simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      rw [add_comm]
    have e' : Δ_[s • w]^[q] U z = ((2 : ℝ) ^ q)⁻¹ • Δ_[(2 * s) • w]^[q] U z -
        ∑ l ∈ range q, ((2 : ℝ) ^ (q - (l + 1)) * q.choose (l + 1) * ((2 : ℝ) ^ q)⁻¹) •
          Δ_[s • w]^[q + (l + 1)] U z := by
      rw [e, smul_add, Finset.smul_sum]
      simp [smul_smul, mul_comm (((2 : ℝ) ^ q)⁻¹)]
    simp only [v, H]
    conv_lhs => rw [e']
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ((norm_sum_le _ _).trans (le_of_eq
      (Finset.sum_congr rfl fun l _ => ?_))))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbd : ∀ n : ℕ, ∀ s ∈ Set.Ioo 0 s₁, s₁ * (1 / 2) ^ (n + 1) ≤ s →
      weightMass lam K (v s) ≤ ENNReal.ofReal (B * s ^ (2 * r)) := by
    have hbase : ∀ s ∈ Set.Ioo 0 s₁, s₁ / 2 ≤ s →
        weightMass lam K (v s) ≤ ENNReal.ofReal (B * s ^ (2 * r)) := fun s hs hle => by
      refine (weightMass_mono hK.measurableSet (g := fun z => Cu * z 3 ^ (3 * ε / 4 - 1))
        fun z hz => ?_).trans ?_
      · have := (hev hs).2.1 z hz
        simp only [pow_zero, one_mul, dirIter, List.replicate_zero,
          NahmPole.tangentialDeriv] at this
        simp only [v, norm_norm]
        exact this.trans (le_abs_self _)
      rw [← ENNReal.ofReal_toReal hm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < (s₁ / 2) ^ (2 * r) := Real.rpow_pos_of_pos (half_pos hs₁) _
      calc M₀ = M₀ / (s₁ / 2) ^ (2 * r) * (s₁ / 2) ^ (2 * r) := by field_simp
        _ ≤ B * s ^ (2 * r) := mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow (half_pos hs₁).le hle (by linarith)) hpos.le hB0
    intro n
    induction n with
    | zero => exact fun s hs hle => hbase s hs (by linarith)
    | succ n ih =>
      intro s hs hle
      rcases le_or_gt (s₁ / 2) s with hge | hlt
      · exact hbase s hs hge
      have hs0 : 0 < s := hs.1
      have hs2 : 2 * s ∈ Set.Ioo 0 s₁ := ⟨by linarith, by linarith⟩
      have h2 := ih (2 * s) hs2 (by rw [pow_succ] at hle; linarith)
      have hc : ContinuousOn (v (2 * s)) (K ∩ upperPart) := fun z hz =>
        ((hev hs2).2.2 z hz).2.continuousAt.norm.continuousWithinAt
      refine (weightMass_mono hK.measurableSet (g := fun z => ((2 : ℝ) ^ q)⁻¹ * v (2 * s) z +
        H s z) fun z hz => ?_).trans ?_
      · simp only [v, norm_norm]
        exact (hpt s hs z hz).trans (le_abs_self _)
      refine (weightMass_add_le_of_pos hK.measurableSet
        (v := fun z => ((2 : ℝ) ^ q)⁻¹ * v (2 * s) z)
        (continuousOn_const.mul hc) _ (show (0 : ℝ) < 1 / 2 by norm_num)).trans ?_
      rw [weightMass_const_mul]
      refine (add_le_add (mul_le_mul_right (mul_le_mul_right h2 _) _)
        (mul_le_mul_right (hev hs).1.2 _)).trans ?_
      have hsr : 0 ≤ s ^ (2 * r) := Real.rpow_nonneg hs0.le _
      have h2r : 0 ≤ B * (2 * s) ^ (2 * r) := mul_nonneg hB0 (Real.rpow_nonneg hs2.1.le _)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (by positivity) h2r))
          (mul_nonneg (by norm_num) (mul_nonneg hCH0 hsr))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (((2 : ℝ) ^ q)⁻¹) ^ 2 * (2 : ℝ) ^ (2 * r) ≤ 1 / 2 := by
        rw [← Real.rpow_natCast 2 q, ← Real.rpow_neg two_pos.le,
          ← Real.rpow_natCast (_ ^ (_ : ℝ)) 2, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        linarith
      have h3 := mul_le_mul_of_nonneg_right hpow (mul_nonneg hB0 hsr)
      have h4 := mul_le_mul_of_nonneg_right (le_max_right (M₀ / (s₁ / 2) ^ (2 * r)) (12 * CH)) hsr
      rw [← hB] at h4
      rw [Real.mul_rpow two_pos.le hs0.le, show (1 : ℝ) + (1 / 2)⁻¹ = 3 by norm_num]
      linarith
  refine ⟨B, hB0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs₁] with s hs
  refine ⟨fun z hz => ((hev hs).2.2 z hz).2.continuousAt.norm.continuousWithinAt, ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hs.1 hs₁) (by norm_num : (1 / 2 : ℝ) < 1)
  refine hbd n s hs ?_
  rw [lt_div_iff₀ hs₁] at hn
  rw [pow_succ]
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n]

/-- **The gain of each order**: a difference of order `p ≥ 1` gains `p - 1 / 2`. -/
theorem IsConstrainedSystem.isGain_order (h : IsConstrainedSystem Ω ε A P a L Q f U) {w : Coord}
    (hw : w 3 = 0) {p : ℕ} (hp : 1 ≤ p) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsGain (ε / 2 - 1) ((p : ℝ) - 1 / 2) K fun s z => ‖Δ_[s • w]^[p] U z‖ := by
  have hθ : 0 < ε / (1 + ε) := div_pos h.exponent (by linarith [h.exponent])
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
  obtain ⟨k, hk⟩ := exists_nat_ge (((p : ℝ) - 1 / 2) / (ε / (1 + ε)))
  rw [div_le_iff₀ hθ] at hk
  suffices hall : ∀ d q, p ≤ q → 2 ^ k ≤ q + d →
      IsGain (ε / 2 - 1) ((p : ℝ) - 1 / 2) K fun s z => ‖Δ_[s • w]^[q] U z‖ from
    hall (2 ^ k) p le_rfl (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero => exact fun q _ hq => (h.isGain k hw q hq K hK hKΩ).of_le hk
  | succ d ih =>
    intro q hpq hq
    have hpq' : (p : ℝ) ≤ q := Nat.cast_le.2 hpq
    exact h.isGain_of_higher hw (by linarith) (by linarith) hK hKΩ
      fun l => ih _ (by omega) (by omega)

end KapustinWitten.StatementNotions

end
