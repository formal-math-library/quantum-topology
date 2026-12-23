/-
The inequality of Sobolev along the sheets of a curve near an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetDifference
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPiece
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetShare
import Canon.Lemmas.SeibergWitten.VortexEnd.SlopeBounds
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange

/-!
# The inequality of Sobolev along the sheets

The norm with exponent four of a function on an end is bounded by the product of the norms in mean
square of its derivatives along the sheets of a holomorphic curve and of those along the fibres.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.sheetSlope_add`: the mean slope of the sheets is periodic.
* `SeibergWitten.VortexEnd.IsSheets.exists_integral_pow_four_le`: the inequality.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ S ρ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {p : ℂ × ℂ}

/-- The integral of a periodic function over the next period. -/
theorem setIntegral_add_period {A : ℂ → ℝ} (hA : ∀ b, A (b + τ * I) = A b) (c d : ℝ) :
    ∫ b in {b : ℂ | b.im ∈ Ioc (c + τ) (d + τ)}, A b = ∫ b in {b : ℂ | b.im ∈ Ioc c d}, A b := by
  rw [← (measurePreserving_add_right volume (τ * I)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _)]
  simp only [hA]
  congr 2
  ext b
  simp

/-- Integrals of functions on the quotient over three periods. -/
theorem HasEndSupport.setIntegral_three_periods {G : ℂ × ℂ → ℝ} (h : HasEndSupport S G)
    (hG : Continuous G) (hτ : 0 ≤ τ)
    (hper : ∀ b z, G (b + τ * I, exp (-(φ * I)) * z) = G (b, z)) :
    ∫ b in {b : ℂ | b.im ∈ Ioc τ (2 * τ)}, ∫ z, G (b, z) = ∫ p in period τ, G p ∧
      ∫ p in period (3 * τ), G p = 3 * ∫ p in period τ, G p := by
  have h1 (b : ℂ) : ∫ z, G (b + τ * I, z) = ∫ z, G (b, z) := by
    rw [← integral_comp_rotation φ]
    simp only [hper]
  have h2 := setIntegral_add_period (A := fun b => ∫ z, G (b, z)) h1 0 τ
  have h3 := setIntegral_add_period (A := fun b => ∫ z, G (b, z)) h1 τ (2 * τ)
  rw [zero_add, ← two_mul] at h2
  rw [← two_mul, show 2 * τ + τ = 3 * τ by ring, h2] at h3
  have h4 := (h.setIntegral_planes (τ := τ) hG).2
  obtain ⟨h5, h6⟩ := h.setIntegral_planes (τ := 3 * τ) hG
  refine ⟨h2.trans h4.symm, ?_⟩
  have h7 (c d : ℝ) : MeasurableSet {b : ℂ | b.im ∈ Ioc c d} :=
    measurableSet_Ioc.preimage measurable_im
  have h8 (c d e : ℝ) (hc : c ≤ d) (hd : d ≤ e) :
      {b : ℂ | b.im ∈ Ioc c e} = {b : ℂ | b.im ∈ Ioc c d} ∪ {b : ℂ | b.im ∈ Ioc d e} := by
    ext b
    change b.im ∈ Ioc c e ↔ b.im ∈ Ioc c d ∪ Ioc d e
    rw [Ioc_union_Ioc_eq_Ioc hc hd]
  have h9 (c d e : ℝ) : Disjoint {b : ℂ | b.im ∈ Ioc c d} {b : ℂ | b.im ∈ Ioc d e} :=
    disjoint_left.2 fun b hb hb' => not_le.2 hb'.1 hb.2
  rw [h6, h8 0 τ (3 * τ) hτ (by linarith), h8 τ (2 * τ) (3 * τ) (by linarith) (by linarith)]
  have i1 {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 3 * τ) :
      IntegrableOn (fun b => ∫ z, G (b, z)) {b | b.im ∈ Ioc c d} :=
    h5.mono_set fun b hb => ⟨hc.trans_lt hb.1, hb.2.trans hd⟩
  rw [setIntegral_union ?_ ((h7 _ _).union (h7 _ _)) (i1 le_rfl (by linarith))
    ((i1 hτ (by linarith)).union (i1 (by linarith) le_rfl)), setIntegral_union (h9 _ _ _) (h7 _ _)
    (i1 hτ (by linarith)) (i1 (by linarith) le_rfl), h2, h3, ← h4]
  · ring
  · exact disjoint_union_right.2 ⟨h9 _ _ _, disjoint_left.2 fun b hb hb' =>
      not_le.2 hb'.1 (hb.2.trans (by linarith))⟩

/-- The weights of the sheets after a period. -/
theorem IsSheets.exists_sheetWeight_add (ha : IsSheets τ φ S a) (ρ : ℝ) : ∃ σ : Equiv.Perm (Fin m),
    ∀ i (b z : ℂ), S < b.re → sheetWeight ρ a (b + τ * I) (exp (-(φ * I)) * z) i =
      sheetWeight ρ a b z (σ i) ∧ deriv (a i) (b + τ * I) = exp (-(φ * I)) * deriv (a (σ i)) b := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  refine ⟨σ, fun i b z hb => ⟨?_, ?_⟩⟩
  · rw [sheetWeight, sheetWeight, hσ i b hb, ← mul_sub, norm_mul, ← neg_mul, ← ofReal_neg,
      norm_exp_ofReal_mul_I, one_mul]
  · have h1 : (fun c => a i (c + τ * I)) =ᶠ[𝓝 b] fun c => exp (-(φ * I)) * a (σ i) c := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with c hc
        using hσ i c hc
    have h2 := h1.deriv_eq
    rw [deriv_comp_add_const, deriv_const_mul_field] at h2
    exact h2

/-- The mean slope of the sheets and the distance to them after a period. -/
theorem IsSheets.sheetSlope_add (ha : IsSheets τ φ S a) (ρ : ℝ) {b : ℂ} (hb : S < b.re) (z : ℂ) :
    sheetSlope ρ a (b + τ * I) (exp (-(φ * I)) * z) = exp (-(φ * I)) * sheetSlope ρ a b z ∧
      sheetDistance ρ a (b + τ * I) (exp (-(φ * I)) * z) = sheetDistance ρ a b z := by
  obtain ⟨σ, hσ⟩ := ha.exists_sheetWeight_add ρ
  simp only [sheetSlope, sheetDistance, (hσ _ b z hb).1, (hσ _ b z hb).2]
  constructor
  · rw [Equiv.sum_comp σ fun i => (sheetWeight ρ a b z i : ℂ),
      Equiv.sum_comp σ fun i => (sheetWeight ρ a b z i : ℂ) * (exp (-(φ * I)) * deriv (a i) b),
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Equiv.sum_comp σ fun i => sheetWeight ρ a b z i]

/-- The distance to the sheets and their shares are smooth. -/
theorem IsSheets.contDiffOn_sheetDistance (ha : IsSheets τ φ S a) (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => sheetDistance ρ a q.1 q.2) {q | S < q.1.re} ∧
      ∀ i, ContDiffOn ℝ ∞ (sheetShare ρ a i) {q | S < q.1.re} := by
  rcases isEmpty_or_nonempty (Fin m) with h | h
  · simp [sheetDistance, contDiffOn_const]
  · have h1 (i : Fin m) :
        ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => sheetWeight ρ a q.1 q.2 i) {q | S < q.1.re} :=
      ContDiffOn.inv ((contDiffOn_snd.sub ((((ha.differentiableOn i).contDiffOn
        (isOpen_lt continuous_const continuous_re)).restrict_scalars ℝ).comp contDiffOn_fst
          fun p hp => hp)).norm_sq ℝ |>.add contDiffOn_const) fun q _ => by positivity
    have h2 (q : ℂ × ℂ) : 0 < ∑ i, sheetWeight ρ a q.1 q.2 i :=
      Finset.sum_pos (fun i _ => sheetWeight_pos hρ _ _ i) Finset.univ_nonempty
    have h3 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => ∑ i, sheetWeight ρ a q.1 q.2 i) {q | S < q.1.re} :=
      ContDiffOn.sum fun i _ => h1 i
    exact ⟨(h3.sqrt fun q _ => (h2 q).ne').inv fun q _ => (Real.sqrt_pos.2 (h2 q)).ne',
      fun i => (h1 i).div h3 fun q _ => (h2 q).ne'⟩

/-- **The inequality of Sobolev along the sheets**, with different lengths along the sheets and
across them. -/
theorem IsSheets.exists_integral_pow_four_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) :
    ∃ C S' : ℝ, 0 ≤ C ∧ S ≤ S' ∧ ∀ {ρ : ℝ} {f : ℂ × ℂ → ℂ} {c : ℂ}, 1 ≤ ρ → HasEndSupport S' f →
      ContDiff ℝ ∞ f → ‖c‖ = 1 → (∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = c * f (b, z)) →
      ∫ p in period τ, ‖f p‖ ^ 4 ≤ C * (∫ p in period τ, alongDensity
        (fun q => sheetSlope ρ a q.1 q.2) (fun q => sheetDistance ρ a q.1 q.2) f p) *
          ∫ p in period τ, acrossDensity ρ f p := by
  obtain ⟨C₁, S₁, hS₁, h1⟩ := ha.exists_norm_iteratedDeriv_sub_le hτ 1
  obtain ⟨C₂, S₂, hS₂, h2⟩ := ha.exists_norm_sheetSlope_le hτ
  have h3 : ∀ᶠ b in comap re atTop, ∀ i, ‖a i b‖ < 1 := eventually_all.2 fun i =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (ha.tendsto i)).eventually_lt_const one_pos
  obtain ⟨S₃, -, h4⟩ := (atTop_basis.comap re).eventually_iff.1 h3
  set K := max (4 * |C₁| * m) (max 4 (2 * |C₂|)) with hK
  obtain ⟨C, hC, h5⟩ := exists_integral_piece_le hτ K
  set S' := max (max S S₁) (max S₂ S₃) with hS'
  refine ⟨m ^ 4 * C * 9 + 9 * C, S', by positivity, (le_max_left _ _).trans (le_max_left _ _),
    fun {ρ f c} hρ h hf hc hper => ?_⟩
  have ha' := ha.mono ((le_max_left S S₁).trans (le_max_left _ (max S₂ S₃)))
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have s1 := ha'.contDiffOn_sheetSlope hρ0
  obtain ⟨s2, s3⟩ := ha'.contDiffOn_sheetDistance hρ0
  have s4 {b : ℂ} (hb : S' < b.re) (z : ℂ) := ha'.sheetSlope_add ρ hb z
  set s : ℂ × ℂ → ℂ := fun q => sheetSlope ρ a q.1 q.2 with hs
  set D : ℂ × ℂ → ℝ := fun q => sheetDistance ρ a q.1 q.2 with hD
  obtain ⟨A1, A2⟩ := (h.density hf s1 s2.continuousOn).1
  obtain ⟨B1, B2⟩ := h.acrossDensity hf ρ
  have n1 (b z : ℂ) : ‖f (b + τ * I, exp (-(φ * I)) * z)‖ = ‖f (b, z)‖ := by
    rw [hper, norm_mul, hc, one_mul]
  have A3 := (A1.setIntegral_three_periods (φ := φ) A2 hτ.le fun b z =>
    (h.density_add hf hc hper (fun b z hb => s4 hb z) b z).1).2
  have B3 := (B1.setIntegral_three_periods (φ := φ) B2 hτ.le fun b z => by
    simp only [acrossDensity, n1, norm_fibreDeriv_add hf hc hper]).2
  have F1 : HasEndSupport S' fun p => ‖f p‖ ^ 4 :=
    h.of_eventuallyEq fun p hp => by simp [hp.self_of_nhds]
  rw [← (F1.setIntegral_three_periods (φ := φ) (hf.continuous.norm.pow 4) hτ.le fun b z => by
    simp only [n1]).1]
  have A0 : 0 ≤ ∫ p in period τ, alongDensity s D f p := integral_nonneg fun p => by
    simp only [alongDensity]
    positivity
  have B0 : 0 ≤ ∫ p in period τ, acrossDensity ρ f p := integral_nonneg fun p => by
    simp only [acrossDensity]
    positivity
  have K1 : 4 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have h6 := h5 (l := fun _ => 1) (a := fun _ => 0) (M := 0) (ρ := ρ) h hf s1 s2.continuousOn
      contDiffOn_const (differentiableOn_const _) (by simp) fun p hp => by
        have h7 : K * ρ ≥ 0 := by positivity
        simp [hs, hD, sheetSlope, sheetDistance, h7]
        exact fun _ _ => by linarith
    simp only [abs_one, one_mul] at h6
    refine h6.trans ?_
    rw [A3, B3, mul_assoc, mul_assoc]
    nlinarith [mul_nonneg hC (mul_nonneg A0 B0), mul_nonneg (by positivity : (0 : ℝ) ≤ m ^ 4)
      (mul_nonneg hC (mul_nonneg A0 B0))]
  · have h6 (i : Fin m) := h5 (l := sheetShare ρ a i) (a := a i) (M := 1) (ρ := ρ) h hf s1
      s2.continuousOn (s3 i) (ha'.differentiableOn i)
      (fun b hb => (h4 (show S₃ ≤ b.re from ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_of_lt hb)))) i).le) fun p hp => by
        have p1 : S < p.1.re := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hp
        have p2 : S₁ < p.1.re := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hp
        have p3 : S₂ < p.1.re := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp
        have h7 := sheetShare_mul_le (p := p) (s := deriv (a i) p.1 - s p) (abs_nonneg C₂) hρ0 i (by
          rw [norm_sub_rev]
          exact ((h2 ρ p s hρ p3 hs).2.1 i).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)))
        have h8 (v : ℂ) (hv : ‖v‖ ≤ 1) := abs_fderiv_sheetShare_le (p := p) (fun i =>
          (ha.differentiableOn i).differentiableAt
            ((isOpen_lt continuous_const continuous_re).mem_nhds p1)) (abs_nonneg C₁) hρ0
          (fun i j => by
            have h9 := h1 i j p.1 p2
            rw [iteratedDeriv_one, iteratedDeriv_one] at h9
            exact h9.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))) i hv
        have hD0 : 0 ≤ D p := inv_nonneg.2 (Real.sqrt_nonneg _)
        exact ⟨h7.1, h7.2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
          (le_max_right _ _)) hD0), fun v hv => ⟨(h8 v hv).1.trans (le_max_left _ _),
            (h8 v hv).2.trans (mul_le_mul_of_nonneg_right K1 hρ0.le)⟩⟩
    have g1 (i : Fin m) : HasEndSupport S' fun p => (|sheetShare ρ a i p| * ‖f p‖) ^ 4 :=
      h.of_eventuallyEq fun p hp => by simp [hp.self_of_nhds]
    have g2 (i : Fin m) : Continuous fun p => (|sheetShare ρ a i p| * ‖f p‖) ^ 4 :=
      (g1 i).continuous (((s3 i).continuousOn.abs.mul hf.continuous.norm.continuousOn).pow 4)
    have g3 (p : ℂ × ℂ) : ‖f p‖ ^ 4 ≤ m ^ 3 * ∑ i, (|sheetShare ρ a i p| * ‖f p‖) ^ 4 := by
      have h7 := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun i : Fin m => |sheetShare ρ a i p| * ‖f p‖) (fun i _ => by positivity) 3
      rw [← Finset.sum_mul, Finset.card_univ, Fintype.card_fin] at h7
      refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 4).trans h7
      refine le_mul_of_one_le_left (norm_nonneg _) ((le_abs_self _).trans' ?_ |>.trans
        (Finset.abs_sum_le_sum_abs _ _))
      have h8 : 0 < ∑ i, sheetWeight ρ a p.1 p.2 i :=
        Finset.sum_pos (fun i _ => sheetWeight_pos hρ0 _ _ i) Finset.univ_nonempty
      simp only [sheetShare, ← Finset.sum_div, div_self h8.ne', le_refl]
    have g4 (i : Fin m) : IntegrableOn (fun b => ∫ z, (|sheetShare ρ a i (b, z)| * ‖f (b, z)‖) ^ 4)
        {b : ℂ | b.im ∈ Ioc τ (2 * τ)} :=
      ((g1 i).setIntegral_planes (τ := 2 * τ) (g2 i)).1.mono_set fun b hb =>
        ⟨hτ.trans hb.1, hb.2⟩
    calc _ ≤ ∫ b in {b : ℂ | b.im ∈ Ioc τ (2 * τ)}, m ^ 3 * ∑ i,
          ∫ z, (|sheetShare ρ a i (b, z)| * ‖f (b, z)‖) ^ 4 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun b => integral_nonneg fun z => by
            positivity) ((integrable_finsetSum _ fun i _ => g4 i).const_mul _)
              (ae_of_all _ fun b => ?_)
          have h7 (i : Fin m) := (g1 i).integrable (g2 i) b
          refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
            ((integrable_finsetSum Finset.univ fun i _ => h7 i).const_mul (m ^ 3 : ℝ))
            (ae_of_all _ fun z => g3 (b, z))).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum _ fun i _ => h7 i]
      _ = m ^ 3 * ∑ i, ∫ b in {b : ℂ | b.im ∈ Ioc τ (2 * τ)},
          ∫ z, (|sheetShare ρ a i (b, z)| * ‖f (b, z)‖) ^ 4 := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => g4 i]
      _ ≤ m ^ 3 * ∑ i : Fin m, C * (∫ p in period (3 * τ), alongDensity s D f p) *
          ∫ p in period (3 * τ), acrossDensity ρ f p := by
          gcongr with i
          exact h6 i
      _ ≤ _ := by
          rw [A3, B3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          nlinarith [mul_nonneg hC (mul_nonneg A0 B0), mul_nonneg (by positivity : (0 : ℝ) ≤ m ^ 4)
            (mul_nonneg hC (mul_nonneg A0 B0))]

end SeibergWitten.VortexEnd
