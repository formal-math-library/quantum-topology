/-
The first tangential derivatives of a solution of a perturbed system with a simple pole.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.CutoffEquation
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.SlopeMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Chebyshev

/-!
# Tangential regularity of solutions at a pole

The difference quotients along the boundary of a solution of `P u + R u = 0` solve the system up to
a source bounded by the first derivatives, so the local inequality bounds them uniformly and
Fatou's lemma puts the tangential derivatives in the weight of `u` itself.

## Main results

* `NahmPole.PoleData.integrableOn_weight_fderiv`: the first derivatives in one power less.
* `NahmPole.PoleData.integrableOn_weight_tangential`: the tangential ones in the weight of `u`.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A difference quotient is bounded by the derivative on the segment. -/
theorem norm_slope_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E → X}
    {x w : E} {h : ℝ} (hh : h ≠ 0) {M : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + (s * h) • w))
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + (s * h) • w) w‖ ≤ M) :
    ‖h⁻¹ • (f (x + h • w) - f x)‖ ≤ M := by
  have hγ : ∀ s, HasDerivAt (fun s : ℝ => x + (s * h) • w) (h • w) s := fun s => by
    simpa using ((((hasDerivAt_id s).mul_const h).smul_const w).const_add x)
  have hb : ‖f (x + h • w) - f x‖ ≤ |h| * M := by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' (f := f ∘ fun s : ℝ => x + (s * h) • w)
      (a := 0) (b := 1) (C := |h| * M)
      (fun s hs => (((hd s hs).hasFDerivAt.comp_hasDerivAt s (hγ s))).hasDerivWithinAt)
      (fun s hs => by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM s (Ico_subset_Icc_self hs)) (abs_nonneg _))
      1 (right_mem_Icc.2 zero_le_one)
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hh)]
  exact hb

variable [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {ι : Type*} [Fintype ι]

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m lam ε C₀ c : ℝ} {W : Set E} {R : E → F →L[ℝ] F} {u : E → F}

omit [CompleteSpace F] in
/-- A solution of finite weighted norm has its first derivatives square integrable in the weight of
one power less. -/
theorem integrableOn_weight_fderiv (h : PoleData t e v A a G m) (hW : IsOpen W) (hc : 0 < c)
    (hpos : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    (hlam : |lam| < m) (hε : 0 < ε)
    (hRb : ∀ x ∈ W, 0 < t x → ‖R x‖ ≤ C₀ * t x ^ (ε - 1))
    (hu : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ 2 u x)
    (heq : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = 0)
    (iN : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
      ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)) (K ∩ {x | 0 < t x}) μ := by
  obtain ⟨K', hK', hK'W, -, C, -, hest⟩ :=
    h.exists_cutoff_equation_estimate (μ := μ) hW hc hpos hlam hε hRb hK hKW
  refine (hest u (fun _ => 0) (fun x hx => hu x (hK'W hx)) (fun _ _ _ => continuousAt_const)
    (fun x hx => heq x (hK'W hx)) (iN K' hK' hK'W) ?_).1
  simp

/-- **Tangential regularity.**  The derivatives along the boundary of a solution of finite
weighted norm have finite norm in the same weight. -/
theorem integrableOn_weight_tangential (h : PoleData t e v A a G m) (hW : IsOpen W) (hc : 0 < c)
    (hpos : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    (hlam : |lam| < m) (hε : 0 < ε)
    (hRb : ∀ x ∈ W, 0 < t x → ‖R x‖ ≤ C₀ * t x ^ (ε - 1)) (j : ι)
    (hRd : ∀ x ∈ W, 0 < t x → DifferentiableAt ℝ R x)
    (hRb' : ∀ x ∈ W, 0 < t x → ‖fderiv ℝ R x (v j)‖ ≤ C₀ * t x ^ (ε - 1))
    (hu : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ 2 u x)
    (heq : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = 0)
    (iN : ∀ K, IsCompact K → K ⊆ W →
      IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2) (K ∩ {x | 0 < t x}) μ)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) :
    IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖fderiv ℝ u x (v j)‖ ^ 2)
      (K ∩ {x | 0 < t x}) μ := by
  obtain ⟨K', hK', hK'W, hKK', C, hC, hest⟩ :=
    h.exists_cutoff_equation_estimate (μ := μ) hW hc hpos hlam hε hRb hK hKW
  obtain ⟨r, hr, hrW⟩ := hK'.exists_cthickening_subset_open hW hK'W
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set K₂ := Metric.cthickening r K'
  have hK₂ : IsCompact K₂ := hK'.cthickening
  set S := {x : E | 0 < t x}
  have hSo : IsOpen S := isOpen_lt continuous_const t.continuous
  set D : E → ℝ := fun x => t x ^ (-2 * lam + 1) * (‖fderiv ℝ u x e‖ ^ 2 +
    ∑ i, ‖fderiv ℝ u x (v i)‖ ^ 2)
  set N : E → ℝ := fun x => t x ^ (-2 * lam - 1) * ‖u x‖ ^ 2
  have iD : IntegrableOn D (K₂ ∩ S) μ :=
    h.integrableOn_weight_fderiv hW hc hpos hlam hε hRb hu heq iN hK₂ hrW
  have iN₂ : IntegrableOn N (K₂ ∩ S) μ := iN K₂ hK₂ hrW
  have hm : ∀ {K : Set E}, IsCompact K → MeasurableSet (K ∩ S) := fun hK =>
    hK.measurableSet.inter hSo.measurableSet
  have cw : ∀ p : ℝ, ∀ x ∈ S, ContinuousAt (fun y => t y ^ p) x := fun p x hx =>
    (hasFDerivAt_weight t p hx).continuousAt
  have cdu : ∀ x ∈ W, 0 < t x → ∀ z, ContinuousAt (fun y => fderiv ℝ u y z) x := fun x hx hx' z =>
    ((hu x hx hx').fderiv_right (m := 1) le_rfl).continuousAt.clm_apply continuousAt_const
  have hDj : ∀ x ∈ S, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x (v j)‖ ^ 2 ≤ D x := fun x hx =>
    mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun i => ‖fderiv ℝ u x (v i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _)))
      (Real.rpow_pos_of_pos hx _).le
  have iDj : IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x (v j)‖ ^ 2) (K₂ ∩ S) μ := by
    refine Integrable.mono' iD
      ((continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx.2).mul
      ((cdu x (hrW hx.1) hx.2 _).norm.pow 2)).aestronglyMeasurable (hm hK₂))
      ((ae_restrict_mem (hm hK₂)).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _))]
    exact hDj x hx.2
  -- Bounds on `K₂` for the coefficients.
  obtain ⟨B, hB⟩ := hK₂.exists_bound_of_continuousOn t.continuous.continuousOn
  choose L hL using fun i => hK₂.exists_bound_of_continuousOn
    (((h.contDiff_symbol i).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := v j))).continuousOn
  set Λ := ∑ i, |L i|
  set c₁ := C₀ ^ 2 * |B| ^ (2 * ε) + Λ ^ 2 * Fintype.card ι
  set Gb : E → ℝ := (K₂ ∩ S).indicator fun x => 2 * c₁ * (N x + D x)
  have hGb : Integrable Gb μ := IntegrableOn.integrable_indicator
    (f := fun x => 2 * c₁ * (N x + D x)) ((iN₂.add iD).const_mul (2 * c₁)) (hm hK₂)
  have hGb0 : ∀ x, 0 ≤ Gb x := fun x => indicator_nonneg (fun y hy => by
    have := Real.rpow_pos_of_pos (show 0 < t y from hy.2) (-2 * lam - 1)
    have := Real.rpow_pos_of_pos (show 0 < t y from hy.2) (-2 * lam + 1)
    simp only [N, D]; positivity) x
  set Mb := C * ((∫ x, Gb x ∂μ) + ∫ x in K₂ ∩ S, t x ^ (-2 * lam + 1) * ‖fderiv ℝ u x (v j)‖ ^ 2 ∂μ)
  set hn : ℕ → ℝ := fun n => r / ((‖v j‖ + 1) * ((n : ℝ) + 1))
  have hn0 : ∀ n, 0 < hn n := fun n => by positivity
  set q : ℕ → E → F := fun n x => (hn n)⁻¹ • (u (x + hn n • v j) - u x)
  have hseg : ∀ n, ∀ x ∈ K', ∀ s ∈ Icc (0 : ℝ) 1, x + (s * hn n) • v j ∈ K₂ := by
    intro n x hx s hs
    refine Metric.mem_cthickening_of_dist_le _ x _ _ hx ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hs.1 (hn0 n).le)]
    calc s * hn n * ‖v j‖ ≤ 1 * hn n * ‖v j‖ := by gcongr; exact hs.2
      _ ≤ r := by
        simp only [hn, one_mul]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (v j), mul_nonneg (norm_nonneg (v j)) (n.cast_nonneg (α := ℝ))]
  have htv : ∀ (s : ℝ) x, t (x + s • v j) = t x := fun s x => by simp [h.tangential]
  have hKseg : ∀ n, ∀ x ∈ K' ∩ S, x ∈ W ∧ x + hn n • v j ∈ K₂ ∧ 0 < t (x + hn n • v j) :=
    fun n x hx => ⟨hK'W hx.1, by simpa using hseg n x hx.1 1 (right_mem_Icc.2 zero_le_one),
      (htv _ x).symm ▸ hx.2⟩
  have main : ∀ n, IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2) (K ∩ S) μ ∧
      ∫ x in K ∩ S, t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2 ∂μ ≤ Mb := by
    intro n
    set k := hn n
    have hk : k ≠ 0 := (hn0 n).ne'
    set g : E → F := fun x => -((k⁻¹ • (R (x + k • v j) - R x)) (u (x + k • v j)) +
      ∑ i, (k⁻¹ • (a i (x + k • v j) - a i x)) (fderiv ℝ u (x + k • v j) (v i)))
    have hq : ∀ x ∈ K', 0 < t x → ContDiffAt ℝ 2 (q n) x := fun x hx hx' => by
      obtain ⟨hxW, hx₂, hx₂'⟩ := hKseg n x ⟨hx, hx'⟩
      exact (((hu _ (hrW hx₂) hx₂').comp x (contDiffAt_id.add contDiffAt_const)).sub
        (hu x hxW hx')).const_smul _
    have hgc : ∀ x ∈ K', 0 < t x → ContinuousAt g x := fun x hx hx' => by
      obtain ⟨hxW, hx₂, hx₂'⟩ := hKseg n x ⟨hx, hx'⟩
      have hsub : ∀ {X : Type _} [NormedAddCommGroup X] {f : E → X},
          ContinuousAt f (x + k • v j) → ContinuousAt (fun y => f (y + k • v j)) x := fun hf =>
        ContinuousAt.comp (f := fun y : E => y + k • v j) hf
          (continuous_id.add continuous_const).continuousAt
      have hcu := hsub (hu _ (hrW hx₂) hx₂').continuousAt
      have hcd := fun i => hsub (cdu _ (hrW hx₂) hx₂' (v i))
      have hcR := ((hsub (hRd _ (hrW hx₂) hx₂').continuousAt).sub
        (hRd x hxW hx').continuousAt).const_smul k⁻¹
      have hca := fun i => ((hsub (h.contDiff_symbol i).continuous.continuousAt).sub
        (h.contDiff_symbol i).continuous.continuousAt).const_smul k⁻¹
      exact ((hcR.clm_apply hcu).add
        (tendsto_finsetSum _ fun i _ => (hca i).clm_apply (hcd i))).neg
    have hqeq : ∀ x ∈ K', 0 < t x → poleSystem t e v A a (q n) x + R x (q n x) = g x := by
      intro x hx hx'
      obtain ⟨hxW, hx₂, hx₂'⟩ := hKseg n x ⟨hx, hx'⟩
      set y := x + k • v j
      have h1 := eq_neg_of_add_eq_zero_left (heq y (hrW hx₂) hx₂')
      have h2 := eq_neg_of_add_eq_zero_left (heq x hxW hx')
      have hfd : fderiv ℝ (q n) x = k⁻¹ • (fderiv ℝ u y - fderiv ℝ u x) := by
        have hd₁ : HasFDerivAt (fun z => u (z + k • v j)) (fderiv ℝ u y) x := by
          simpa [Function.comp_def] using
            ((hu y (hrW hx₂) hx₂').differentiableAt two_ne_zero).hasFDerivAt.comp x
              ((hasFDerivAt_id x).add_const (k • v j))
        exact ((hd₁.sub ((hu x hxW hx').differentiableAt two_ne_zero).hasFDerivAt).const_smul
          k⁻¹).fderiv
      simp only [poleSystem, hfd, q, g, smul_apply, sub_apply, map_smul, map_sub] at h1 h2 ⊢
      simp only [show t y = t x from htv k x] at h1
      linear_combination (norm := (simp only [Finset.smul_sum, smul_sub, smul_add, smul_neg,
        Finset.sum_sub_distrib, smul_comm k⁻¹ (t x)⁻¹]; abel)) k⁻¹ • h1 - k⁻¹ • h2
    have hgb : ∀ x ∈ K' ∩ S,
        t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2 ≤ Gb (x + k • v j) := by
      intro x hx
      obtain ⟨hxW, hx₂, hx₂'⟩ := hKseg n x hx
      set y := x + k • v j
      have hty : t y = t x := htv k x
      have hxs : 0 < t x := hx.2
      have hR1 : ‖k⁻¹ • (R y - R x)‖ ≤ C₀ * t x ^ (ε - 1) := norm_slope_le hk
        (fun s hs => hRd _ (hrW (hseg n x hx.1 s hs)) ((htv _ x).symm ▸ hxs))
        (fun s hs => (hRb' _ (hrW (hseg n x hx.1 s hs)) ((htv _ x).symm ▸ hxs)).trans_eq
          (by rw [htv]))
      have ha1 : ∀ i, ‖k⁻¹ • (a i y - a i x)‖ ≤ |L i| := fun i => norm_slope_le hk
        (fun s _ => (h.contDiff_symbol i).differentiable one_ne_zero _)
        fun s hs => (hL i _ (hseg n x hx.1 s hs)).trans (le_abs_self _)
      have hb : ‖g x‖ ≤ C₀ * t x ^ (ε - 1) * ‖u y‖ + Λ * ∑ i, ‖fderiv ℝ u y (v i)‖ := by
        simp only [g, norm_neg]
        refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ hR1 _) ?_)
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => (ContinuousLinearMap.le_of_opNorm_le _ (ha1 i) _).trans
          (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun i => ‖fderiv ℝ u y (v i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
            (abs_nonneg _))
      have e1 : t x ^ (-2 * lam + 1) * (t x ^ (ε - 1)) ^ 2 =
          t x ^ (-2 * lam - 1) * t x ^ (2 * ε) := by
        rw [← Real.rpow_natCast (t x ^ (ε - 1)) 2, ← Real.rpow_mul hxs.le, ← Real.rpow_add hxs,
          ← Real.rpow_add hxs]
        ring_nf
      have e2 : t x ^ (2 * ε) ≤ |B| ^ (2 * ε) := Real.rpow_le_rpow hxs.le
        (hty ▸ ((le_abs_self _).trans (hB y hx₂)).trans (le_abs_self _)) (by linarith)
      have e3 : (∑ i, ‖fderiv ℝ u y (v i)‖) ^ 2 ≤
          (Fintype.card ι : ℝ) * (‖fderiv ℝ u y e‖ ^ 2 + ∑ i, ‖fderiv ℝ u y (v i)‖ ^ 2) := by
        refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
        simp only [Finset.card_univ]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (Nat.cast_nonneg _)
      have hwt := (Real.rpow_pos_of_pos hxs (-2 * lam + 1)).le
      have hwt' := (Real.rpow_pos_of_pos hxs (-2 * lam - 1)).le
      rw [show Gb y = 2 * c₁ * (N y + D y) from
        indicator_of_mem (show y ∈ K₂ ∩ S from ⟨hx₂, hx₂'⟩) _]
      simp only [N, D, hty]
      calc t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2
          ≤ t x ^ (-2 * lam + 1) * (2 * ((C₀ * t x ^ (ε - 1) * ‖u y‖) ^ 2 +
              (Λ * ∑ i, ‖fderiv ℝ u y (v i)‖) ^ 2)) := mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans add_sq_le) hwt
        _ = 2 * (C₀ ^ 2 * ‖u y‖ ^ 2 * (t x ^ (-2 * lam + 1) * (t x ^ (ε - 1)) ^ 2) +
              t x ^ (-2 * lam + 1) * Λ ^ 2 * (∑ i, ‖fderiv ℝ u y (v i)‖) ^ 2) := by ring
        _ ≤ 2 * (C₀ ^ 2 * |B| ^ (2 * ε) * (t x ^ (-2 * lam - 1) * ‖u y‖ ^ 2) +
              Λ ^ 2 * Fintype.card ι * (t x ^ (-2 * lam + 1) * (‖fderiv ℝ u y e‖ ^ 2 +
                ∑ i, ‖fderiv ℝ u y (v i)‖ ^ 2))) := by
            rw [e1]
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
            · nlinarith [mul_le_mul_of_nonneg_left e2
                (mul_nonneg (mul_nonneg (sq_nonneg C₀) (sq_nonneg ‖u y‖)) hwt')]
            · nlinarith [mul_le_mul_of_nonneg_left e3 (mul_nonneg hwt (sq_nonneg Λ))]
        _ ≤ _ := by
            have hX : 0 ≤ t x ^ (-2 * lam - 1) * ‖u y‖ ^ 2 := mul_nonneg hwt' (sq_nonneg _)
            have hY : 0 ≤ t x ^ (-2 * lam + 1) * (‖fderiv ℝ u y e‖ ^ 2 +
                ∑ i, ‖fderiv ℝ u y (v i)‖ ^ 2) := mul_nonneg hwt (by positivity)
            simp only [c₁]
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C₀) (Real.rpow_nonneg (abs_nonneg B)
              (2 * ε))) hY, mul_nonneg (mul_nonneg (sq_nonneg Λ) (Nat.cast_nonneg' (α := ℝ)
                (Fintype.card ι))) hX]
    have hGk : IntegrableOn (fun x => Gb (x + k • v j)) (K' ∩ S) μ :=
      (hGb.comp_add_right _).integrableOn
    have iQ : IntegrableOn (fun x => t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2) (K' ∩ S) μ := by
      refine Integrable.mono' hGk
        ((continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx.2).mul
        ((hgc x hx.1 hx.2).norm.pow 2)).aestronglyMeasurable (hm hK'))
        ((ae_restrict_mem (hm hK')).mono fun x hx => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _))]
      exact hgb x hx
    have hQ : ∫ x in K' ∩ S, t x ^ (-2 * lam + 1) * ‖g x‖ ^ 2 ∂μ ≤ ∫ x, Gb x ∂μ := by
      refine (setIntegral_mono_on iQ hGk (hm hK') hgb).trans
        ((setIntegral_le_integral (hGb.comp_add_right (k • v j))
          (ae_of_all _ fun x => hGb0 _)).trans_eq ?_)
      exact integral_add_right_eq_self Gb _
    have iNq : IntegrableOn (fun x => t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2) (K' ∩ S) μ := by
      have hNi := (iN₂.integrable_indicator (hm hK₂)).comp_add_right (k • v j)
      refine Integrable.mono' ((hNi.integrableOn.add (iN K' hK' hK'W)).const_mul (2 * k⁻¹ ^ 2))
        ((continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx.2).mul
          ((hq x hx.1 hx.2).continuousAt.norm.pow 2)).aestronglyMeasurable (hm hK'))
        ((ae_restrict_mem (hm hK')).mono fun x hx => ?_)
      obtain ⟨-, hx₂, hx₂'⟩ := hKseg n x hx
      have hwt := (Real.rpow_pos_of_pos (show 0 < t x from hx.2) (-2 * lam - 1)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _)), Pi.add_apply,
        indicator_of_mem (show x + k • v j ∈ K₂ ∩ S from ⟨hx₂, hx₂'⟩)]
      simp only [N, htv, q, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc t x ^ (-2 * lam - 1) * (k⁻¹ ^ 2 * ‖u (x + k • v j) - u x‖ ^ 2)
          ≤ t x ^ (-2 * lam - 1) *
              (k⁻¹ ^ 2 * (2 * (‖u (x + k • v j)‖ ^ 2 + ‖u x‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le)
              (sq_nonneg _)) hwt
        _ = _ := by ring
    obtain ⟨-, hb⟩ := hest (q n) g hq hgc hqeq iNq iQ
    refine ⟨iNq.mono_set (inter_subset_inter_left S hKK'), hb.trans ?_⟩
    refine mul_le_mul_of_nonneg_left (add_le_add hQ ?_) hC
    exact (integral_weight_slope_sq_le t (h.tangential j) hK'.measurableSet hK₂.measurableSet hk
      (hseg n) (fun x hx hx' => (hu x (hrW hx) hx').of_le one_le_two) _ iDj).2
  -- Fatou's lemma along the steps `hn`.
  have hKS := hm hK
  have hlim : ∀ x ∈ K ∩ S, Tendsto (fun n => t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2) atTop
      (𝓝 (t x ^ (-2 * lam - 1) * ‖fderiv ℝ u x (v j)‖ ^ 2)) := fun x hx => by
    have hd : HasDerivAt (fun s : ℝ => u (x + s • v j)) (fderiv ℝ u x (v j)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • v j) (v j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v j)).const_add x
      exact ((hu x (hKW hx.1) hx.2).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
        0 h1 (by simp)
    have h0 : Tendsto hn atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hn0 n).ne'⟩
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / (‖v j‖ + 1))
      simpa [hn, div_mul_eq_div_div, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    have := ((hasDerivAt_iff_tendsto_slope_zero.1 hd).comp h0).norm.pow 2
    simpa [q] using this.const_mul (t x ^ (-2 * lam - 1))
  have hnn : ∀ x ∈ K ∩ S, ∀ z : F, 0 ≤ t x ^ (-2 * lam - 1) * ‖z‖ ^ 2 := fun x hx z =>
    mul_nonneg (Real.rpow_pos_of_pos hx.2 _).le (sq_nonneg _)
  refine ⟨(continuousOn_of_forall_continuousAt fun x hx => (cw _ x hx.2).mul
    ((cdu x (hKW hx.1) hx.2 _).norm.pow 2)).aestronglyMeasurable hKS, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hKS).mono fun x hx => hnn x hx _)]
  calc ∫⁻ x in K ∩ S, ENNReal.ofReal (t x ^ (-2 * lam - 1) * ‖fderiv ℝ u x (v j)‖ ^ 2) ∂μ
      = ∫⁻ x in K ∩ S, liminf (fun n => ENNReal.ofReal
          (t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2)) atTop ∂μ :=
        setLIntegral_congr_fun hKS fun x hx =>
          ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x hx)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x in K ∩ S, ENNReal.ofReal
          (t x ^ (-2 * lam - 1) * ‖q n x‖ ^ 2) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (main n).1.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal Mb := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (main n).1
          ((ae_restrict_mem hKS).mono fun x hx => hnn x hx _)]
        exact ENNReal.ofReal_le_ofReal (main n).2
    _ < ⊤ := ENNReal.ofReal_lt_top

end PoleData

end NahmPole
