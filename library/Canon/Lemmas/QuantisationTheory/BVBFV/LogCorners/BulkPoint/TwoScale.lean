/-
Integrals over two scales with a given product and a point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Scale
import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Integrals over two scales with a given product

Let a function of parameters, two scales and a point be locally smooth up to logarithms of the
scales, given functions of the parameters and logarithms of coordinates, and of compact support in
the scales and the point.  Its integral over the point and the pairs of scales whose product is a
given scale of the parameters, with the measure `da / a`, is then smooth up to the given functions.

## Main definitions

* `QuantisationTheory.BVBFV.scalePairLogs`: the functions on parameters and pairs of scales.

## Main results

* `QuantisationTheory.BVBFV.exists_isLogSmoothOn_scalePairIntegral`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {κ : Type*} [Fintype κ]
  {ℓ : κ → X → ℝ} {m : ℕ} {s₀ : Set X} {S D : Set (EuclideanSpace ℝ (Fin m))}
  {F : (X × ℝ × ℝ) × EuclideanSpace ℝ (Fin m) → W}

/-- The given functions of the parameters and the logarithms of two scales. -/
def scalePairLogs (ℓ : κ → X → ℝ) : κ ⊕ Bool → X × ℝ × ℝ → ℝ :=
  Sum.elim (fun a z => ℓ a z.1) fun i z => bif i then Real.log z.2.1 else Real.log z.2.2

/-- Parameters with two positive scales. -/
def scalePairPositive (s₀ : Set X) : Set (X × ℝ × ℝ) :=
  {z | z.1 ∈ s₀ ∧ 0 < z.2.1 ∧ 0 < z.2.2}

/-- **Integrals over two scales with a given product.** -/
theorem exists_isLogSmoothOn_scalePairIntegral (hD : MeasurableSet D) (hS : IsCompact S)
    {t : X → ℝ} (ht : ContDiff ℝ ∞ t) {M : κ} (hM : ∀ x ∈ s₀, ℓ M x = Real.log (t x))
    (htpos : ∀ x ∈ s₀, 0 < t x) {x₀ : X} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hvan : ∀ᶠ x in 𝓝 x₀, x ∈ s₀ → ∀ a b, 0 < a → 0 < b → ∀ y ∈ D,
      A < a ∨ B < b ∨ y ∉ S → F ((x, a, b), y) = 0)
    (hloc : ∀ a ∈ Icc 0 A, ∀ b ∈ Icc 0 B, ∀ y ∈ S ∩ closure D, ∃ O, IsOpen O ∧
      ((x₀, a, b), y) ∈ O ∧ IsLogSmoothOn (coordinateLogs (scalePairLogs ℓ) m) O
        (O ∩ scalePairPositive s₀ ×ˢ D) F) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧
      (∀ x ∈ V ∩ s₀, IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        p.1⁻¹ • F ((x, p.1, t x / p.1), p.2)) (Ioi 0 ×ˢ D)) ∧
      IsLogSmoothOn ℓ V (V ∩ s₀) fun x => ∫ p in Ioi (0 : ℝ) ×ˢ D,
        p.1⁻¹ • F ((x, p.1, t x / p.1), p.2) := by
  obtain ⟨V₀, hV₀, hV₀o, hx₀V₀⟩ := eventually_nhds_iff.1 hvan
  have hC : IsCompact (({x₀} : Set X) ×ˢ (Icc (0 : ℝ) A ×ˢ Icc (0 : ℝ) B)) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨V', S', J, p, k, G, hV', hCV', hS', hG, hGS, he⟩ :=
    exists_global_logExpansion (F := F) (ℓ := scalePairLogs ℓ) (s₀ := scalePairPositive s₀)
      (D := D) hC hS
      (eventually_nhdsSet_iff_forall.2 fun z hz => by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((mem_singleton_iff.1 hz.1).symm ▸ hV₀o.mem_nhds hx₀V₀)] with w hw hws y hy hyS
        exact hV₀ _ hw hws.1 w.2.1 w.2.2 hws.2.1 hws.2.2 y hy (Or.inr (Or.inr hyS)))
      fun z hz => by
        obtain ⟨x, a, b⟩ := z
        obtain rfl : x = x₀ := hz.1
        exact hloc a hz.2.1 b hz.2.2
  obtain ⟨V₁, Q, hV₁, hQ, hxV₁, hsqQ, hVQ⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) hV' hCV'
  obtain ⟨ε, hε, hεQ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hQ hsqQ
  -- cut-offs equal to one on the square
  let φA : ContDiffBump (A / 2) := ⟨A / 2, A / 2 + ε, half_pos hA, lt_add_of_pos_right _ hε⟩
  let φB : ContDiffBump (B / 2) := ⟨B / 2, B / 2 + ε, half_pos hB, lt_add_of_pos_right _ hε⟩
  have hone : ∀ {c : ℝ} (hc : 0 < c) {a : ℝ}, 0 ≤ a → a ≤ c →
      (⟨c / 2, c / 2 + ε, half_pos hc, lt_add_of_pos_right _ hε⟩ : ContDiffBump (c / 2)) a = 1 :=
    fun {c} hc {a} h1 h2 => ContDiffBump.one_of_mem_closedBall _ (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by simp only; linarith, by simp only; linarith⟩)
  have hzero : ∀ {c : ℝ} (hc : 0 < c) {a : ℝ}, c + ε ≤ |a| →
      (⟨c / 2, c / 2 + ε, half_pos hc, lt_add_of_pos_right _ hε⟩ : ContDiffBump (c / 2)) a = 0 :=
    fun {c} hc {a} h => ContDiffBump.zero_of_le_dist _ (by
      rw [Real.dist_eq]
      have := abs_sub_abs_le_abs_sub a (c / 2)
      rw [abs_of_pos (half_pos hc)] at this
      simp only
      linarith)
  have hcut : ∀ x ∈ (V₁ ∩ V₀) ∩ s₀, ∀ a, 0 < a → ∀ b, 0 < b → ∀ y ∈ D, F ((x, a, b), y) =
      (φA a * φB b) • ∑ j, ((∏ i, scalePairLogs ℓ i (x, a, b) ^ p j i) *
        ∏ i, Real.log (y i) ^ k j i) • G j ((x, a, b), y) := by
    intro x hx a ha b hb y hy
    by_cases h : a ≤ A ∧ b ≤ B
    · rw [hone hA ha.le h.1, hone hB hb.le h.2, one_mul, one_smul]
      exact he _ ⟨hVQ ⟨hx.1.1, hsqQ ⟨⟨ha.le, h.1⟩, hb.le, h.2⟩⟩, hx.2, ha, hb⟩ y hy
    · have h0 : F ((x, a, b), y) = 0 := hV₀ _ hx.1.2 hx.2 a b ha hb y hy (by
        rw [not_and_or, not_le, not_le] at h
        exact h.elim Or.inl fun h => Or.inr (Or.inl h))
      by_cases hq : a ≤ A + ε ∧ b ≤ B + ε
      · have hmem : (a, b) ∈ Q := hεQ (Metric.mem_cthickening_of_dist_le _ (min a A, min b B) _ _
          ⟨⟨le_min ha.le hA.le, min_le_right _ _⟩, le_min hb.le hB.le, min_le_right _ _⟩ (by
            rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
            rcases min_choice a A with e | e <;> rcases min_choice b B with e' | e' <;>
              simp only [e, e'] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
              linarith [min_le_right a A, min_le_right b B, min_le_left a A, min_le_left b B]))
        rw [← he _ ⟨hVQ ⟨hx.1.1, hmem⟩, hx.2, ha, hb⟩ y hy, h0, smul_zero]
      · rw [not_and_or, not_le, not_le] at hq
        have : φA a * φB b = 0 := by
          rcases hq with hq | hq
          · rw [hzero hA (hq.le.trans (le_abs_self a)), zero_mul]
          · rw [hzero hB (hq.le.trans (le_abs_self b)), mul_zero]
        rw [h0, this, zero_smul]
  -- integrate the point out
  let w : Fin J → EuclideanSpace ℝ (Fin m) → ℝ := fun j =>
    (D ∩ S').indicator fun y => ∏ i, Real.log (y i) ^ k j i
  have hw : ∀ j, Integrable (w j) := fun j =>
    (integrable_indicator_iff (hD.inter hS'.measurableSet)).2
      ((integrableOn_prod_log_pow (k j) hS').mono_set inter_subset_right)
  have hw0 : ∀ j, ∀ y ∉ S', w j y = 0 := fun j y hy => indicator_of_notMem (fun h => hy h.2) _
  let g : Fin J → X × ℝ × ℝ → W := fun j z => ∫ y, w j y • G j (z, y)
  let f : Fin J → X × ℝ × ℝ → W := fun j z => (φA z.2.1 * φB z.2.2) • g j z
  have hf : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    ((φA.contDiff.comp contDiff_snd.fst).mul (φB.contDiff.comp contDiff_snd.snd)).smul
      (contDiff_integral_weight_smul (hw j) hS' (hw0 j) (hG j))
  set R : ℝ := A + B + ε with hRdef
  have hR0 : 0 < R := by positivity
  have hφ0 : ∀ a b : ℝ, R < |a| ∨ R < |b| → φA a * φB b = 0 := by
    rintro a b (h | h)
    · rw [hzero hA (by linarith), zero_mul]
    · rw [hzero hB (by linarith), mul_zero]
  have hsup : ∀ j, VanishesOffSquare R (f j) := fun j z a b h => by simp [f, hφ0 a b h]
  -- the integrand
  let h : Fin J → X → ℝ → ℝ := fun j x => (Ioi 0).indicator fun a =>
    Real.log a ^ p j (Sum.inr true) * Real.log (t x / a) ^ p j (Sum.inr false) / a *
      (φA a * φB (t x / a))
  have hind : ∀ x ∈ (V₁ ∩ V₀) ∩ s₀, (Ioi (0 : ℝ) ×ˢ D).indicator
      (fun q => q.1⁻¹ • F ((x, q.1, t x / q.1), q.2)) = fun q => ∑ j,
        (∏ i, ℓ i x ^ p j (Sum.inl i)) •
          (h j x q.1 * w j q.2) • G j ((x, q.1, t x / q.1), q.2) := by
    intro x hx
    funext ⟨a, y⟩
    by_cases hq : (a, y) ∈ Ioi (0 : ℝ) ×ˢ D
    · obtain ⟨ha, hy⟩ := hq
      rw [indicator_of_mem (show (a, y) ∈ Ioi (0 : ℝ) ×ˢ D from ⟨ha, hy⟩),
        hcut x hx a ha _ (div_pos (htpos x hx.2) ha) y hy, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hyS : y ∈ S'
      · simp only [h, w, indicator_of_mem ha, indicator_of_mem (show y ∈ D ∩ S' from ⟨hy, hyS⟩),
          smul_smul, Fintype.prod_sum_type, Fintype.prod_bool, scalePairLogs, Sum.elim_inl,
          Sum.elim_inr, cond_true, cond_false]
        congr 1
        field_simp
      · simp [hGS j _ y hyS]
    · rw [indicator_of_notMem hq]
      rcases not_and_or.1 hq with ha | hy
      · simp [h, indicator_of_notMem ha]
      · simp [w, hy]
  have hcont : ∀ j x, x ∈ s₀ → Integrable fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
      (h j x q.1 * w j q.2) • G j ((x, q.1, t x / q.1), q.2) := by
    intro j x hx
    have hc : 0 < t x / R := div_pos (htpos x hx) hR0
    let a' : ℝ → ℝ := fun a => max a (t x / R)
    have ha' : ∀ a, a' a ≠ 0 := fun a => (hc.trans_le (le_max_right _ _)).ne'
    have hsupp : ∀ a ∉ Icc (t x / R) R, h j x a = 0 := by
      intro a ha
      by_cases ha0 : 0 < a
      · simp only [h, indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha0)]
        rw [hφ0 a (t x / a), mul_zero]
        rw [mem_Icc, not_and_or, not_le, not_le] at ha
        rcases ha with ha | ha
        · right
          rw [abs_of_pos (div_pos (htpos x hx) ha0), lt_div_iff₀ ha0, mul_comm]
          exact (lt_div_iff₀ hR0).1 ha
        · exact Or.inl (ha.trans_le (le_abs_self a))
      · exact indicator_of_notMem ha0 _
    have hhint : Integrable (h j x) := by
      refine (integrable_indicator_iff measurableSet_Icc).2
        (ContinuousOn.integrableOn_compact isCompact_Icc ?_) |>.congr (ae_of_all _ fun a => ?_)
        (f := (Icc (t x / R) R).indicator fun a => Real.log (a' a) ^ p j (Sum.inr true) *
          Real.log (t x / a' a) ^ p j (Sum.inr false) / a' a * (φA (a' a) * φB (t x / a' a)))
      · have hca : Continuous a' := continuous_id.max continuous_const
        have hdiv : Continuous fun a => t x / a' a := continuous_const.div hca ha'
        exact (((((hca.log ha').pow _).mul ((hdiv.log fun a =>
          div_ne_zero (htpos x hx).ne' (ha' a)).pow _)).div hca ha').mul
            ((φA.continuous.comp hca).mul (φB.continuous.comp hdiv))).continuousOn
      · by_cases ha : a ∈ Icc (t x / R) R
        · simp [h, indicator_of_mem ha, indicator_of_mem (show a ∈ Ioi (0 : ℝ) from
            hc.trans_le ha.1), a', max_eq_left ha.1]
        · rw [indicator_of_notMem ha, hsupp a ha]
    have hG' : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        G j ((x, a' q.1, t x / a' q.1), q.2) :=
      (hG j).continuous.comp (((continuous_const.prodMk
        ((continuous_fst.max continuous_const).prodMk
          (continuous_const.div (continuous_fst.max continuous_const) fun q => ha' q.1))).prodMk
            continuous_snd))
    refine (integrable_weight_smul (hhint.mul_prod (hw j))
      ((isCompact_Icc (a := t x / R) (b := R)).prod hS')
      (fun q hq => ?_) hG').congr (ae_of_all _ fun q => ?_)
    · rcases not_and_or.1 hq with hq | hq
      · rw [hsupp _ hq, zero_mul]
      · rw [hw0 j _ hq, mul_zero]
    · by_cases hq : q.1 ∈ Icc (t x / R) R
      · simp [a', max_eq_left hq.1]
      · simp [hsupp _ hq]
  refine ⟨V₁ ∩ V₀, hV₁.inter hV₀o, ⟨hxV₁ rfl, hx₀V₀⟩, fun x hx => ?_, ?_⟩
  · refine (integrable_indicator_iff (measurableSet_Ioi.prod hD)).1 ?_
    rw [hind x hx]
    exact integrable_finsetSum _ fun j _ => (hcont j x hx.2).smul _
  -- the expansion in the scale
  choose φ hφ hφe using fun j =>
    hasLogExpansion_integral_Ioi (p j (Sum.inr true)) (p j (Sum.inr false)) (hf j) (hsup j)
  refine (IsLogSmoothOn.finsetSum Finset.univ fun j _ =>
    (IsLogSmoothOn.finsetProd Finset.univ fun i _ =>
      (isLogSmoothOn_apply (ℓ := ℓ) i).pow (p j (Sum.inl i))).smul
        (IsLogSmoothOn.finsetSum
          (Finset.range (p j (Sum.inr true) + p j (Sum.inr false) + 2)) fun i _ =>
            ((isLogSmoothOn_apply (ℓ := ℓ) M).pow i).smul (isLogSmoothOn_of_contDiffOn
              ((hφ j i).comp (contDiff_id.prodMk ht)).contDiffOn))).congr fun x hx => ?_
  rw [← integral_indicator (measurableSet_Ioi.prod hD), hind x hx]
  dsimp only
  rw [integral_finsetSum]
  swap
  · exact fun j _ => (hcont j x hx.2).smul _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul]
  congr 1
  simp only [Function.comp_apply, id, hM x hx.2]
  rw [← hφe j x (t x) (htpos x hx.2), Measure.volume_eq_prod, integral_prod _ (hcont j x hx.2)]
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  by_cases ha : a ∈ Ioi (0 : ℝ)
  · simp only [h, f, g, indicator_of_mem ha, mul_smul, integral_smul]
  · simp [h, indicator_of_notMem ha]

end QuantisationTheory.BVBFV

end
