/-
Integrals over the coordinates of the last point when forgetting it is a projection.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Forget
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.LastPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Weighted
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeLogarithms

/-!
# The fibre of forgetting the last point, first case

If the coordinates without the last point are those of the other points, the coordinates of the
last point are free: the integral over them of a form with compact support times powers of the
logarithms of the relative scales is smooth up to the logarithms of the scales that remain.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree.posCoords`: positive relative scales.
* `QuantisationTheory.BVBFV.ClusterTree.logScales`: their logarithms.
* `QuantisationTheory.BVBFV.ClusterTree.fillIntegrand`: the integrand over the fibre.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.isLogSmoothOn_fill_free`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ClusterTree

variable {n m r : ℕ} (T : ClusterTree n m)

/-- The coordinates with positive relative scales. -/
def posCoords : Set (Fin m → EuclideanSpace ℝ (Fin n)) := {q | ∀ S : T.Node, 0 < T.relScale q S}

theorem isOpen_posCoords : IsOpen T.posCoords := by
  rw [show T.posCoords = ⋂ S : T.Node, (fun q => T.relScale q S) ⁻¹' Ioi 0 from
    Set.ext fun q => by simp [posCoords]]
  exact isOpen_iInter_of_finite fun S => isOpen_Ioi.preimage (T.contDiff_relScale S).continuous

theorem convex_posCoords : Convex ℝ T.posCoords := fun q hq q' hq' a b ha hb hab S => by
  have h : T.relScale (a • q + b • q') S = a * T.relScale q S + b * T.relScale q' S := by
    simp [relScale]
  rw [h]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hq' S
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hq S)) (mul_nonneg hb (hq' S).le)

/-- The logarithms of the relative scales. -/
def logScales (S : T.Node) (q : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ := Real.log (T.relScale q S)

end ClusterTree

variable {n m r : ℕ} (T : ClusterTree n (m + 1))

namespace ClusterTree

/-- Products of powers of logarithms of relative scales times the contraction of a form pulled
back by `par`, as a function of the coordinates of the last point. -/
def fillIntegrand
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (η : (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ) (p : T.Node → ℕ)
    (Q : Fin m → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin r]→L[ℝ] ℝ :=
  (∏ S, T.logScales S (par (Q, a)) ^ p S) •
    lastSlot ((η (par (Q, a))).compContinuousLinearMap (fderiv ℝ par (Q, a)))

/-- The coordinates of the last point for which all relative scales are positive. -/
def fillSet
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (Q : Fin m → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {a | par (Q, a) ∈ T.posCoords}

variable (hT : T.IsForgettable)

/-- Forgetting a coordinate vector all of whose entries are one but one which is zero. -/
theorem exists_forget_slot_eq_zero {i : Fin (m + 1)} (S : T.Node) (hS : T.axisPoint S = i)
    (hi : i ≠ Fin.last m) :
    ∃ (U : (T.forget hT).Node) (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)),
      T.forgetCoords hT q ((T.forget hT).axisPoint U) ((T.forget hT).axisComp U) = 0 ∧
      ∀ k c, q k c = 0 → k = i ∧ c = T.axisComp S := by
  classical
  let q : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun k =>
    WithLp.toLp 2 fun c => if k = i ∧ c = T.axisComp S then 0 else 1
  have hq : ∀ k c, q k c = if k = i ∧ c = T.axisComp S then 0 else 1 := fun k c => rfl
  rcases T.exists_fibre S with h | ⟨U, hU, h⟩
  · exfalso
    have hne : T.axisPoint S ∈ S.1.erase (Fin.last m) :=
      Finset.mem_erase.2 ⟨hS ▸ hi, T.axisPoint_mem S⟩
    obtain ⟨l, hl, hlt⟩ := T.axisPoint_not_le S
    have hl' : l ∈ S.1.erase (Fin.last m) :=
      Finset.mem_erase.2 ⟨fun e => (hlt.trans_le (Fin.le_last _)).ne e, hl⟩
    exact hlt.ne (Finset.card_le_one.1 h.le _ hl' _ hne)
  refine ⟨⟨U, hU⟩, q, ?_, fun k c hk => by_contra fun hne => by simp [hq, hne] at hk⟩
  show (T.forget hT).relScale (T.forgetCoords hT q) ⟨U, hU⟩ = 0
  rw [T.relScale_forgetCoords hT]
  refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ S, h⟩) ?_
  simp [relScale, hq, hS]

variable {T}

/-- With a projection the nodes whose axes are not at the last point keep their slots. -/
theorem exists_node_eq_slot (h : ∀ q, T.forgetCoords hT q = fun i => q i.castSucc) (S : T.Node)
    (hS : T.axisPoint S ≠ Fin.last m) :
    ∃ U : (T.forget hT).Node, ((T.forget hT).axisPoint U).castSucc = T.axisPoint S ∧
      (T.forget hT).axisComp U = T.axisComp S := by
  obtain ⟨U, q, h0, hq⟩ := T.exists_forget_slot_eq_zero hT S rfl hS
  rw [h] at h0
  exact ⟨U, hq _ _ h0⟩

variable {hT}

open Classical in
/-- **The integral over the free coordinates of the last point.** -/
theorem isLogSmoothOn_fill_free (h : ∀ q, T.forgetCoords hT q = fun i => q i.castSucc)
    {η : (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) →
      (Fin (m + 1) → EuclideanSpace ℝ (Fin n)) [⋀^Fin (r + n)]→L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (p : T.Node → ℕ) :
    (∀ Q ∈ (T.forget hT).posCoords,
      IntegrableOn (T.fillIntegrand (appendLast m (EuclideanSpace ℝ (Fin n))) η p Q)
        (T.fillSet (appendLast m (EuclideanSpace ℝ (Fin n))) Q)) ∧
    IsLogSmoothOn (T.forget hT).logScales univ (T.forget hT).posCoords fun Q =>
      ∫ a in T.fillSet (appendLast m (EuclideanSpace ℝ (Fin n))) Q,
        T.fillIntegrand (appendLast m (EuclideanSpace ℝ (Fin n))) η p Q a := by
  set L := appendLast m (EuclideanSpace ℝ (Fin n))
  set g := fun z : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
    lastSlot ((η (L z)).compContinuousLinearMap L)
  have hg : ContDiff ℝ ∞ g :=
    (lastSlot (n := n) (r := r) (X := Fin m → EuclideanSpace ℝ (Fin n))).contDiff.comp
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp
        ((hη.comp L.contDiff).prodMk contDiff_const))
  obtain ⟨R, hR⟩ : ∃ R, ∀ q ∈ tsupport η, ‖q‖ ≤ R := hηc.isCompact.isBounded.exists_norm_le
  set P : Set (Fin n) := {c | ∃ S : T.Node, T.axisPoint S = Fin.last m ∧ T.axisComp S = c}
  set e : Fin n → ℕ := fun c => ∑ S ∈ Finset.univ.filter
    (fun S : T.Node => T.axisPoint S = Fin.last m ∧ T.axisComp S = c), p S
  set w := logWeight P e R
  choose U hU hUc using fun S : {S : T.Node // T.axisPoint S ≠ Fin.last m} =>
    exists_node_eq_slot hT h S.1 S.2
  set c₀ := fun Q : Fin m → EuclideanSpace ℝ (Fin n) =>
    ∏ S : {S : T.Node // T.axisPoint S ≠ Fin.last m}, (T.forget hT).logScales (U S) Q ^ p S.1
  have hfd : ∀ z, fderiv ℝ (⇑L) z = L := fun z => L.fderiv
  have hlast : ∀ z, L z (Fin.last m) = z.2 := fun z => by simp [L, appendLast_apply]
  have hold : ∀ z (S : {S : T.Node // T.axisPoint S ≠ Fin.last m}),
      T.relScale (L z) S.1 = (T.forget hT).relScale z.1 (U S) := fun z S => by
    simp only [relScale, ← hU S, ← hUc S]
    simp [L, appendLast_apply]
  have hset : ∀ Q ∈ (T.forget hT).posCoords, ∀ a, a ∈ T.fillSet L Q ↔ ∀ c ∈ P, 0 < a c := by
    intro Q hQ a
    constructor
    · rintro ha c ⟨S, hS, rfl⟩
      simpa [relScale, hS, hlast] using ha S
    · intro ha S
      by_cases hS : T.axisPoint S = Fin.last m
      · simpa [relScale, hS, hlast] using ha _ ⟨S, hS, rfl⟩
      · exact hold (Q, a) ⟨S, hS⟩ ▸ hQ (U ⟨S, hS⟩)
  have hg0 : ∀ Q a, ¬ (∀ c, |a c| ≤ R) → g (Q, a) = 0 := by
    intro Q a ha
    have : η (L (Q, a)) = 0 := image_eq_zero_of_notMem_tsupport fun hm => ha fun c => by
      have h1 := (norm_le_pi_norm (L (Q, a)) (Fin.last m)).trans (hR _ hm)
      rw [hlast] at h1
      exact ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le a c)).trans h1
    simp only [g, this]
    exact ContinuousAlternatingMap.ext fun v => by simp [lastSlot_apply]
  have key : ∀ Q ∈ (T.forget hT).posCoords, (T.fillSet L Q).indicator (T.fillIntegrand L η p Q) =
      fun a => c₀ Q • w a • g (Q, a) := by
    intro Q hQ
    funext a
    by_cases hbox : ∀ c, |a c| ≤ R
    swap
    · have h0 := hg0 Q a hbox
      simp only [h0, smul_zero]
      exact (Set.indicator_apply_eq_zero (s := T.fillSet L Q)).2 fun _ => by
        rw [fillIntegrand, hfd,
          show lastSlot ((η (L (Q, a))).compContinuousLinearMap L) = 0 from h0, smul_zero]
    by_cases ha : a ∈ T.fillSet L Q
    · rw [indicator_of_mem ha, fillIntegrand, hfd, smul_smul]
      congr 1
      have hP := (hset Q hQ a).1 ha
      have hw : w a = ∏ c, Real.log (a c) ^ e c := Finset.prod_congr rfl fun c _ => by
        by_cases hc : c ∈ P
        · rw [if_pos hc, indicator_of_mem (show a c ∈ Ioc 0 R from
            ⟨hP c hc, (abs_le.1 (hbox c)).2⟩)]
        · rw [if_neg hc, indicator_of_mem (show a c ∈ Icc (-R) R from abs_le.1 (hbox c)),
            show e c = 0 from Finset.sum_eq_zero fun S hS =>
              absurd ⟨S, (Finset.mem_filter.1 hS).2⟩ hc, pow_zero]
      rw [hw, ← Fintype.prod_subtype_mul_prod_subtype
        (fun S : T.Node => T.axisPoint S ≠ Fin.last m)]
      congr 1
      · exact Finset.prod_congr rfl fun S _ => by rw [logScales, logScales, hold]
      · simp only [e, ← Finset.prod_pow_eq_pow_sum]
        rw [← Finset.prod_subtype (Finset.univ.filter fun S : T.Node => T.axisPoint S = Fin.last m)
          (fun S => by simp) fun S => T.logScales S (L (Q, a)) ^ p S,
          ← Finset.prod_fiberwise _ fun S : T.Node => T.axisComp S]
        refine Finset.prod_congr rfl fun c _ => Finset.prod_congr ?_ fun S hS => ?_
        · ext S
          simp
        · simp only [Finset.mem_filter] at hS
          rw [logScales, relScale, hS.2.1, hlast, hS.2.2]
    · rw [indicator_of_notMem ha]
      obtain ⟨c, hc, hac⟩ : ∃ c ∈ P, ¬ 0 < a c := by
        by_contra hh
        push Not at hh
        exact ha ((hset Q hQ a).2 hh)
      have : w a = 0 := Finset.prod_eq_zero (Finset.mem_univ c) (by
        rw [if_pos hc]
        exact indicator_of_notMem (fun h' => hac h'.1) _)
      rw [this, zero_smul, smul_zero]
  have hmeas : ∀ Q, MeasurableSet (T.fillSet L Q) := fun Q =>
    (T.isOpen_posCoords.preimage (L.continuous.comp (Continuous.prodMk_right Q))).measurableSet
  have hK : ∀ a ∉ {a : EuclideanSpace ℝ (Fin n) | ∀ c, |a c| ≤ R}, w a = 0 :=
    fun a ha => logWeight_eq_zero P e R ha
  refine ⟨fun Q hQ => (integrable_indicator_iff (hmeas Q)).1 ?_, ?_⟩
  · rw [key Q hQ]
    exact (integrable_weight_smul (integrable_logWeight P e R) (isCompact_box R) hK
      (hg.continuous.comp (Continuous.prodMk_right Q))).smul (c₀ Q)
  · refine ((IsLogSmoothOn.finsetProd (s := univ) Finset.univ fun S _ =>
      (isLogSmoothOn_apply (U S)).pow (p S.1)).smul (isLogSmoothOn_of_contDiffOn
        (contDiff_integral_weight_smul (integrable_logWeight P e R) (isCompact_box R) hK
          hg).contDiffOn)).congr fun Q hQ => ?_
    rw [← integral_indicator (hmeas Q), key Q hQ, integral_smul]

end ClusterTree

end QuantisationTheory.BVBFV

end
