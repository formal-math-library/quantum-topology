/-
Integrals against powers of logarithms of coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.LogPower
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Weighted
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeLogarithms
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals against powers of logarithms of coordinates

Let a function of parameters and of a point of a Euclidean space be locally smooth up to given
functions of the parameters and the logarithms of the coordinates of the point, and supported in a
compact set of points.  Then near a compact set of parameters it is so globally, with coefficients
of compact support in the point, and its integral over the point is smooth up to the given
functions, since powers of logarithms are locally integrable.

## Main definitions

* `QuantisationTheory.BVBFV.coordinateLogs`: the functions on parameters and points.

## Main results

* `QuantisationTheory.BVBFV.exists_global_logExpansion`: the global expansion.
* `QuantisationTheory.BVBFV.exists_isLogSmoothOn_setIntegral`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Monomial

variable {m : ℕ}

/-- Powers of the logarithm are integrable on intervals about zero. -/
theorem integrableOn_log_pow_Icc (j : ℕ) (R : ℝ) :
    IntegrableOn (fun t => Real.log t ^ j) (Icc (-R) R) := by
  have h1 := integrableOn_log_pow_Ioc j R
  have h2 : IntegrableOn (fun t => Real.log t ^ j) (Ico (-R) 0) := by
    have e := ((integrable_indicator_iff measurableSet_Ioc).2 h1).comp_neg
    refine (integrable_indicator_iff measurableSet_Ico).1 (e.congr (ae_of_all _ fun t => ?_))
    simp only [indicator_apply, mem_Ioc, mem_Ico, Real.log_neg_eq_log]
    exact if_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ rfl rfl
  have h0 : IntegrableOn (fun t => Real.log t ^ j) {(0 : ℝ)} :=
    integrableOn_singleton (by simp) (by simp)
  refine ((h2.union h0).union h1).mono_set fun t ht => ?_
  rcases lt_trichotomy t 0 with h | h | h
  exacts [Or.inl (Or.inl ⟨ht.1, h⟩), Or.inl (Or.inr h), Or.inr ⟨h, ht.2⟩]

/-- Products of powers of logarithms of the coordinates are integrable on compact sets. -/
theorem integrableOn_prod_log_pow (k : Fin m → ℕ) {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : IsCompact C) : IntegrableOn (fun y => ∏ i, Real.log (y i) ^ k i) C := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hpi := Integrable.fintype_prod (μ := fun _ : Fin m => volume) fun i =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_log_pow_Icc (k i) R)
  have h := (PiLp.volume_preserving_ofLp (Fin m)).integrable_comp_of_integrable hpi
  refine (h.integrableOn (s := C)).congr_fun (fun y hy => ?_) hC.measurableSet
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : |y i| ≤ R := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans
      (mem_closedBall_zero_iff.1 (hR hy))
  exact indicator_of_mem (show y i ∈ Icc (-R) R from abs_le.1 hi) _

end Monomial

variable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : Type*} [Fintype κ] {ℓ : κ → X → ℝ} {m : ℕ}
  {s₀ : Set X} {C : Set X} {S D : Set (EuclideanSpace ℝ (Fin m))}
  {F : X × EuclideanSpace ℝ (Fin m) → W}

/-- The given functions of the parameters and the logarithms of the coordinates of the point. -/
def coordinateLogs (ℓ : κ → X → ℝ) (m : ℕ) :
    κ ⊕ Fin m → X × EuclideanSpace ℝ (Fin m) → ℝ :=
  Sum.elim (fun a z => ℓ a z.1) fun i z => Real.log (z.2 i)

/-- **Global expansion**: near a compact set of parameters the coefficients are smooth everywhere
and of compact support in the point. -/
theorem exists_global_logExpansion (hC : IsCompact C) (hS : IsCompact S)
    (hvan : ∀ᶠ x in 𝓝ˢ C, x ∈ s₀ → ∀ y ∈ D, y ∉ S → F (x, y) = 0)
    (hloc : ∀ x ∈ C, ∀ y ∈ S ∩ closure D, ∃ O, IsOpen O ∧ (x, y) ∈ O ∧
      IsLogSmoothOn (coordinateLogs ℓ m) O (O ∩ s₀ ×ˢ D) F) :
    ∃ (V : Set X) (S' : Set (EuclideanSpace ℝ (Fin m))) (J : ℕ) (p : Fin J → κ → ℕ)
      (k : Fin J → Fin m → ℕ) (G : Fin J → X × EuclideanSpace ℝ (Fin m) → W),
      IsOpen V ∧ C ⊆ V ∧ IsCompact S' ∧ (∀ j, ContDiff ℝ ∞ (G j)) ∧
        (∀ j x y, y ∉ S' → G j (x, y) = 0) ∧ ∀ x ∈ V ∩ s₀, ∀ y ∈ D,
          F (x, y) = ∑ j, ((∏ a, ℓ a x ^ p j a) * ∏ i, Real.log (y i) ^ k j i) • G j (x, y) := by
  classical
  have : ProperSpace X := FiniteDimensional.proper_real X
  have : ProperSpace (X × EuclideanSpace ℝ (Fin m)) := inferInstance
  -- a smooth bump in each of the open sets
  have hK : IsCompact (C ×ˢ (S ∩ closure D)) := hC.prod (hS.inter_right isClosed_closure)
  choose O hO hzO hF using fun z : ↥(C ×ˢ (S ∩ closure D)) => hloc z.1.1 z.2.1 z.1.2 z.2.2
  have hbump : ∀ z : ↥(C ×ˢ (S ∩ closure D)), ∃ φ : X × EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O z ∧ φ z.1 = 1 := fun z => by
    obtain ⟨φ, h1, h2, h3, -, h4⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((hO z).mem_nhds (hzO z))
    exact ⟨φ, h3, h2, h1, h4⟩
  choose φ hφ hφc hφO hφ1 using hbump
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z => {w | 1 / 2 < φ z w})
    (fun z => isOpen_lt continuous_const (hφ z).continuous)
    fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, by simp [hφ1]; norm_num⟩
  let e := t.equivFin
  -- a partition of unity on a neighbourhood of the compact set
  let ψ : Fin t.card → X × EuclideanSpace ℝ (Fin m) → ℝ := fun i w =>
    Real.smoothTransition (2 * φ (e.symm i).1 w)
  let ν : Fin t.card → X × EuclideanSpace ℝ (Fin m) → ℝ := fun i w =>
    ψ i w * ∏ j ∈ Finset.univ with j < i, (1 - ψ j w)
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hφ _))
  have hν : ∀ i, ContDiff ℝ ∞ (ν i) := fun i =>
    (hψ i).mul (contDiff_prod fun j _ => contDiff_const.sub (hψ j))
  have hνsupp : ∀ i w, w ∉ tsupport (φ (e.symm i).1) → ν i w = 0 := fun i w hw => by
    simp [ν, ψ, image_eq_zero_of_notMem_tsupport hw]
  have hsum : ∀ z ∈ t, ∀ w, 1 / 2 < φ z w → ∑ i, ν i w = 1 := fun z hz w hw => by
    have h0 := Finset.prod_one_sub_ordered Finset.univ fun i => ψ i w
    rw [Finset.prod_eq_zero (Finset.mem_univ (e ⟨z, hz⟩)) (by
      rw [sub_eq_zero, eq_comm]
      exact Real.smoothTransition.one_of_one_le (by simp; linarith))] at h0
    exact eq_of_sub_eq_zero h0.symm |>.symm
  -- the coefficients
  choose J p G hG hFG using hF
  let σ := Σ i : Fin t.card, Fin (J (e.symm i).1)
  let f := (Fintype.equivFin σ).symm
  obtain ⟨V, T, hV, -, hCV, hST, hVT⟩ := generalized_tube_lemma hC
    (hS.inter_right (isClosed_closure (s := D)))
    (isOpen_biUnion fun z (_ : z ∈ t) => isOpen_lt continuous_const (hφ z).continuous) ht
  obtain ⟨V', hV', hCV', hV'van⟩ := eventually_nhdsSet_iff_exists.1 hvan
  refine ⟨V ∩ V', Prod.snd '' ⋃ z ∈ t, tsupport (φ z), Fintype.card σ,
    fun j a => p _ (f j).2 (Sum.inl a), fun j i => p _ (f j).2 (Sum.inr i),
    fun j w => ν (f j).1 w • G _ (f j).2 w, hV.inter hV', subset_inter hCV hCV',
    (t.finite_toSet.isCompact_biUnion fun z _ => hφc z).image continuous_snd, fun j => ?_,
    fun j x y hy => ?_, fun x hx y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ tsupport (φ (e.symm (f j).1).1)
    · exact (hν _).contDiffAt.smul ((hG _ _).contDiffAt ((hO _).mem_nhds (hφO _ hw)))
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with w' hw'
      simp [hνsupp _ w' hw']
  · simp only
    rw [hνsupp _ _ fun h => hy ⟨(x, y), mem_biUnion (e.symm (f j).1).2 h, rfl⟩, zero_smul]
  · have hν1 : ∑ i, ν i (x, y) • F (x, y) = F (x, y) := by
      rw [← Finset.sum_smul]
      by_cases hyS : y ∈ S
      · have hmem : (x, y) ∈ V ×ˢ T := ⟨hx.1.1, hST ⟨hyS, subset_closure hy⟩⟩
        obtain ⟨z, hz, hzw⟩ := mem_iUnion₂.1 (hVT hmem)
        rw [hsum z hz _ hzw, one_smul]
      · rw [hV'van x hx.1.2 hx.2 y hy hyS, smul_zero]
    rw [← hν1]
    symm
    rw [← (Fintype.equivFin σ).sum_comp]
    simp only [f, Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw : (x, y) ∈ tsupport (φ (e.symm i).1)
    · rw [hFG _ (x, y) ⟨hφO _ hw, hx.2, hy⟩, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Equiv.symm_apply_apply]
      simp [coordinateLogs, Fintype.prod_sum_type, smul_comm (ν i (x, y))]
    · simp [hνsupp i _ hw]

/-- **The integral over the point.** -/
theorem exists_isLogSmoothOn_setIntegral (hD : MeasurableSet D) (hC : IsCompact C)
    (hS : IsCompact S) (hvan : ∀ᶠ x in 𝓝ˢ C, x ∈ s₀ → ∀ y ∈ D, y ∉ S → F (x, y) = 0)
    (hloc : ∀ x ∈ C, ∀ y ∈ S ∩ closure D, ∃ O, IsOpen O ∧ (x, y) ∈ O ∧
      IsLogSmoothOn (coordinateLogs ℓ m) O (O ∩ s₀ ×ˢ D) F) :
    ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧
      (∀ x ∈ V ∩ s₀, IntegrableOn (fun y => F (x, y)) D) ∧
        IsLogSmoothOn ℓ V (V ∩ s₀) fun x => ∫ y in D, F (x, y) := by
  obtain ⟨V, S', J, p, k, G, hV, hCV, hS', hG, hGS, he⟩ :=
    exists_global_logExpansion hC hS hvan hloc
  let w : Fin J → EuclideanSpace ℝ (Fin m) → ℝ := fun j =>
    (D ∩ S').indicator fun y => ∏ i, Real.log (y i) ^ k j i
  have hw : ∀ j, Integrable (w j) := fun j =>
    (integrable_indicator_iff (hD.inter hS'.measurableSet)).2
      ((integrableOn_prod_log_pow (k j) hS').mono_set inter_subset_right)
  have hw0 : ∀ j, ∀ y ∉ S', w j y = 0 := fun j y hy => indicator_of_notMem (fun h => hy h.2) _
  have hind : ∀ x ∈ V ∩ s₀, D.indicator (fun y => F (x, y)) =
      fun y => ∑ j, (∏ a, ℓ a x ^ p j a) • w j y • G j (x, y) := fun x hx => funext fun y => by
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy, he x hx y hy]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hyS : y ∈ S'
      · simp [w, indicator_of_mem (show y ∈ D ∩ S' from ⟨hy, hyS⟩), smul_smul]
      · simp [hGS j x y hyS]
    · rw [indicator_of_notMem hy]
      simp [w, hy]
  have hint : ∀ x j, Integrable fun y => w j y • G j (x, y) := fun x j =>
    integrable_weight_smul (hw j) hS' (hw0 j) ((hG j).continuous.comp (by fun_prop))
  refine ⟨V, hV, hCV, fun x hx => ?_, J, p, fun j x => ∫ y, w j y • G j (x, y), fun j =>
    (contDiff_integral_weight_smul (hw j) hS' (hw0 j) (hG j)).contDiffOn, fun x hx => ?_⟩
  · refine (integrable_indicator_iff hD).1 ?_
    rw [hind x hx]
    exact integrable_finsetSum _ fun j _ => (hint x j).smul _
  · dsimp only
    rw [← integral_indicator hD, hind x hx,
      integral_finsetSum (f := fun j y => (∏ a, ℓ a x ^ p j a) • w j y • G j (x, y)) _
        fun j _ => (hint x j).smul _]
    exact Finset.sum_congr rfl fun j _ => integral_smul _ _

end QuantisationTheory.BVBFV

end
