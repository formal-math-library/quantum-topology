/-
The twist of a tensor product of representations.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Drinfeld
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldAssoc
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RepPairMap
import Mathlib.RingTheory.Artinian.Module

/-!
# The twist of a tensor product

For three commuting representations let the `ξ_i(u)` of a fourth be the product of those of the
first, moved by `t`, and of the second, as in the Drinfeld tensor product.  The twist of the
fourth and the third is then the product of the twist of the first and the third at `s + t` and
that of the second and the third at `s`, and likewise on the other side with `s - t`.  The sets on
which this holds are given by the exceptional sets of the two pairs, which do not depend on `t`.

## Main results

* `QuantumGroup.GTL.RepPair.twistElt_tensor_left`
* `QuantumGroup.GTL.RepPair.twistElt_tensor_right`
-/

noncomputable section

open Filter Topology Finset Polynomial

namespace QuantumGroup.GTL

open Yangian

/-! ### The logarithm of a product of series -/

section Series

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The two forms of a shifted sequence agree. -/
theorem shiftedSeq_eq_shiftSeq (c : ℕ → M) (s : ℂ) : shiftedSeq c s = shiftSeq s c := by
  funext r
  rw [shiftedSeq, add_pow, map_sum, shiftSeq]
  refine sum_congr rfl fun k _ => ?_
  have e : (X : ℂ[X]) ^ k * Polynomial.C s ^ (r - k) * (r.choose k : ℂ[X]) =
      ((r.choose k : ℂ) * s ^ (r - k)) • X ^ k := by
    rw [smul_eq_C_mul, map_mul, map_natCast, map_pow]
    ring
  rw [e, map_smul, evalSeq_X_pow]

/-- **The logarithm of the series of a shifted product.** -/
theorem logCoeff_tensorXi {A : Type*} [CommRing A] [Algebra ℂ A] (ħ t : ℂ) (c z : ℕ → A) (p : ℕ) :
    logCoeff (unitSeries ħ (tensorXi ħ (shiftedSeq c t) z)) (p + 1) =
      shiftSeq t (fun q => logCoeff (unitSeries ħ c) (q + 1)) p +
        logCoeff (unitSeries ħ z) (p + 1) := by
  rw [show unitSeries ħ (tensorXi ħ (shiftedSeq c t) z) = fun m => ∑ x ∈ antidiagonal m,
      unitSeries ħ (shiftedSeq c t) x.1 * unitSeries ħ z x.2 from funext fun m => by
        rw [unitSeries_tensorXi, Nat.sum_antidiagonal_eq_sum_range_succ_mk],
    logCoeff_mul (unitSeries_zero _ _) (unitSeries_zero _ _),
    shiftedSeq_eq_shiftSeq, logCoeff_unitSeries_shiftSeq]

end Series

/-! ### Sums and images of pairings and steps -/

section Normed

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {t₁ t₂ t' : ℕ → R}
  {D r : ℝ} {y : ℂ}

/-- The pairing is additive in the first sequence. -/
theorem pairValue_add_left (hr : 0 ≤ r) (ht₁ : ∀ q, ‖t₁ q‖ ≤ D * r ^ q)
    (ht₂ : ∀ q, ‖t₂ q‖ ≤ D * r ^ q) (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (hy : 4 * r < ‖y‖) :
    pairValue (fun q => t₁ q + t₂ q) t' y = pairValue t₁ t' y + pairValue t₂ t' y :=
  (((hasSum_pairValue hr ht₁ ht' hy).add (hasSum_pairValue hr ht₂ ht' hy)).congr_fun fun x => by
    rw [add_mul, smul_add, smul_add]).tsum_eq

/-- The pairing is additive in the second sequence. -/
theorem pairValue_add_right (hr : 0 ≤ r) (ht₁ : ∀ q, ‖t₁ q‖ ≤ D * r ^ q)
    (ht₂ : ∀ q, ‖t₂ q‖ ≤ D * r ^ q) (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (hy : 4 * r < ‖y‖) :
    pairValue t' (fun q => t₁ q + t₂ q) y = pairValue t' t₁ y + pairValue t' t₂ y :=
  (((hasSum_pairValue hr ht' ht₁ hy).add (hasSum_pairValue hr ht' ht₂ hy)).congr_fun fun x => by
    rw [mul_add, smul_add, smul_add]).tsum_eq

variable {S : Type*} [NormedCommRing S] [NormedAlgebra ℂ S]

/-- A continuous algebra map commutes with the pairing. -/
theorem map_pairValue (φ : R →ₐ[ℂ] S) (hφ : Continuous φ) (hr : 0 ≤ r)
    (ht₁ : ∀ q, ‖t₁ q‖ ≤ D * r ^ q) (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (hy : 4 * r < ‖y‖) :
    φ (pairValue t₁ t' y) = pairValue (fun q => φ (t₁ q)) (fun q => φ (t' q)) y :=
  (((hasSum_pairValue hr ht₁ ht' hy).map φ hφ).congr_fun fun x => by
    simp only [Function.comp_apply, map_smul, map_mul]).tsum_eq.symm

variable {B L : ℂ → R} {a : R} {F : Finset ℂ}

/-- The image of a step under a continuous algebra map. -/
theorem IsStep.map (h : IsStep B L a F) (φ : R →ₐ[ℂ] S) (hφ : Continuous φ) :
    IsStep (fun z => φ (B z)) (fun z => φ (L z)) (φ a) F := by
  set Φ : R →L[ℂ] S := ⟨φ.toLinearMap, hφ⟩
  obtain ⟨r, C, hr⟩ := h.atInfty
  refine ⟨fun z => ?_, fun z hz => (Φ.analyticAt _).comp (h.analytic z hz),
    fun z hz => (h.isUnit z hz).map φ, r, ‖Φ‖ * C, fun z hz => ?_⟩
  · obtain ⟨N, hN⟩ := (h.meromorphic z).exists_hasPoleAtMost
    exact (hN.continuousLinearMap_apply Φ).meromorphicAt
  obtain ⟨h1, h2, h3, h4⟩ := hr z hz
  refine ⟨h1, (Φ.analyticAt _).comp h2, ?_, ?_⟩
  · let := NormedAlgebra.restrictScalars ℚ ℂ R
    let := NormedAlgebra.restrictScalars ℚ ℂ S
    simp only [h3, NormedSpace.map_exp φ hφ, map_neg]
  · rw [← map_smul, ← map_sub, mul_assoc]
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))

end Normed

/-! ### The twist -/

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [FiniteDimensional ℂ R] {T : Type*} [NormedCommRing T] [NormedAlgebra ℂ T] [CompleteSpace T]
  {π π₁ π₂ : RepPair C ħ R}

omit [CompleteSpace T] in
/-- A map of the Cartan subalgebra is continuous. -/
theorem RepPair.continuous_algHom (ι : π.cartan →ₐ[ℂ] T) : Continuous ι :=
  LinearMap.continuous_of_finiteDimensional ι.toLinearMap

omit [FiniteDimensional ℂ R] [CompleteSpace T] in
/-- The image of a logarithm is the logarithm of the image. -/
theorem RepPair.map_log (ι : π.cartan →ₐ[ℂ] T) (b : Bool) (i : I) (p : ℕ) :
    ι (π.log b i p) = logCoeff (unitSeries ħ fun r => ι (π.xi b i r)) (p + 1) := by
  rw [RepPair.log, map_logCoeff]
  simp only [map_unitSeries]

variable [Fintype I] {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}
  {P P₁ P₂ : Bool → I → Finset ℂ} {K K₁ K₂ : ℕ}

omit [CompleteSpace T] in
/-- The images of the logarithms and of their pairings, with every large enough bound. -/
theorem RepPair.exists_map_stepSum (ι : π.cartan →ₐ[ℂ] T)
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) :
    ∃ D₀ r₀ : ℝ, 0 ≤ D₀ ∧ 0 ≤ r₀ ∧ ∀ D r : ℝ, D₀ ≤ D → r₀ ≤ r →
      (∀ b i q, ‖ι (π.log b i q)‖ ≤ D * r ^ q) ∧
      ∀ w : ℂ, (∀ i j, ∀ n ∈ (c i j).coeff.support, 4 * r < ‖w + ((l : ℂ) + n) * ħ / 2‖) →
        ι (π.stepSum l c w) = ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ((c i j).coeff n : ℂ) •
          pairValue (fun q => ι (π.log true i q)) (fun q => ι (π.log false j q))
            (w + ((l : ℂ) + n) * ħ / 2) := by
  obtain ⟨r₀, D₀, hr₀, ht⟩ := RepPair.exists_log_bound h
  set Φ : π.cartan →L[ℂ] T := ⟨ι.toLinearMap, RepPair.continuous_algHom ι⟩
  refine ⟨‖Φ‖ * |D₀|, r₀, by positivity, hr₀.le, fun D r hD hr => ⟨fun b i q => ?_, fun w hw => ?_⟩⟩
  · refine (Φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((ht b i q).trans
      (mul_le_mul_of_nonneg_right (le_abs_self D₀) (pow_nonneg hr₀.le q)))
      (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul hD (pow_le_pow_left₀ hr₀.le hr q) (pow_nonneg hr₀.le q)
      (le_trans (by positivity) hD)
  simp only [RepPair.stepSum, map_sum, map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n hn => congrArg _ ?_
  exact map_pairValue ι (RepPair.continuous_algHom ι) hr₀.le (ht true i) (ht false j)
    (lt_of_le_of_lt (by linarith) (hw i j n hn))

omit [FiniteDimensional ℂ R] [CompleteSpace T] in
/-- The image of the leading coefficient. -/
theorem RepPair.map_stepLog_two (ι : π.cartan →ₐ[ℂ] T) :
    ι (π.stepLog l c 2) = ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support,
      ((c i j).coeff n : ℂ) • -(ι (π.log true i 0) * ι (π.log false j 0)) := by
  simp only [RepPair.stepLog, map_sum, map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => congrArg _ ?_
  rw [pairCoeff_eq_sum_pairDiag, Nat.antidiagonal_zero, sum_singleton, pairDiag_zero]
  simp

omit [FiniteDimensional ℂ R] [CompleteSpace T] in
/-- Far out all the translates in the step are far out. -/
theorem exists_far_bound (c : I → I → LaurentPolynomial ℤ) (ħ : ℂ) (l : ℕ) (M : ℝ) :
    ∃ Y : ℝ, ∀ w : ℂ, Y < ‖w‖ → ∀ i j, ∀ n ∈ (c i j).coeff.support,
      M < ‖w + ((l : ℂ) + n) * ħ / 2‖ := by
  refine ⟨M + ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ‖((l : ℂ) + n) * ħ / 2‖,
    fun w hw i j n hn => ?_⟩
  set δ : ℤ → ℝ := fun n => ‖((l : ℂ) + n) * ħ / 2‖
  have hδ : δ n ≤ ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, δ n :=
    (single_le_sum (f := δ) (fun _ _ => norm_nonneg _) hn).trans
      ((single_le_sum (f := fun j => ∑ n ∈ (c i j).coeff.support, δ n)
        (fun _ _ => by positivity) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, ∑ n ∈ (c i j).coeff.support, δ n)
          (fun _ _ => by positivity) (mem_univ i)))
  have := norm_sub_norm_le w (-(((l : ℂ) + n) * ħ / 2))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

variable {F₁ F₂ : Finset ℂ} {d t : ℂ} {ι₀ : π.cartan →ₐ[ℂ] T} {ι₁ : π₁.cartan →ₐ[ℂ] T}
  {ι₂ : π₂.cartan →ₐ[ℂ] T}

/-- **If the logarithm of the step is a sum, the twist is a product**: the exceptional sets of the
summands give one of the sum, and the twist is a product wherever theirs are regular. -/
theorem RepPair.map_twistElt_eq_mul (hι₀ : Function.Injective ι₀)
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hsum : ∃ Y : ℝ, ∀ w : ℂ, Y < ‖w‖ → ι₀ (π.stepSum l c w) =
      ι₁ (π₁.stepSum l c (w + d)) + ι₂ (π₂.stepSum l c w))
    (h2 : ι₀ (π.stepLog l c 2) = ι₁ (π₁.stepLog l c 2) + ι₂ (π₂.stepLog l c 2))
    (h₁ : IsStep (π₁.step l c σ) (π₁.stepVal l c σ) (sgn σ • π₁.stepLog l c 2) F₁)
    (h₂ : IsStep (π₂.step l c σ) (π₂.stepVal l c σ) (sgn σ • π₂.stepLog l c 2) F₂) :
    IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2)
        (F₁.image (fun p => p - d) ∪ F₂) ∧
      ∀ s, s + d ∈ regStepSet F₁ (stepShift ħ l σ) → s ∈ regStepSet F₂ (stepShift ħ l σ) →
        ι₀ (π.twistElt l c σ s) = ι₁ (π₁.twistElt l c σ (s + d)) * ι₂ (π₂.twistElt l c σ s) := by
  classical
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  set G := F₁.image (fun p => p - d) ∪ F₂ with hG
  have hGmem : ∀ {z}, z ∉ G → z + d ∉ F₁ ∧ z ∉ F₂ := fun {z} hz =>
    ⟨fun hm => hz (mem_union_left _ (mem_image.2 ⟨_, hm, add_sub_cancel_right z d⟩)),
      fun hm => hz (mem_union_right _ hm)⟩
  have h₁' := h₁.map ι₁ (RepPair.continuous_algHom ι₁)
  have h₂' := h₂.map ι₂ (RepPair.continuous_algHom ι₂)
  have hprod : ∀ z ∉ G, z - (if σ then 0 else l * ħ) ∉
        RationalSeries.poles (fun n => QuantumAffine.expCoeff (-(sgn σ • π.stepLog l c)) (n + 1)) ∧
      ι₀ (π.step l c σ z) = ι₁ (π₁.step l c σ (z + d)) * ι₂ (π₂.step l c σ z) := by
    intro z hz
    simp only [π.step_eq]
    refine (RepPair.isRationalExp_sgn_stepLog l c h σ).notMem_poles_and_eq
      ⟨ι₀.toLinearMap, RepPair.continuous_algHom ι₀⟩ hι₀ _
      (f := fun z => ι₁ (π₁.step l c σ (z + d)) * ι₂ (π₂.step l c σ z))
      (fun w hw => ((h₁'.analytic _ (hGmem hw).1).comp_of_eq (f := fun w : ℂ => w + d)
        (by fun_prop) rfl).mul (h₂'.analytic _ (hGmem hw).2)) ?_ hz
    obtain ⟨Y, hY⟩ := hsum
    obtain ⟨r₀, C₀, hr₀⟩ := (hF.map ι₀ (RepPair.continuous_algHom ι₀)).atInfty
    obtain ⟨r₁, C₁, hr₁⟩ := h₁'.atInfty
    obtain ⟨r₂, C₂, hr₂⟩ := h₂'.atInfty
    refine ⟨max (max r₀ r₂) (max r₁ Y + ‖d‖ + ‖(l : ℂ) * ħ‖), fun w hw => ?_⟩
    simp only [max_lt_iff] at hw
    have hb := le_max_left r₁ Y
    have hc := le_max_right r₁ Y
    have hw₁ : r₁ < ‖w + d‖ := by
      have := norm_sub_norm_le w (-d)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith [norm_nonneg ((l : ℂ) * ħ)]
    have hw₂ : Y < ‖w - l * ħ‖ := by linarith [norm_sub_norm_le w ((l : ℂ) * ħ), norm_nonneg d]
    show ι₀ _ = _
    rw [← π.step_eq, (hr₀ w hw.1.1).2.2.1, (hr₁ _ hw₁).2.2.1, (hr₂ w hw.1.2).2.2.1, ← cexp_add,
      ← neg_add]
    congr 2
    cases σ with
    | true =>
      simpa [RepPair.stepVal] using hY w (by linarith [norm_nonneg d, norm_nonneg ((l : ℂ) * ħ)])
    | false =>
      simp only [RepPair.stepVal, Bool.false_eq_true, if_false, map_neg, hY _ hw₂, neg_add]
      rw [show w - l * ħ + d = w + d - l * ħ by ring]
  have hFG : IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2) G := by
    refine hF.of_analytic fun z hz => ⟨?_, ?_⟩
    · rw [show π.step l c σ = fun w => _ from funext (π.step_eq l c σ)]
      exact ((RepPair.isRationalExp_sgn_stepLog l c h σ).analyticAt_of_notMem_poles
        (hprod z hz).1).comp_of_eq (f := fun w : ℂ => w - if σ then 0 else l * ħ) (by fun_prop) rfl
    · have : IsArtinianRing π.cartan := IsArtinianRing.of_finite ℂ π.cartan
      have hu : IsUnit (ι₀ (π.step l c σ z)) := by
        rw [(hprod z hz).2]
        exact (h₁'.isUnit _ (hGmem hz).1).mul (h₂'.isUnit _ (hGmem hz).2)
      refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_right.2 fun x hx => hι₀ ?_)
      rw [map_zero, ← hu.mul_left_eq_zero, ← map_mul, hx, map_zero]
  refine ⟨hFG, fun s hs₁ hs₂ => ?_⟩
  have hsG : s ∈ regStepSet G (stepShift ħ l σ) := fun n m hm => by
    rcases mem_union.1 hm with hm | hm
    · exact add_mem_regStepSet_iff.1 hs₁ n m hm
    · exact hs₂ n m hm
  have e₀ := hFG.regStepSolution_map hω ι₀ (RepPair.continuous_algHom ι₀)
    (B' := fun z => ι₀ (π.step l c σ z)) (fun _ _ => rfl) hsG hsG
  have e₁ := h₁.regStepSolution_map hω ι₁ (RepPair.continuous_algHom ι₁)
    (B' := fun z => ι₁ (π₁.step l c σ z)) (fun _ _ => rfl) hs₁ hs₁
  have e₂ := h₂.regStepSolution_map hω ι₂ (RepPair.continuous_algHom ι₂)
    (B' := fun z => ι₂ (π₂.step l c σ z)) (fun _ _ => rfl) hs₂ hs₂
  have key := h₁'.regStepSolution_mul h₂' hω (B := fun z => ι₀ (π.step l c σ z))
    (fun z hz => (hprod z hz).2) hs₁ hs₂ hsG
  rw [RepPair.neg_inv_smul_stepLog] at e₀ e₁ e₂
  rw [RepPair.twistElt, RepPair.twistElt, RepPair.twistElt, ← e₀, ← e₁, ← e₂,
    ← RepPair.neg_inv_smul_stepLog σ, ← RepPair.neg_inv_smul_stepLog σ,
    ← RepPair.neg_inv_smul_stepLog σ]
  simpa only [map_neg, map_smul, h2, smul_add] using key

/-- The twist of a tensor product in the first factor, in a commutative algebra. -/
theorem RepPair.map_twistElt_tensor_left (hι₀ : Function.Injective ι₀)
    (hξ : ∀ i r, ι₀ (π.xi true i r) = tensorXi ħ (shiftedSeq (fun r => ι₁ (π₁.xi true i r)) t)
      (fun r => ι₂ (π₂.xi true i r)) r)
    (h₁₃ : ∀ i r, ι₁ (π₁.xi false i r) = ι₀ (π.xi false i r))
    (h₂₃ : ∀ i r, ι₂ (π₂.xi false i r) = ι₀ (π.xi false i r))
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hb₁ : ∀ b, IsPoleBound (π₁.rep b) (P₁ b) K₁)
    (hb₂ : ∀ b, IsPoleBound (π₂.rep b) (P₂ b) K₂)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (h₁ : IsStep (π₁.step l c σ) (π₁.stepVal l c σ) (sgn σ • π₁.stepLog l c 2) F₁)
    (h₂ : IsStep (π₂.step l c σ) (π₂.stepVal l c σ) (sgn σ • π₂.stepLog l c 2) F₂) :
    IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2)
        (F₁.image (fun p => p - t) ∪ F₂) ∧
      ∀ s, s + t ∈ regStepSet F₁ (stepShift ħ l σ) → s ∈ regStepSet F₂ (stepShift ħ l σ) →
        ι₀ (π.twistElt l c σ s) = ι₁ (π₁.twistElt l c σ (s + t)) * ι₂ (π₂.twistElt l c σ s) := by
  have hlog : ∀ i, (fun p => ι₀ (π.log true i p)) = fun p =>
      shiftSeq t (fun q => ι₁ (π₁.log true i q)) p + ι₂ (π₂.log true i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, hξ, logCoeff_tensorXi]
  have hl₁ : ∀ i, (fun p => ι₁ (π₁.log false i p)) = fun p => ι₀ (π.log false i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, h₁₃]
  have hl₂ : ∀ i, (fun p => ι₂ (π₂.log false i p)) = fun p => ι₀ (π.log false i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, h₂₃]
  obtain ⟨D₀, r₀, hD₀, hr₀, hS₀⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₀ h
  obtain ⟨D₁, r₁, hD₁, hr₁, hS₁⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₁ hb₁
  obtain ⟨D₂, r₂, hD₂, hr₂, hS₂⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₂ hb₂
  refine RepPair.map_twistElt_eq_mul hι₀ h hω ?_ ?_ h₁ h₂
  · set D := D₀ + D₁ + D₂
    set r := r₀ + r₁ + r₂
    have hr : 0 ≤ r := by positivity
    have ht := norm_nonneg t
    obtain ⟨u₀, hS₀⟩ := hS₀ D r (by linarith) (by linarith)
    obtain ⟨u₁, hS₁⟩ := hS₁ D r (by linarith) (by linarith)
    obtain ⟨u₂, hS₂⟩ := hS₂ D r (by linarith) (by linarith)
    have hle : ∀ q, D * r ^ q ≤ D * (r + ‖t‖) ^ q := fun q => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (le_add_of_nonneg_right ht) q) (by positivity)
    have u₀' := fun b i q => (u₀ b i q).trans (hle q)
    have u₂' := fun b i q => (u₂ b i q).trans (hle q)
    have u₁' := fun i q => norm_shiftSeq_le (u₁ true i) t q
    obtain ⟨Y, hY⟩ := exists_far_bound c ħ l (16 * (r + ‖t‖) + ‖t‖)
    refine ⟨Y, fun w hw => ?_⟩
    have hfar : ∀ i j, ∀ n ∈ (c i j).coeff.support,
        16 * (r + ‖t‖) + ‖t‖ < ‖w + ((l : ℂ) + n) * ħ / 2‖ := hY w hw
    rw [hS₀ w fun i j n hn => by linarith [hfar i j n hn, norm_nonneg t],
      hS₁ (w + t) fun i j n hn => by
        have := norm_sub_norm_le (w + ((l : ℂ) + n) * ħ / 2) (-t)
        rw [sub_neg_eq_add, norm_neg, add_right_comm] at this
        linarith [hfar i j n hn, norm_nonneg t],
      hS₂ w fun i j n hn => by linarith [hfar i j n hn, norm_nonneg t]]
    simp only [← sum_add_distrib, ← smul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n hn => congrArg _ ?_
    rw [hlog i, hl₁ j, hl₂ j, pairValue_add_left (add_nonneg hr ht) (u₁' i)
        (u₂' true i) (u₀' false j)
        (by linarith [hfar i j n hn, norm_nonneg t]),
      pairValue_shiftSeq_left hr (u₁ true i) (u₀ false j)
        (by linarith [hfar i j n hn, norm_nonneg t]), add_right_comm w]
  · simp only [RepPair.map_stepLog_two, ← sum_add_distrib, ← smul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => congrArg _ ?_
    have e := congrFun (hlog i) 0
    simp only [shiftSeq_apply_zero] at e
    rw [e, congrFun (hl₁ j) 0, congrFun (hl₂ j) 0, add_mul, neg_add]

/-- The twist of a tensor product in the second factor, in a commutative algebra. -/
theorem RepPair.map_twistElt_tensor_right (hι₀ : Function.Injective ι₀)
    (hξ : ∀ i r, ι₀ (π.xi false i r) = tensorXi ħ (shiftedSeq (fun r => ι₁ (π₁.xi false i r)) t)
      (fun r => ι₂ (π₂.xi false i r)) r)
    (h₁₂ : ∀ i r, ι₁ (π₁.xi true i r) = ι₀ (π.xi true i r))
    (h₁₃ : ∀ i r, ι₂ (π₂.xi true i r) = ι₀ (π.xi true i r))
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hb₁ : ∀ b, IsPoleBound (π₁.rep b) (P₁ b) K₁)
    (hb₂ : ∀ b, IsPoleBound (π₂.rep b) (P₂ b) K₂)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (h₁ : IsStep (π₁.step l c σ) (π₁.stepVal l c σ) (sgn σ • π₁.stepLog l c 2) F₁)
    (h₂ : IsStep (π₂.step l c σ) (π₂.stepVal l c σ) (sgn σ • π₂.stepLog l c 2) F₂) :
    IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2)
        (F₁.image (fun p => p + t) ∪ F₂) ∧
      ∀ s, s - t ∈ regStepSet F₁ (stepShift ħ l σ) → s ∈ regStepSet F₂ (stepShift ħ l σ) →
        ι₀ (π.twistElt l c σ s) = ι₁ (π₁.twistElt l c σ (s - t)) * ι₂ (π₂.twistElt l c σ s) := by
  have hlog : ∀ i, (fun p => ι₀ (π.log false i p)) = fun p =>
      shiftSeq t (fun q => ι₁ (π₁.log false i q)) p + ι₂ (π₂.log false i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, hξ, logCoeff_tensorXi]
  have hl₁ : ∀ i, (fun p => ι₁ (π₁.log true i p)) = fun p => ι₀ (π.log true i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, h₁₂]
  have hl₂ : ∀ i, (fun p => ι₂ (π₂.log true i p)) = fun p => ι₀ (π.log true i p) :=
    fun i => funext fun p => by simp only [RepPair.map_log, h₁₃]
  obtain ⟨D₀, r₀, hD₀, hr₀, hS₀⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₀ h
  obtain ⟨D₁, r₁, hD₁, hr₁, hS₁⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₁ hb₁
  obtain ⟨D₂, r₂, hD₂, hr₂, hS₂⟩ := RepPair.exists_map_stepSum (l := l) (c := c) ι₂ hb₂
  simp only [sub_eq_add_neg]
  rw [show (fun p : ℂ => p + t) = fun p => p - -t from funext fun p => (sub_neg_eq_add p t).symm]
  refine RepPair.map_twistElt_eq_mul hι₀ h hω ?_ ?_ h₁ h₂
  · set D := D₀ + D₁ + D₂
    set r := r₀ + r₁ + r₂
    have hr : 0 ≤ r := by positivity
    have ht := norm_nonneg t
    obtain ⟨u₀, hS₀⟩ := hS₀ D r (by linarith) (by linarith)
    obtain ⟨u₁, hS₁⟩ := hS₁ D r (by linarith) (by linarith)
    obtain ⟨u₂, hS₂⟩ := hS₂ D r (by linarith) (by linarith)
    have hle : ∀ q, D * r ^ q ≤ D * (r + ‖t‖) ^ q := fun q => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (le_add_of_nonneg_right ht) q) (by positivity)
    have u₀' := fun b i q => (u₀ b i q).trans (hle q)
    have u₂' := fun b i q => (u₂ b i q).trans (hle q)
    have u₁' := fun i q => norm_shiftSeq_le (u₁ false i) t q
    obtain ⟨Y, hY⟩ := exists_far_bound c ħ l (16 * (r + ‖t‖) + ‖t‖)
    refine ⟨Y, fun w hw => ?_⟩
    have hfar : ∀ i j, ∀ n ∈ (c i j).coeff.support,
        16 * (r + ‖t‖) + ‖t‖ < ‖w + ((l : ℂ) + n) * ħ / 2‖ := hY w hw
    rw [hS₀ w fun i j n hn => by linarith [hfar i j n hn, norm_nonneg t],
      hS₁ (w + -t) fun i j n hn => by
        have := norm_sub_norm_le (w + ((l : ℂ) + n) * ħ / 2) t
        rw [sub_eq_add_neg (w + ((l : ℂ) + n) * ħ / 2) t, add_right_comm] at this
        linarith [hfar i j n hn, norm_nonneg t],
      hS₂ w fun i j n hn => by linarith [hfar i j n hn, norm_nonneg t]]
    simp only [← sum_add_distrib, ← smul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n hn => congrArg _ ?_
    rw [hlog j, hl₁ i, hl₂ i, pairValue_add_right (add_nonneg hr ht) (u₁' j)
        (u₂' false j) (u₀' true i)
        (by linarith [hfar i j n hn, norm_nonneg t]),
      pairValue_shiftSeq_right hr (u₀ true i) (u₁ false j)
        (by linarith [hfar i j n hn, norm_nonneg t]), sub_eq_add_neg, add_right_comm w]
  · simp only [RepPair.map_stepLog_two, ← sum_add_distrib, ← smul_add]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun n _ => congrArg _ ?_
    have e := congrFun (hlog j) 0
    simp only [shiftSeq_apply_zero] at e
    rw [e, congrFun (hl₁ i) 0, congrFun (hl₂ i) 0, mul_add, neg_add]

omit [FiniteDimensional ℂ R] [CompleteSpace T] [Fintype I] in
/-- The `ξ_{i,r}` of two pairs generate a commutative algebra when they commute with each other. -/
theorem RepPair.isMulCommutative_adjoin
    (h : ∀ b b' i j r r', Commute (xiSeq (π₁.rep b) i r) (xiSeq (π₂.rep b') j r')) :
    IsMulCommutative (Algebra.adjoin ℂ ((Set.range fun x : Bool × I × ℕ =>
      xiSeq (π₁.rep x.1) x.2.1 x.2.2) ∪ Set.range fun x : Bool × I × ℕ =>
        xiSeq (π₂.rep x.1) x.2.1 x.2.2)) := by
  refine Algebra.isMulCommutative_adjoin ℂ ?_
  rintro _ (⟨⟨b, i, r⟩, rfl⟩ | ⟨⟨b, i, r⟩, rfl⟩) _ (⟨⟨b', j, r'⟩, rfl⟩ | ⟨⟨b', j, r'⟩, rfl⟩)
  · exact (π₁.cartan_commute (π₁.xi b i r) (π₁.xi b' j r')).eq
  · exact (h b b' i j r r').eq
  · exact (h b' b j i r' r).symm.eq
  · exact (π₂.cartan_commute (π₂.xi b i r) (π₂.xi b' j r')).eq

/-- **The twist of a tensor product in the first factor.**  The exceptional
set is made of those of the two pairs, which do not depend on `t`. -/
theorem RepPair.twistElt_tensor_left (h₁₃ : π₁.rep false = π.rep false)
    (h₂₃ : π₂.rep false = π.rep false) (hcomm : ∀ y z, Commute (π₁.rep true y) (π₂.rep true z))
    (hξ : ∀ i, xiSeq (π.rep true) i =
      tensorXi ħ (shiftedSeq (xiSeq (π₁.rep true) i) t) (xiSeq (π₂.rep true) i))
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hb₁ : ∀ b, IsPoleBound (π₁.rep b) (P₁ b) K₁)
    (hb₂ : ∀ b, IsPoleBound (π₂.rep b) (P₂ b) K₂)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (h₁ : IsStep (π₁.step l c σ) (π₁.stepVal l c σ) (sgn σ • π₁.stepLog l c 2) F₁)
    (h₂ : IsStep (π₂.step l c σ) (π₂.stepVal l c σ) (sgn σ • π₂.stepLog l c 2) F₂) :
    IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2)
        (F₁.image (fun p => p - t) ∪ F₂) ∧
      ∀ s, s + t ∈ regStepSet F₁ (stepShift ħ l σ) → s ∈ regStepSet F₂ (stepShift ħ l σ) →
        (π.twistElt l c σ s : R) = π₁.twistElt l c σ (s + t) * π₂.twistElt l c σ s := by
  have hmul := RepPair.isMulCommutative_adjoin (π₁ := π₁) (π₂ := π₂) fun b b' i j r r' => by
    rcases b with _ | _ <;> rcases b' with _ | _
    · rw [h₁₃, h₂₃]; exact xiSeq_commute _ i j r r'
    · rw [h₁₃, ← h₂₃]; exact (π₂.commute _ _).symm
    · rw [h₂₃, ← h₁₃]; exact π₁.commute _ _
    · exact hcomm _ _
  set A := Algebra.adjoin ℂ ((Set.range fun x : Bool × I × ℕ =>
    xiSeq (π₁.rep x.1) x.2.1 x.2.2) ∪ Set.range fun x : Bool × I × ℕ =>
      xiSeq (π₂.rep x.1) x.2.1 x.2.2)
  let : NormedCommRing A :=
    { (inferInstance : NormedRing A) with mul_comm := hmul.is_comm.comm }
  have : CompleteSpace A := FiniteDimensional.complete ℂ A
  set ι₁ : π₁.cartan →ₐ[ℂ] A := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_left)
  set ι₂ : π₂.cartan →ₐ[ℂ] A := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_right)
  set e : I → ℕ → A := fun i r => tensorXi ħ (shiftedSeq (fun r => ι₁ (π₁.xi true i r)) t)
    (fun r => ι₂ (π₂.xi true i r)) r
  have he : ∀ i r, A.val (e i r) = xiSeq (π.rep true) i r := fun i r => by
    rw [hξ, map_tensorXi]
    simp only [map_shiftedSeq]
    rfl
  have hle : π.cartan ≤ A := Algebra.adjoin_le <| by
    rintro _ ⟨⟨_ | _, i, r⟩, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl ⟨(false, i, r), by simp only [← h₁₃]⟩)
    · change xiSeq (π.rep _) i r ∈ A
      rw [← he i r]
      exact SetLike.coe_mem (e i r)
  have key := RepPair.map_twistElt_tensor_left (ι₀ := Subalgebra.inclusion hle)
    (ι₁ := ι₁) (ι₂ := ι₂) (Subalgebra.inclusion_injective hle)
    (fun i r => Subtype.ext (he i r).symm)
    (fun i r => Subtype.ext (congrArg (fun ρ => xiSeq ρ i r) h₁₃))
    (fun i r => Subtype.ext (congrArg (fun ρ => xiSeq ρ i r) h₂₃)) h hb₁ hb₂ hω h₁ h₂
  have hmul' : ∀ a b : A, ((a * b : A) : R) = (a : R) * b := fun _ _ => rfl
  refine ⟨key.1, fun s hs₁ hs₂ => ?_⟩
  replace key := (congrArg Subtype.val (key.2 s hs₁ hs₂)).trans (hmul' _ _)
  have e₁ : ∀ x, (ι₁ x : R) = x := fun _ => rfl
  have e₂ : ∀ x, (ι₂ x : R) = x := fun _ => rfl
  rwa [e₁, e₂, Subalgebra.coe_inclusion] at key

/-- **The twist of a tensor product in the second factor.**  The exceptional
set is made of those of the two pairs, which do not depend on `t`. -/
theorem RepPair.twistElt_tensor_right (h₁₂ : π₁.rep true = π.rep true)
    (h₁₃ : π₂.rep true = π.rep true) (hcomm : ∀ y z, Commute (π₁.rep false y) (π₂.rep false z))
    (hξ : ∀ i, xiSeq (π.rep false) i =
      tensorXi ħ (shiftedSeq (xiSeq (π₁.rep false) i) t) (xiSeq (π₂.rep false) i))
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hb₁ : ∀ b, IsPoleBound (π₁.rep b) (P₁ b) K₁)
    (hb₂ : ∀ b, IsPoleBound (π₂.rep b) (P₂ b) K₂)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (h₁ : IsStep (π₁.step l c σ) (π₁.stepVal l c σ) (sgn σ • π₁.stepLog l c 2) F₁)
    (h₂ : IsStep (π₂.step l c σ) (π₂.stepVal l c σ) (sgn σ • π₂.stepLog l c 2) F₂) :
    IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2)
        (F₁.image (fun p => p + t) ∪ F₂) ∧
      ∀ s, s - t ∈ regStepSet F₁ (stepShift ħ l σ) → s ∈ regStepSet F₂ (stepShift ħ l σ) →
        (π.twistElt l c σ s : R) = π₁.twistElt l c σ (s - t) * π₂.twistElt l c σ s := by
  have hmul := RepPair.isMulCommutative_adjoin (π₁ := π₁) (π₂ := π₂) fun b b' i j r r' => by
    rcases b with _ | _ <;> rcases b' with _ | _
    · exact hcomm _ _
    · rw [h₁₃, ← h₁₂]; exact (π₁.commute _ _).symm
    · rw [h₁₂, ← h₁₃]; exact π₂.commute _ _
    · rw [h₁₂, h₁₃]; exact xiSeq_commute _ i j r r'
  set A := Algebra.adjoin ℂ ((Set.range fun x : Bool × I × ℕ =>
    xiSeq (π₁.rep x.1) x.2.1 x.2.2) ∪ Set.range fun x : Bool × I × ℕ =>
      xiSeq (π₂.rep x.1) x.2.1 x.2.2)
  let : NormedCommRing A :=
    { (inferInstance : NormedRing A) with mul_comm := hmul.is_comm.comm }
  have : CompleteSpace A := FiniteDimensional.complete ℂ A
  set ι₁ : π₁.cartan →ₐ[ℂ] A := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_left)
  set ι₂ : π₂.cartan →ₐ[ℂ] A := Subalgebra.inclusion (Algebra.adjoin_mono Set.subset_union_right)
  set e : I → ℕ → A := fun i r => tensorXi ħ (shiftedSeq (fun r => ι₁ (π₁.xi false i r)) t)
    (fun r => ι₂ (π₂.xi false i r)) r
  have he : ∀ i r, A.val (e i r) = xiSeq (π.rep false) i r := fun i r => by
    rw [hξ, map_tensorXi]
    simp only [map_shiftedSeq]
    rfl
  have hle : π.cartan ≤ A := Algebra.adjoin_le <| by
    rintro _ ⟨⟨_ | _, i, r⟩, rfl⟩
    · change xiSeq (π.rep _) i r ∈ A
      rw [← he i r]
      exact SetLike.coe_mem (e i r)
    · exact Algebra.subset_adjoin (Or.inl ⟨(true, i, r), by simp only [← h₁₂]⟩)
  have key := RepPair.map_twistElt_tensor_right (ι₀ := Subalgebra.inclusion hle)
    (ι₁ := ι₁) (ι₂ := ι₂) (Subalgebra.inclusion_injective hle)
    (fun i r => Subtype.ext (he i r).symm)
    (fun i r => Subtype.ext (congrArg (fun ρ => xiSeq ρ i r) h₁₂))
    (fun i r => Subtype.ext (congrArg (fun ρ => xiSeq ρ i r) h₁₃)) h hb₁ hb₂ hω h₁ h₂
  have hmul' : ∀ a b : A, ((a * b : A) : R) = (a : R) * b := fun _ _ => rfl
  refine ⟨key.1, fun s hs₁ hs₂ => ?_⟩
  replace key := (congrArg Subtype.val (key.2 s hs₁ hs₂)).trans (hmul' _ _)
  have e₁ : ∀ x, (ι₁ x : R) = x := fun _ => rfl
  have e₂ : ∀ x, (ι₂ x : R) = x := fun _ => rfl
  rwa [e₁, e₂, Subalgebra.coe_inclusion] at key

end QuantumGroup.GTL

end
