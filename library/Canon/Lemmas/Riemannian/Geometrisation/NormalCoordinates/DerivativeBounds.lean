/-
Bounds on iterated derivatives of products and rescalings, and a comparison for a radial system.
-/
import Canon.Lemmas.Riemannian.FlowLimit.Bootstrap
import Mathlib.Analysis.ODE.Gronwall

/-!
# Tools for derivative bounds along rays

* `SmoothLimit.norm_iteratedFDeriv_bilin_le_top`: a derivative of a bilinear expression is affine
  in the top derivatives of its arguments.
* `SmoothLimit.norm_iteratedFDeriv_comp_smul`: derivatives of `z ↦ f (t • z)`.
* `SmoothLimit.exists_bound_radial_system`: two paths from `0` with `‖h'‖ ≤ K ‖h‖ + K t² (1 + ‖u‖)`
  and `t² ‖u'‖ ≤ K (t³ (1 + ‖u‖) + ‖h‖)` have `‖u‖ ≤ c` and `‖h‖ ≤ c t³` on `[0, 1]`, with `c`
  depending only on `K`.
-/

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E V W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set E}

/-- The derivative of order `k + 1` of a bilinear expression is affine in those of its
arguments, with coefficients from the lower orders. -/
theorem norm_iteratedFDeriv_bilin_le_top (hU : IsOpen U) (B : V →L[ℝ] W →L[ℝ] X) {f : E → V}
    {g : E → W} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {y : E} (hy : y ∈ U)
    {k : ℕ} {a b A A' : ℝ} (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f y‖ ≤ a)
    (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g y‖ ≤ b) (hA : ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ A)
    (hA' : ‖iteratedFDeriv ℝ (k + 1) g y‖ ≤ A') :
    ‖iteratedFDeriv ℝ (k + 1) (fun z => B (f z) (g z)) y‖ ≤
      ‖B‖ * 2 ^ (k + 1) * (a * b + A * b + a * A') := by
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hy (n := k + 1)
    (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hy] at h
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hA0' : 0 ≤ A' := (norm_nonneg _).trans hA'
  have key : ∀ i ∈ Finset.range (k + 1 + 1),
      ‖iteratedFDeriv ℝ i f y‖ * ‖iteratedFDeriv ℝ (k + 1 - i) g y‖ ≤ a * b + A * b + a * A' := by
    intro i hi
    have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
    have hAb : 0 ≤ A * b := mul_nonneg hA0 hb0
    have haA : 0 ≤ a * A' := mul_nonneg ha0 hA0'
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine (mul_le_mul (ha 0 (Nat.zero_le _)) hA' (norm_nonneg _) ha0).trans ?_
      linarith
    rcases (Finset.mem_range_succ_iff.1 hi).eq_or_lt with rfl | hik
    · rw [Nat.sub_self]
      refine (mul_le_mul hA (hb 0 (Nat.zero_le _)) (norm_nonneg _) hA0).trans ?_
      linarith
    · refine (mul_le_mul (ha i (by omega)) (hb _ (by omega)) (norm_nonneg _) ha0).trans ?_
      linarith
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1 + 1), ((k + 1).choose i : ℝ) * (a * b + A * b + a * A') :=
        Finset.sum_le_sum fun i hi => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (key i hi) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

/-- The iterated derivatives of `z ↦ f (t • z)` on an open set that `t • ·` maps into `U`. -/
theorem norm_iteratedFDeriv_comp_smul (hU : IsOpen U) {f : E → V} (hf : ContDiffOn ℝ ∞ f U)
    (t : ℝ) {x : E} (hx : t • x ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => f (t • z)) x‖ =
      |t| ^ k * ‖iteratedFDeriv ℝ k f (t • x)‖ := by
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hLU : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hLU.uniqueDiffOn (x := x) hx
    (i := k) (WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hLU hx, iteratedFDerivWithin_of_isOpen _ hU (show L x ∈ U from hx)] at h1
  have h2 : iteratedFDeriv ℝ k (fun z => f (t • z)) x =
      t ^ k • iteratedFDeriv ℝ k f (t • x) := by
    ext v
    rw [show (fun z => f (t • z)) = f ∘ L from rfl, h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
    rw [show (fun i => L (v i)) = fun i => t • v i from rfl,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  rw [h2, norm_smul, norm_pow, Real.norm_eq_abs]

/-- The derivatives of the identity are bounded by `max r 1` where `‖y‖ ≤ r`. -/
theorem norm_iteratedFDeriv_id_le {y : E} {r : ℝ} (hy : ‖y‖ ≤ r) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun z : E => z) y‖ ≤ max r 1 := by
  match i with
  | 0 => simpa using hy.trans (le_max_left _ _)
  | 1 =>
    rw [norm_iteratedFDeriv_one, fderiv_fun_id]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
  | j + 2 =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun z : E => z) =
      fun _ => ContinuousLinearMap.id ℝ E from funext fun _ => fderiv_fun_id,
      iteratedFDeriv_const_of_ne j.succ_ne_zero]
    simp

/-- **Comparison for the radial system.** -/
theorem exists_bound_radial_system {K : ℝ} (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {u u' : ℝ → V} {h h' : ℝ → W},
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t) → u 0 = 0 → h 0 = 0 → u' 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖h' t‖ ≤ K * ‖h t‖ + K * t ^ 2 * (1 + ‖u t‖)) →
      (∀ t ∈ Icc (0 : ℝ) 1, t ^ 2 * ‖u' t‖ ≤ K * (t ^ 3 * (1 + ‖u t‖) + ‖h t‖)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ c ∧ ‖h t‖ ≤ c * t ^ 3 := by
  set L : ℝ := K * Real.exp K with hL
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (K * (1 + L)))
  refine ⟨max (2 ^ N) (L * (1 + 2 ^ N)), le_max_of_le_left (by positivity),
    fun {u u' h h'} hu hh hu0 hh0 hu'0 hb1 hb2 => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hcu : ContinuousOn u (Icc 0 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hch : ContinuousOn h (Icc 0 1) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  -- a bound on `u` up to time `T` gives one on `h` at time `T`
  have hh_le : ∀ T ∈ Icc (0 : ℝ) 1, ∀ M, (∀ s ∈ Icc 0 T, ‖u s‖ ≤ M) →
      ‖h T‖ ≤ L * (1 + M) * T ^ 3 := by
    intro T hT M hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.1⟩)
    have hsub : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT.2
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K)
      (ε := K * T ^ 2 * (1 + M)) (hch.mono hsub)
      (fun s hs => (hh s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (by simp [hh0]) (fun s hs => ?_) T ⟨hT.1, le_rfl⟩
    · rw [gronwallBound_of_K_ne_0 hK0.ne', sub_zero] at this
      refine this.trans ?_
      have e1 : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T) := by
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * T)))
          (Real.exp_pos (K * T)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
        nlinarith [Real.exp_pos (K * T)]
      have e2 : Real.exp (K * T) ≤ Real.exp K :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right hK0.le hT.2)
      calc 0 * Real.exp (K * T) + K * T ^ 2 * (1 + M) / K * (Real.exp (K * T) - 1)
          = T ^ 2 * (1 + M) * (Real.exp (K * T) - 1) := by field_simp; ring
        _ ≤ T ^ 2 * (1 + M) * (K * T * Real.exp K) :=
            mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2
              (mul_nonneg hK0.le hT.1))) (by positivity)
        _ = _ := by rw [hL]; ring
    · have hs' := Ico_subset_Icc_self hs
      refine (hb1 s (hsub hs')).trans (add_le_add le_rfl ?_)
      gcongr
      · exact hs.1
      · exact hs.2.le
      · exact hM s hs'
  -- so a bound on `u` up to time `T` gives one on `u'`
  have hu'_le : ∀ T ∈ Icc (0 : ℝ) 1, ∀ M, (∀ s ∈ Icc 0 T, ‖u s‖ ≤ M) →
      ∀ s ∈ Icc 0 T, ‖u' s‖ ≤ K * (1 + L) * (1 + M) := by
    intro T hT M hM s hs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.1⟩)
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hT.2⟩
    rcases hs.1.eq_or_lt with rfl | hspos
    · rw [hu'0, norm_zero]; positivity
    have h1 := hh_le s hs1 M fun w hw => hM w ⟨hw.1, hw.2.trans hs.2⟩
    have h2 : s ^ 2 * ‖u' s‖ ≤ s ^ 2 * (K * (1 + L) * (1 + M)) := by
      calc s ^ 2 * ‖u' s‖ ≤ K * (s ^ 3 * (1 + ‖u s‖) + ‖h s‖) := hb2 s hs1
        _ ≤ K * (s ^ 3 * (1 + M) + L * (1 + M) * s ^ 3) := by
            gcongr; exact hM s hs
        _ = s ^ 2 * (K * (1 + L) * (1 + M)) * s := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1.2
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- doubling on intervals of length `1 / N`
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hstep : ∀ j : ℕ, j ≤ N → ∀ t ∈ Icc (0 : ℝ) (j / N), 1 + ‖u t‖ ≤ 2 ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      have : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp [this, hu0]
    | succ j ih =>
      intro hj t ht
      have hT : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hNpos).2 (Nat.cast_le.2 hj)
      set T : ℝ := ((j + 1 : ℕ) : ℝ) / N
      have hT0 : 0 ≤ T := by positivity
      obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT0⟩
        ((hcu.mono (Icc_subset_Icc le_rfl hT)).norm)
      refine (add_le_add le_rfl (hmax ht)).trans ?_
      set P : ℝ := (j : ℝ) / N
      rcases le_or_gt p P with hpj | hpj
      · refine (ih (by omega) p ⟨hp.1, hpj⟩).trans ?_
        exact pow_le_pow_right₀ one_le_two (Nat.le_succ j)
      have hP : P ∈ Icc (0 : ℝ) T := ⟨by positivity, by
        simp only [P, T]; gcongr; exact_mod_cast Nat.le_succ j⟩
      have hsub : Icc 0 p ⊆ Icc 0 T := Icc_subset_Icc le_rfl hp.2
      have hbd := hu'_le p ⟨hp.1, hp.2.trans hT⟩ ‖u p‖ fun s hs => hmax (hsub hs)
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (a := P) (b := p)
        (fun s hs => (hu s ⟨hP.1.trans hs.1, (hs.2.trans hp.2).trans hT⟩).hasDerivWithinAt)
        (fun s hs => hbd s ⟨hP.1.trans hs.1, hs.2.le⟩) p ⟨hpj.le, le_rfl⟩
      have hlen : p - P ≤ 1 / N := by
        have : T = P + 1 / N := by simp only [T, P]; push_cast; ring
        linarith [hp.2]
      have hKN : K * (1 + L) * (p - P) ≤ 1 / 2 := by
        refine (mul_le_mul_of_nonneg_left hlen (by positivity)).trans ?_
        rw [mul_one_div, div_le_iff₀ hNpos]
        linarith
      have hPj := ih (by omega) P ⟨hP.1, le_rfl⟩
      have htri : ‖u p‖ ≤ ‖u P‖ + ‖u p - u P‖ := norm_le_norm_add_norm_sub' _ _
      have : ‖u p - u P‖ ≤ (1 + ‖u p‖) * (1 / 2) := by
        refine hmv.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hKN (by positivity)))
        ring
      rw [pow_succ]
      linarith
  intro t ht
  have hu1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ ≤ 2 ^ N := fun s hs => by
    linarith [hstep N le_rfl s (by rwa [div_self hNpos.ne'])]
  refine ⟨(hu1 t ht).trans (le_max_left _ _), ?_⟩
  refine (hh_le t ht (2 ^ N) fun s hs => hu1 s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.1 3)

end SmoothLimit
