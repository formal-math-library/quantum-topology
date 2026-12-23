/-
The transition between two Morse submersions.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.MorseBottNormalForm

/-!
# Transition maps of Morse submersions

Two Morse submersions of one function differ by a map `G (x, y)` with `G (x, 0) = 0` and
`∑ i, G (x, y) i ^ 2 = ∑ i, y i ^ 2`.  Hadamard's lemma writes it as `A (x, y) *ᵥ y`; then
`A (x, 0)` is orthogonal and `(x, y) ↦ A (x, s • y) *ᵥ y` preserves the sum of squares.

## Main results

* `FarTopology.SkeinFloer.MorseBott.exists_transition_matrix`: the matrix.
-/

open Set Filter Topology Metric
open scoped Matrix

noncomputable section

namespace FarTopology.SkeinFloer.MorseBott

variable {k m : ℕ}

/-- The segment from `(x, 0)` to a point of a ball about zero stays in the ball. -/
theorem fst_smul_snd_mem_ball {r : ℝ} {p : (Fin k → ℂ) × (Fin m → ℂ)} (hp : p ∈ ball 0 r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((p.1, (t : ℂ) • p.2) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- A matrix preserving the sum of squares of all small vectors is orthogonal. -/
theorem transpose_mul_self_of_sum_sq {L : Matrix (Fin m) (Fin m) ℂ} {r : ℝ} (hr : 0 < r)
    (hL : ∀ y ∈ ball (0 : Fin m → ℂ) r, ∑ i, (L *ᵥ y) i ^ 2 = ∑ i, y i ^ 2) : Lᵀ * L = 1 := by
  have hall : ∀ y : Fin m → ℂ, ∑ i, (L *ᵥ y) i ^ 2 = ∑ i, y i ^ 2 := fun y => by
    set c : ℝ := r / (2 * (‖y‖ + 1)) with hc
    have hc0 : 0 < c := by positivity
    have hmem : (c : ℂ) • y ∈ ball (0 : Fin m → ℂ) r := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, hc,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg y]
    have h := hL _ hmem
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hc0.ne')) h
  have hbil : ∀ u v : Fin m → ℂ, (L *ᵥ u) ⬝ᵥ (L *ᵥ v) = u ⬝ᵥ v := fun u v => by
    have h := hall (u + v)
    simp only [Matrix.mulVec_add, Pi.add_apply, add_sq, Finset.sum_add_distrib, hall u, hall v,
      mul_assoc, ← Finset.mul_sum] at h
    have h2 : (2 : ℂ) * ((L *ᵥ u) ⬝ᵥ (L *ᵥ v)) = 2 * (u ⬝ᵥ v) := by
      simp only [dotProduct]
      linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2
  ext i j
  have h := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mul_apply, dotProduct, Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply,
    eq_comm] using h

open scoped Matrix.Norms.Operator in
/-- **The transition matrix.**  A holomorphic map vanishing on `y = 0` and preserving the sum of
squares is `A (x, y) *ᵥ y` with `A` analytic and orthogonal on `y = 0`. -/
theorem exists_transition_matrix {r : ℝ} (hr : 0 < r)
    {G : (Fin k → ℂ) × (Fin m → ℂ) → Fin m → ℂ} (hG : ∀ p ∈ ball 0 r, AnalyticAt ℂ G p)
    (hG0 : ∀ p : (Fin k → ℂ) × (Fin m → ℂ), p ∈ ball 0 r → p.2 = 0 → G p = 0)
    (hsq : ∀ p : (Fin k → ℂ) × (Fin m → ℂ),
      p ∈ ball 0 r → ∑ i, G p i ^ 2 = ∑ i, p.2 i ^ 2) :
    ∃ A : (Fin k → ℂ) × (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ,
      (∀ p ∈ ball 0 r, AnalyticAt ℂ A p) ∧
      (∀ p ∈ ball 0 r, G p = A p *ᵥ p.2) ∧
      (∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, ∀ s ∈ Icc (0 : ℝ) 1,
        ∑ i, (A (p.1, (s : ℂ) • p.2) *ᵥ p.2) i ^ 2 = ∑ i, p.2 i ^ 2) ∧
      ∀ x ∈ ball (0 : Fin k → ℂ) r, (A (x, 0))ᵀ * A (x, 0) = 1 := by
  set ε : Fin m → (Fin k → ℂ) × (Fin m → ℂ) := fun j => (0, Pi.single j 1) with hε
  let Gi : Fin m → (Fin k → ℂ) × (Fin m → ℂ) → ℂ := fun i p => G p i
  have hGi : ∀ i, ∀ p ∈ ball 0 r, AnalyticAt ℂ (Gi i) p := fun i p hp =>
    analyticAt_pi_iff.1 (hG p hp) i
  let M : Fin m → Fin m → (Fin k → ℂ) × (Fin m → ℂ) → ℂ := fun i j p =>
    ∫ t in (0 : ℝ)..1, (fun z : ((Fin k → ℂ) × (Fin m → ℂ)) × ℂ =>
      fderiv ℂ (Gi i) (z.1.1, z.2 • z.1.2) (ε j)) (p, (t : ℂ))
  have hM : ∀ i j, ∀ p ∈ ball 0 r, AnalyticAt ℂ (M i j) p := fun i j p hp => by
    refine analyticOnNhd_intervalIntegral (ψ := fun z => fderiv ℂ (Gi i) (z.1.1, z.2 • z.1.2) (ε j))
      isOpen_ball (fun q hq t ht => ?_) p hp
    have hq' : AnalyticAt ℂ
        (fun z : ((Fin k → ℂ) × (Fin m → ℂ)) × ℂ => (z.1.1, z.2 • z.1.2)) (q, (t : ℂ)) :=
      (analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
    exact ((ContinuousLinearMap.apply ℂ ℂ (ε j)).analyticAt _).comp
      ((hGi i _ (fst_smul_snd_mem_ball hq ht)).fderiv.comp_of_eq hq' rfl)
  let A : (Fin k → ℂ) × (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ := fun p =>
    ∑ i, ∑ j, M i j p • Matrix.single i j 1
  have hAij : ∀ p i j, A p i j = M i j p := fun p i j => by
    simp [A, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hAan : ∀ p ∈ ball 0 r, AnalyticAt ℂ A p := fun p hp =>
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j p hp).smul analyticAt_const
  have hGA : ∀ p ∈ ball 0 r, G p = A p *ᵥ p.2 := by
    intro p hp
    funext i
    let q : ℂ → (Fin k → ℂ) × (Fin m → ℂ) := fun t => (p.1, t • p.2)
    have hq : ∀ t : ℂ, HasDerivAt q ((0, p.2) : (Fin k → ℂ) × (Fin m → ℂ)) t := fun t => by
      simpa [q] using (hasDerivAt_const t p.1).prodMk ((hasDerivAt_id t).smul_const p.2)
    have hD : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (fun s : ℝ => fderiv ℂ (Gi i) (q s)) t :=
      fun t ht => (hGi i _ (fst_smul_snd_mem_ball hp ht)).fderiv.continuousAt.comp_of_eq
        (f := fun s : ℝ => q s) (by fun_prop) rfl
    have hint : ∀ j, IntervalIntegrable
        (fun t : ℝ => p.2 j * fderiv ℂ (Gi i) (q t) (ε j)) MeasureTheory.volume 0 1 := fun j =>
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht =>
        (continuousAt_const.mul ((hD t ht).clm_apply continuousAt_const)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Gi i (q t)) (a := 0) (b := 1)
      (f' := fun t : ℝ => ∑ j, p.2 j * fderiv ℂ (Gi i) (q t) (ε j))
      (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        have h := ((hGi i _ (fst_smul_snd_mem_ball hp ht)).differentiableAt.hasFDerivAt
          |>.comp_hasDerivAt (t : ℂ) (hq t)).comp_ofReal
        refine h.congr_deriv ?_
        have hz : ((0, p.2) : (Fin k → ℂ) × (Fin m → ℂ)) = ∑ j, p.2 j • ε j := by
          ext l <;> simp [ε, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
        rw [hz]
        simp [map_sum, q])
      (by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => hint j)
    rw [intervalIntegral.integral_finsetSum fun j _ => hint j] at hftc
    have h0 : Gi i (q 0) = 0 := by
      have h := fst_smul_snd_mem_ball hp (t := 0) (by simp)
      simp only [Gi, q, Complex.ofReal_zero, zero_smul] at h ⊢
      rw [hG0 _ h rfl]
      rfl
    simp only [Complex.ofReal_one, Complex.ofReal_zero, h0, sub_zero] at hftc
    have h1 : q 1 = p := by simp [q]
    rw [h1] at hftc
    calc G p i = ∑ j, ∫ t in (0 : ℝ)..1, p.2 j * fderiv ℂ (Gi i) (q t) (ε j) := hftc.symm
      _ = ∑ j, A p i j * p.2 j := Finset.sum_congr rfl fun j _ => by
          rw [intervalIntegral.integral_const_mul, hAij, mul_comm]
      _ = (A p *ᵥ p.2) i := rfl
  have hnorm : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ i, (A (p.1, (s : ℂ) • p.2) *ᵥ p.2) i ^ 2 = ∑ i, p.2 i ^ 2 := by
    intro p hp
    have hcont : ContinuousOn
        (fun s : ℝ => ∑ i, (A (p.1, (s : ℂ) • p.2) *ᵥ p.2) i ^ 2) (Icc 0 1) := fun s hs => by
      refine ContinuousAt.continuousWithinAt ?_
      have hA' : ContinuousAt (fun s : ℝ => A (p.1, (s : ℂ) • p.2)) s :=
        (hAan _ (fst_smul_snd_mem_ball hp hs)).continuousAt.comp_of_eq
          (f := fun s : ℝ => (p.1, (s : ℂ) • p.2)) (by fun_prop) rfl
      have hmv : Continuous fun X : Matrix (Fin m) (Fin m) ℂ => ∑ i, (X *ᵥ p.2) i ^ 2 :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
          (continuous_id.matrix_mulVec continuous_const)).pow 2
      exact hmv.continuousAt.comp hA'
    refine Set.EqOn.of_subset_closure (s := Ioc (0 : ℝ) 1) (fun s hs => ?_) hcont
      continuousOn_const (Ioc_subset_Icc_self) (by rw [closure_Ioc zero_ne_one])
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hmem := fst_smul_snd_mem_ball hp hs'
    have h := hsq _ hmem
    rw [hGA _ hmem] at h
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hs.1.ne')) h
  refine ⟨A, hAan, hGA, hnorm, fun x hx => transpose_mul_self_of_sum_sq hr fun y hy => ?_⟩
  have hp : ((x, y) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := by
    rw [mem_ball_zero_iff] at hx hy ⊢
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨hx, hy⟩
  simpa using hnorm (x, y) hp 0 (by simp)

end FarTopology.SkeinFloer.MorseBott
