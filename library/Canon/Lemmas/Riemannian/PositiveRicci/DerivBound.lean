/-
The derivatives of the curvature of a pinched Ricci flow in dimension three.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.PositiveRicci.DerivEvolution
import Canon.Lemmas.Riemannian.PositiveRicci.DerivPointwise
import Canon.Lemmas.Riemannian.PositiveRicci.DerivScheme
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.ThreeDim.FirstDerivative
import Canon.Lemmas.Riemannian.ThreeDim.TracelessEvolution

/-!
# Derivative bounds for pinched Ricci flows on three-manifolds

* `Riemannian.Global.IsPinchedFlow.exists_derivSq_one_le`: `|∇Rm|² ≤ C R ^ (3 - d)`.
* `Riemannian.Global.IsPinchedFlow.exists_derivSq_succ_le`: the step to a higher order.
* `Riemannian.Global.IsPinchedFlow.exists_derivSq_le`: `|∇^k Rm|² ≤ C R ^ (k + 2 - d)`, `k ≥ 1`.

This replaces the gradient estimate and the higher derivative estimates of Hamilton's proof; all
bounds come from the scalar maximum principle.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Finset
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

/-- Products of two roots of quantities bounded by powers of `R` whose exponents add up. -/
theorem PositiveRicci.sum_sqrt_mul_sqrt_le {f : ℕ → ℝ} {R D d : ℝ} {m : ℕ} (hR : 0 < R)
    (hD : 0 ≤ D) (hf : ∀ i, 1 ≤ i → i < m → f i ≤ D * R ^ ((i : ℝ) + 2 - d)) :
    ∑ i ∈ Finset.Ico 1 m, √(f i) * √(f (m - i)) ≤ m * D * R ^ (((m : ℝ) + 4 - 2 * d) / 2) := by
  have key : ∀ i ∈ Finset.Ico 1 m,
      √(f i) * √(f (m - i)) ≤ D * R ^ (((m : ℝ) + 4 - 2 * d) / 2) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    refine (mul_le_mul (Real.sqrt_le_sqrt (hf i h1 h2))
      (Real.sqrt_le_sqrt (hf (m - i) (by omega) (by omega))) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hD, Real.sqrt_mul hD, Nat.cast_sub h2.le]
    calc √D * √(R ^ ((i : ℝ) + 2 - d)) * (√D * √(R ^ ((m : ℝ) - i + 2 - d)))
        = (√D * √D) * (√(R ^ ((i : ℝ) + 2 - d)) * √(R ^ ((m : ℝ) - i + 2 - d))) := by ring
      _ = _ := by
        rw [Real.mul_self_sqrt hD, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le,
          ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
        ring_nf
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hD) (Real.rpow_nonneg hR.le _)
  exact_mod_cast (Nat.sub_le m 1)

namespace Global

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C : ℝ}

/-- **The first derivative of curvature**: `|∇Rm|² ≤ C' R ^ (3 - d)`. -/
theorem IsPinchedFlow.exists_derivSq_one_le (h : IsPinchedFlow g T ρ d C) :
    ∃ C', 0 ≤ C' ∧ ∀ t ∈ Set.Ico 0 T, ∀ x, derivSq (g t) 1 x ≤ C' * scal (g t) x ^ (3 - d) := by
  obtain ⟨c, hc, hev⟩ := Coord.exists_heat_derivSq_split 3 (k := 1) le_rfl
  obtain ⟨C₀, hC₀, hCdef⟩ : ∃ C₀, 0 ≤ C₀ ∧ C₀ = max C 0 := ⟨_, le_max_right _ _, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = c * C₀ + 81 + 4 := ⟨_, rfl⟩
  have hcC : 0 ≤ c * C₀ := mul_nonneg hc hC₀
  obtain ⟨N, A, K, B, hN, hA, hK, hb⟩ := Coord.exists_bound_first_rate (c := 1 / 4000)
    (C := C₁) (C₀ := C₀) h.rho_pos h.exponent_pos (by linarith [h.exponent_le]) (by norm_num)
    (by linarith) hC₀
  refine h.exists_le_rpow_of_rate
    (fun e s z => Coord.derivSq (chartMetric (g s).inner e) 1 z)
    (fun e s z => Coord.tfSq (chartMetric (g s).inner e) z)
    (fun e he => (h.flow.isMetricFamilyOn_chart he).contDiffOn_derivSq 1)
    (fun e he => (h.flow.isMetricFamilyOn_chart he).contDiffOn_tfSq)
    (fun e he s _ z hz => derivSq_eq (g s) he hz 1)
    (fun e he s _ z hz => tfSq_eq (g s) he hz)
    (fun s _ z => Coord.compSq_nonneg (isMetricOn_chartMetric (g s) (chart_mem_atlas _ z))
      (chartPt_mem z) (Coord.tfRic (chartG (g s) z)))
    (N := N) (A := A) (K := K) (B := B) (p := 3 - d) hN hA hK (by linarith [h.exponent_le]) ?_
  intro e he s hs y hy f' h' r' hf' hh' hr hlap
  have hs' : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hs
  have hfl := h.flow.isFlowOn_chart he
  have hm : IsMetricOn (chartMetric (g s).inner e) e.target := isMetricOn_chartMetric (g s) he
  have huniq := (h.flow.isMetricFamilyOn_chart he).uniqueDiffWithinAt hs'
  have hR := scal_chart_ge h he hs' hy
  have hR0 := h.rho_pos.le.trans hR
  have hRm := sqrt_curvatureNormSq_chart_le h he hs' hy
  rw [Coord.curvatureNormSq_eq_derivSq_zero hm hy, ← hCdef] at hRm
  have hP := tfSq_chart_le h he hs' hy
  rw [← hCdef] at hP
  have hric : ∀ v, 0 ≤ ricci (chartMetric (g s).inner e) y v v := fun v => by
    have hx := e.map_target hy
    let D := (mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv hx
    have h1 := ricciTensor_eq_ricci (g s) he hx (D.symm v) (D.symm v)
    rw [e.right_inv hy] at h1
    have h2 := le_of_le_of_eq (h.ricci_nonneg s hs' (e.symm y) (D.symm v)) h1
    have hD : (mfderiv (𝓡 3) (𝓡 3) e (e.symm y)) (D.symm v) = v := D.apply_symm_apply v
    exact h2.trans_eq (congrArg
      (fun w => ricci (chartMetric (g s).inner e) y w w) hD)
  obtain ⟨f₁, hf₁, hfle⟩ := hev _ _ _ hfl h.flow.ordConnected h.flow.nontrivial s hs' y hy
  obtain ⟨P₁, hP₁, hPle⟩ := ThreeDim.exists_hasDerivWithinAt_tfSq_le hfl h.flow.ordConnected
    h.flow.nontrivial hs' hy hric
  rw [huniq.eq_deriv _ hf' hf₁, huniq.eq_deriv _ hh' hP₁]
  have hF0 : 0 ≤ Coord.derivSq (chartMetric (g s).inner e) 1 y := Coord.compSq_nonneg hm hy _
  have he0 : 0 ≤ Coord.compSq (chartMetric (g s).inner e)
      (Coord.cov (chartMetric (g s).inner e) (Coord.tfRic (chartMetric (g s).inner e))) y :=
    Coord.compSq_nonneg hm hy _
  have hP0 : 0 ≤ Coord.tfSq (chartMetric (g s).inner e) y := Coord.compSq_nonneg hm hy _
  have hsum : ∀ G : ℕ → ℝ, ∑ i ∈ Finset.Ico 1 1, G i = 0 := fun G => by simp
  rw [hsum, mul_zero, add_zero] at hfle
  rw [show (3 : ℝ) - d - 1 = 2 - d by ring]
  refine hb _ _ y _ f₁ P₁ r' _ hm hy (Coord.contDiffOn_derivSq hm 1) hR hF0 he0 hP hr ?_ ?_ ?_ ?_
    hlap
  · have h2 : 0 ≤ Coord.derivSq (chartMetric (g s).inner e) (1 + 1) y :=
      Coord.compSq_nonneg hm hy _
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm hc) hF0
    have h4 : c * C₀ ≤ C₁ := by linarith
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hR0) hF0
    linarith
  · have h2 := ThreeDim.derivSq_one_le hm hy
    have h3 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C₁ - 4) hR0) hP0
    linarith
  · have h2 := Coord.gradInner_scal_le_derivSq_one hm hy
    have h3 : (81 : ℝ) * Coord.derivSq (chartMetric (g s).inner e) 1 y ≤
        C₁ * Coord.derivSq (chartMetric (g s).inner e) 1 y :=
      mul_le_mul_of_nonneg_right (by linarith) hF0
    norm_num at h2
    linarith
  · have h2 := Coord.gradInner_tfSq_le hm hy
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ C₁ by linarith) hP0)
      (le_add_of_nonneg_left hF0) he0 (mul_nonneg (by linarith) hP0)
    exact h2.trans h3

/-- **The step to a higher derivative**: bounds in the orders `1, …, j` give one in the order
`j + 1`. -/
theorem IsPinchedFlow.exists_derivSq_succ_le (h : IsPinchedFlow g T ρ d C) {j : ℕ} (hj : 1 ≤ j)
    {D : ℝ} (hD : 0 ≤ D) (hind : ∀ i, 1 ≤ i → i ≤ j → ∀ t ∈ Set.Ico 0 T, ∀ x,
      derivSq (g t) i x ≤ D * scal (g t) x ^ ((i : ℝ) + 2 - d)) :
    ∃ C', 0 ≤ C' ∧ ∀ t ∈ Set.Ico 0 T, ∀ x,
      derivSq (g t) (j + 1) x ≤ C' * scal (g t) x ^ ((j : ℝ) + 3 - d) := by
  obtain ⟨c, hc, hev⟩ := Coord.exists_heat_derivSq_split 3 (k := j + 1) (by omega)
  obtain ⟨c', hc', hev'⟩ := Coord.exists_heat_derivSq_split 3 hj
  obtain ⟨C₀, hC₀, hCdef⟩ : ∃ C₀, 0 ≤ C₀ ∧ C₀ = max C 0 := ⟨_, le_max_right _ _, rfl⟩
  have hρd : 0 < ρ ^ (-(d / 2)) := Real.rpow_pos_of_pos h.rho_pos _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = c * C₀ + c * ((j + 1 : ℕ) * D) + c' * C₀ * D +
      c' * (D + 1) * ((j : ℝ) * D) * ρ ^ (-(d / 2)) + 81 * D + D + 4 := ⟨_, rfl⟩
  have t1 : 0 ≤ c * C₀ := mul_nonneg hc hC₀
  have t2 : 0 ≤ c * ((j + 1 : ℕ) * D) := by positivity
  have t3 : 0 ≤ c' * C₀ * D := by positivity
  have t4 : 0 ≤ c' * (D + 1) * ((j : ℝ) * D) * ρ ^ (-(d / 2)) := by positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨N, A, B, hN, hA, hb⟩ := Coord.exists_bound_succ_rate (C := C₁) (C₀ := C₀)
    (p := (j : ℝ) + 3 - d) h.rho_pos h.exponent_pos (by linarith [h.exponent_le]) (by linarith) hC₀
  refine h.exists_le_rpow_of_rate
    (fun e s z => Coord.derivSq (chartMetric (g s).inner e) (j + 1) z)
    (fun e s z => Coord.derivSq (chartMetric (g s).inner e) j z)
    (fun e he => (h.flow.isMetricFamilyOn_chart he).contDiffOn_derivSq (j + 1))
    (fun e he => (h.flow.isMetricFamilyOn_chart he).contDiffOn_derivSq j)
    (fun e he s _ z hz => derivSq_eq (g s) he hz (j + 1))
    (fun e he s _ z hz => derivSq_eq (g s) he hz j)
    (fun s _ z => derivSq_nonneg (g s) j z)
    (N := N) (A := A) (K := 0) (B := B) (p := (j : ℝ) + 3 - d) hN hA le_rfl
    (by linarith [h.exponent_le]) ?_
  intro e he s hs y hy f' h' r' hf' hh' hr hlap
  have hs' : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self hs
  have hfl := h.flow.isFlowOn_chart he
  have hm : IsMetricOn (chartMetric (g s).inner e) e.target := isMetricOn_chartMetric (g s) he
  have huniq := (h.flow.isMetricFamilyOn_chart he).uniqueDiffWithinAt hs'
  have hR := scal_chart_ge h he hs' hy
  have hR0 := h.rho_pos.trans_le hR
  set R := Coord.scal (chartMetric (g s).inner e) y with hRdef
  have hRm := sqrt_curvatureNormSq_chart_le h he hs' hy
  rw [Coord.curvatureNormSq_eq_derivSq_zero hm hy, ← hCdef, ← hRdef] at hRm
  have hP := tfSq_chart_le h he hs' hy
  rw [← hCdef] at hP
  have hlow : ∀ i, 1 ≤ i → i ≤ j →
      Coord.derivSq (chartMetric (g s).inner e) i y ≤ D * R ^ ((i : ℝ) + 2 - d) := by
    intro i h1 h2
    have := hind i h1 h2 s hs' (e.symm y)
    rwa [derivSq_eq (g s) he (e.map_target hy), scal_eq (g s) he (e.map_target hy),
      e.right_inv hy, ← hRdef] at this
  obtain ⟨f₁, hf₁, hfle⟩ := hev _ _ _ hfl h.flow.ordConnected h.flow.nontrivial s hs' y hy
  obtain ⟨h₁, hh₁, hhle⟩ := hev' _ _ _ hfl h.flow.ordConnected h.flow.nontrivial s hs' y hy
  rw [huniq.eq_deriv _ hf' hf₁, huniq.eq_deriv _ hh' hh₁]
  set f : ℕ → ℝ := fun i => Coord.derivSq (chartMetric (g s).inner e) i y
  have hf0 : ∀ i, 0 ≤ f i := fun i => Coord.compSq_nonneg hm hy _
  have hRd := Real.rpow_nonneg hR0.le
  have hHle : f j ≤ D * R ^ ((j : ℝ) + 3 - d - 1) :=
    (hlow j hj le_rfl).trans_eq (by ring_nf)
  simp only [add_zero] at hlap ⊢
  refine hb _ _ y _ _ f₁ h₁ r' hm hy (Coord.contDiffOn_derivSq hm (j + 1))
    (Coord.contDiffOn_derivSq hm j) hR (hf0 _) (hf0 _) ?_ hP hr ?_ ?_ ?_ ?_ hlap
  · exact hHle.trans (mul_le_mul_of_nonneg_right (by linarith) (hRd _))
  · have hsum := PositiveRicci.sum_sqrt_mul_sqrt_le (f := f) (m := j + 1) (d := d) hR0 hD
      (fun i h1 h2 => hlow i h1 (by omega))
    rw [show (((j + 1 : ℕ) : ℝ) + 4 - 2 * d) / 2 = ((j : ℝ) + 3 - d + 2 - d) / 2 by
      push_cast; ring] at hsum
    have h2 := hf0 (j + 1 + 1)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm hc) (hf0 (j + 1))
    have h4 : c * C₀ ≤ C₁ := by linarith
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hR0.le) (hf0 (j + 1))
    have h6 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hc (Real.sqrt_nonneg (f (j + 1))))
    have h7 : c * ((j + 1 : ℕ) * D) ≤ C₁ := by linarith
    have h8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (f (j + 1))))
      (hRd (((j : ℝ) + 3 - d + 2 - d) / 2))
    simp only [f] at h2 h3 h5 h6 h8
    linarith
  · have hsum := PositiveRicci.sum_sqrt_mul_sqrt_le (f := f) (m := j) (d := d) hR0 hD
      (fun i h1 h2 => hlow i h1 h2.le)
    have hsqrt : √(f j) ≤ (D + 1) * R ^ (((j : ℝ) + 2 - d) / 2) := by
      refine (Real.sqrt_le_sqrt (hlow j hj le_rfl)).trans ?_
      rw [Real.sqrt_mul hD, Real.sqrt_eq_rpow (R ^ _), ← Real.rpow_mul hR0.le, mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (hRd _)
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    have hpow : R ^ (((j : ℝ) + 2 - d) / 2) * R ^ (((j : ℝ) + 4 - 2 * d) / 2) ≤
        ρ ^ (-(d / 2)) * R ^ ((j : ℝ) + 3 - d) := by
      rw [← Real.rpow_add hR0]
      have := PositiveRicci.rpow_le_const_mul h.rho_pos hR (s := (j : ℝ) + 3 - d - d / 2)
        (t := (j : ℝ) + 3 - d) (by linarith [h.exponent_pos])
      convert this using 2 <;> ring_nf
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hRm hc') (hlow j hj le_rfl) (hf0 j)
      (mul_nonneg hc' (mul_nonneg hC₀ hR0.le))
    have e1 : R * R ^ ((j : ℝ) + 2 - d) = R ^ ((j : ℝ) + 3 - d) := by
      rw [show (j : ℝ) + 3 - d = 1 + ((j : ℝ) + 2 - d) by ring, Real.rpow_add hR0, Real.rpow_one]
    have h4 : c' * √(f j) * ∑ i ∈ Finset.Ico 1 j, √(f i) * √(f (j - i)) ≤
        c' * (D + 1) * ((j : ℝ) * D) * (ρ ^ (-(d / 2)) * R ^ ((j : ℝ) + 3 - d)) := by
      have hs0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, √(f i) * √(f (j - i)) :=
        Finset.sum_nonneg fun i _ => by positivity
      calc c' * √(f j) * ∑ i ∈ Finset.Ico 1 j, √(f i) * √(f (j - i))
          ≤ c' * ((D + 1) * R ^ (((j : ℝ) + 2 - d) / 2)) *
              ((j : ℝ) * D * R ^ (((j : ℝ) + 4 - 2 * d) / 2)) := by
            gcongr
        _ = c' * (D + 1) * ((j : ℝ) * D) *
              (R ^ (((j : ℝ) + 2 - d) / 2) * R ^ (((j : ℝ) + 4 - 2 * d) / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have h5 : c' * C₀ * D * R ^ ((j : ℝ) + 3 - d) +
        c' * (D + 1) * ((j : ℝ) * D) * (ρ ^ (-(d / 2)) * R ^ ((j : ℝ) + 3 - d)) ≤
          C₁ * R ^ ((j : ℝ) + 3 - d) := by
      have := mul_le_mul_of_nonneg_right (show c' * C₀ * D +
        c' * (D + 1) * ((j : ℝ) * D) * ρ ^ (-(d / 2)) ≤ C₁ by linarith) (hRd ((j : ℝ) + 3 - d))
      linarith
    have e2 : c' * (C₀ * R) * (D * R ^ ((j : ℝ) + 2 - d)) =
        c' * C₀ * D * R ^ ((j : ℝ) + 3 - d) := by rw [← e1]; ring
    simp only [f] at h3 h4
    linarith
  · refine (Coord.gradInner_scal_le_derivSq_one hm hy).trans ?_
    have h1 := hlow 1 le_rfl hj
    rw [show ((1 : ℕ) : ℝ) + 2 - d = 3 - d by norm_num] at h1
    norm_num
    have := mul_le_mul_of_nonneg_right (show 81 * D ≤ C₁ by linarith) (hRd (3 - d))
    linarith
  · refine (Coord.gradInner_derivSq_le hm hy j).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hf0 j))
      (hf0 (j + 1))

/-- **The derivatives of curvature of a pinched flow**: `|∇^k Rm|² ≤ C' R ^ (k + 2 - d)` for every
`k ≥ 1`. -/
theorem IsPinchedFlow.exists_derivSq_le (h : IsPinchedFlow g T ρ d C) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C', ∀ t ∈ Set.Ico 0 T, ∀ x,
      derivSq (g t) k x ≤ C' * scal (g t) x ^ ((k : ℝ) + 2 - d) := by
  suffices ∃ D, 0 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ k → ∀ t ∈ Set.Ico 0 T, ∀ x,
      derivSq (g t) i x ≤ D * scal (g t) x ^ ((i : ℝ) + 2 - d) by
    obtain ⟨D, -, hD⟩ := this
    exact ⟨D, hD k hk le_rfl⟩
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨D, hD0, hD⟩ := h.exists_derivSq_one_le
    refine ⟨D, hD0, fun i h1 h2 t ht x => ?_⟩
    obtain rfl : i = 1 := le_antisymm h2 h1
    exact (hD t ht x).trans_eq (by norm_num)
  | succ j hj ih =>
    obtain ⟨D, hD0, hD⟩ := ih
    obtain ⟨D', hD'0, hD'⟩ := h.exists_derivSq_succ_le hj hD0 hD
    refine ⟨max D D', hD0.trans (le_max_left _ _), fun i h1 h2 t ht x => ?_⟩
    have hnn : 0 ≤ scal (g t) x ^ ((i : ℝ) + 2 - d) :=
      Real.rpow_nonneg (h.rho_pos.le.trans (h.rho_le_scal t ht x)) _
    rcases Nat.lt_or_ge i (j + 1) with h3 | h3
    · exact (hD i h1 (by omega) t ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    · obtain rfl : i = j + 1 := le_antisymm h2 h3
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
      exact (hD' t ht x).trans_eq (by push_cast; ring_nf)

end Global

end Riemannian
