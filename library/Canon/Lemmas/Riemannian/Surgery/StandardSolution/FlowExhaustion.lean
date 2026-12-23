/-
Gradient and Laplacian of a fixed function along a flow with bounded curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Surgery.Compactness.MetricBound

/-!
# A fixed function along a flow

If a function `f` has `|df(v)|² ≤ S g(v, v)` and `|∇²f(v, v)| ≤ B g(v, v)` for the metric at time
`0`, and `|Ric|`, `|∇Ric|` are bounded on `[0, τ]`, then `|∇f|²` and `|Δf|` are bounded on `[0, τ]`
by constants that depend on `S`, `B`, `τ` and these bounds alone.

* `Riemannian.Coord.sum_hess_eq`: the Hessian evaluated on a vector.
* `Riemannian.Coord.gradInner_self_le`, `abs_lap_le`: the bounds at one time.
* `Riemannian.Coord.abs_sum_gammaRate_le`: the rate of change of the Hessian of a function.
* `Riemannian.Coord.IsFlowOn.gradInner_le_and_abs_lap_le`: the bounds along the flow.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f : Space n → ℝ}

/-- The Hessian of `f` on a vector: `D²f(v, v) - df(Γ(v, v))`. -/
theorem sum_hess_eq (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) (v : Space n) :
    ∑ i, ∑ j, v i * v j * hess g f i j y =
      fderiv ℝ (fderiv ℝ f) y v v - fderiv ℝ f y (christoffel g y v v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.fderiv_of_isOpen (m := ∞) hg.isOpen (by simp)).contDiffAt
      (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hp : ∀ i j, pd i (pd j f) y = fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := fun i j => by
    show fderiv ℝ (fun z => fderiv ℝ f z (vec j)) y (vec i) = _
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (vec j) y)).fderiv]
    simp
  have h1 : fderiv ℝ (fderiv ℝ f) y v v =
      ∑ i, ∑ j, v i * v j * fderiv ℝ (fderiv ℝ f) y (vec i) (vec j) := by
    conv_lhs => rw [← sum_smul_vec v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hs : ∀ k, christoffel g y v v k = ∑ i, ∑ j, v i * v j * gamma g k i j y := fun k => by
    rw [← christoffelCLM_apply]
    conv_lhs => rw [← sum_smul_vec v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, christoffelCLM_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, gamma]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1, fderiv_apply_eq_sum f y (christoffel g y v v), hs, hess, cov1, hp,
    Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- The gradient `∑ g^{lk} ∂_k f` of `f` as a vector of coordinates. -/
theorem exists_gradient (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    ∃ w : Space n, (∀ l, w l = ∑ k, ginv g l k y * pd k f y) ∧
      g y w w = gradInner g f f y ∧ fderiv ℝ f y w = gradInner g f f y := by
  refine ⟨WithLp.toLp 2 fun l => ∑ k, ginv g l k y * pd k f y, fun l => rfl, ?_, ?_⟩
  · have hv : ∀ j, g y (vec j) (WithLp.toLp 2 fun l => ∑ k, ginv g l k y * pd k f y) =
        pd j f y := fun j => by
      conv_lhs => rw [← sum_smul_vec (WithLp.toLp 2 fun l => ∑ k, ginv g l k y * pd k f y)]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc ∑ k, ∑ l, ginv g l k y * pd k f y * g y (vec j) (vec l)
          = ∑ k, (∑ l, gram g y j l * ginv g l k y) * pd k f y := by
            simp only [Finset.sum_mul, gram, Matrix.of_apply]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = pd j f y := by simp [sum_gram_mul_ginv hg hy]
    rw [apply_eq_sum_vec g y]
    simp only [hv, gradInner, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [fderiv_apply_eq_sum]
    simp only [gradInner, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- A bound of the differential against the metric bounds `|∇f|²`. -/
theorem gradInner_self_le (hg : IsMetricOn g U) (hy : y ∈ U) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ v, fderiv ℝ f y v ^ 2 ≤ S * g y v v) : gradInner g f f y ≤ S := by
  obtain ⟨w, -, h1, h2⟩ := exists_gradient hg hy f
  have := h w
  rw [h1, h2] at this
  rcases (gradInner_self_nonneg hg hy f).eq_or_lt with h0 | h0
  · exact h0 ▸ hS
  · exact le_of_mul_le_mul_right (by linarith) h0

/-- A bound of the Hessian on vectors bounds the Laplacian. -/
theorem abs_lap_le (hg : IsMetricOn g U) (hy : y ∈ U) {B : ℝ}
    (h : ∀ v : Space n, |∑ i, ∑ j, v i * v j * hess g f i j y| ≤ B * g y v v) :
    |lap g f y| ≤ n * B := by
  obtain ⟨E, -, hE, -, -⟩ := exists_frame hg hy
  set w : Fin n → Space n := fun p => ∑ i, E i p • vec i with hw
  have hwi : ∀ p i, w p i = E i p := fun p i => by simp [hw, vec, Pi.single_apply]
  have hlap : lap g f y = ∑ p, ∑ i, ∑ j, w p i * w p j * hess g f i j y := by
    rw [lap, sum_frame hE]
    simp only [hwi, Finset.mul_sum, mul_assoc]
  have htr : ∑ p, g y (w p) (w p) = n := by
    rw [← sum_frame_bilin hE (g y) vec vec]
    calc ∑ i, ∑ j, ginv g i j y * g y (vec i) (vec j)
        = ∑ i, ∑ j, ginv g i j y * gram g y j i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [gram_symm hg y j i]; rfl
      _ = n := by simp [sum_ginv_mul_gram hg hy]
  rw [hlap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h (w p)).trans ?_)
  rw [← Finset.mul_sum, htr, mul_comm]

/-- The rate of change of the Hessian of a fixed function is bounded by `|∇Ric| |∇f|`. -/
theorem abs_sum_gammaRate_le (hg : IsMetricOn g U) (hy : y ∈ U) {K S : ℝ}
    (hK : compSq g (covIter g 1 (ricComp g)) y ≤ K) (hS : gradInner g f f y ≤ S) (v : Space n) :
    |∑ i, ∑ j, v i * v j * ∑ k, gammaRate g k i j y * pd k f y| ≤ 3 * √(K * S) * g y v v := by
  obtain ⟨w, hw, hww, -⟩ := exists_gradient hg hy f
  have hv0 : 0 ≤ g y v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hg.pos y hy v hv).le
  have key : ∀ u : Fin 3 → Space n, g y (u 0) (u 0) * g y (u 1) (u 1) * g y (u 2) (u 2) =
      g y v v ^ 2 * gradInner g f f y →
      |∑ i, ∑ j, ∑ l, u 0 i * u 1 j * u 2 l * cov2 g (ric g) i j l y| ≤
        √(K * S) * g y v v := fun u hu => by
    have h := sq_sum_le hg hy (cov g (ricComp g)) u
    rw [Fin.prod_univ_three, hu] at h
    have e : ∑ I : Fin 3 → Fin n, (∏ s, u s (I s)) * cov g (ricComp g) I y =
        ∑ i, ∑ j, ∑ l, u 0 i * u 1 j * u 2 l * cov2 g (ric g) i j l y := by
      simp only [← cov_ricComp_apply, ← Fintype.sum_prod_type']
      have hI : ∀ I : Fin 3 → Fin n, ![I 0, I 1, I 2] = I := fun I => by
        funext s; fin_cases s <;> rfl
      refine Fintype.sum_equiv (⟨fun I => (I 0, I 1, I 2), fun q => ![q.1, q.2.1, q.2.2], hI,
        fun q => rfl⟩ : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n) _ _ fun I => ?_
      simp only [Fin.prod_univ_three]
      exact (by rw [hI I] : u 0 (I 0) * u 1 (I 1) * u 2 (I 2) * cov g (ricComp g) I y =
        u 0 (I 0) * u 1 (I 1) * u 2 (I 2) * cov g (ricComp g) ![I 0, I 1, I 2] y)
    rw [e] at h
    refine (Real.abs_le_sqrt (h.trans (mul_le_mul hK (mul_le_mul_of_nonneg_left hS (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (gradInner_self_nonneg hg hy f))
      ((compSq_nonneg hg hy _).trans hK)))).trans (le_of_eq ?_)
    rw [show K * (g y v v ^ 2 * S) = g y v v ^ 2 * (K * S) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv0, mul_comm]
  have e : ∑ i, ∑ j, v i * v j * ∑ k, gammaRate g k i j y * pd k f y =
      -(∑ i, ∑ j, ∑ l, v i * v j * w l * cov2 g (ric g) i j l y) -
        (∑ i, ∑ j, ∑ l, v i * v j * w l * cov2 g (ric g) i j l y) +
        ∑ i, ∑ j, ∑ l, w i * v j * v l * cov2 g (ric g) i j l y := by
    have e1 : ∀ i j, ∑ k, gammaRate g k i j y * pd k f y =
        ∑ l, w l * gammaRateLower g i j l y := fun i j => by
      simp only [gammaRate, hw, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [ginv_symm hg y l k]
      ring
    have e2 : ∑ i, ∑ j, ∑ l, v i * v j * w l * cov2 g (ric g) i j l y =
        ∑ i, ∑ j, ∑ l, v i * v j * w l * cov2 g (ric g) j i l y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
    have e3 : ∑ i, ∑ j, ∑ l, v i * v j * w l * cov2 g (ric g) l i j y =
        ∑ i, ∑ j, ∑ l, w i * v j * v l * cov2 g (ric g) i j l y := by
      conv_lhs => rw [Finset.sum_comm_cycle]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
    simp only [e1, gammaRateLower, Finset.mul_sum, neg_sub, mul_sub, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc]
    linarith [e2, e3]
  have h1 := key ![v, v, w] (by show g y v v * g y v v * g y w w = _; rw [hww]; ring)
  have h2 := key ![w, v, v] (by show g y w w * g y v v * g y v v = _; rw [hww]; ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h1 h2
  rw [e]
  exact abs_le.2 ⟨by linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).1],
    by linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).2]⟩

/-- **A fixed function along a flow.** Bounds at time `0` and bounds of `|Ric|`, `|∇Ric|` on
`[0, τ]` bound `|∇f|²` and `|Δf|` there. -/
theorem IsFlowOn.gradInner_le_and_abs_lap_le
    {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hG : IsFlowOn G (Icc 0 τ) U) {S B K₀ K₁ : ℝ} (hS : 0 ≤ S)
    (hB : 0 ≤ B) (hy : y ∈ U) (hf1 : ∀ v, fderiv ℝ f y v ^ 2 ≤ S * G 0 y v v)
    (hf2 : ∀ v : Space n, |∑ i, ∑ j, v i * v j * hess (G 0) f i j y| ≤ B * G 0 y v v)
    (h0 : ∀ t ∈ Icc 0 τ, compSq (G t) (ricComp (G t)) y ≤ K₀)
    (h1 : ∀ t ∈ Icc 0 τ, compSq (G t) (covIter (G t) 1 (ricComp (G t))) y ≤ K₁)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    gradInner (G t) f f y ≤ S * Real.exp (2 * √K₀ * τ) ∧
      |lap (G t) f y| ≤ n * ((B + 3 * √(K₁ * (S * Real.exp (2 * √K₀ * τ))) *
        Real.exp (2 * √K₀ * τ) * τ) * Real.exp (2 * √K₀ * τ)) := by
  set e := Real.exp (2 * √K₀ * τ) with he
  have hcmp : ∀ r ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, ∀ v, G s y v v ≤ e * G r y v v := fun r hr s hs v => by
    refine (hG.apply_le_exp_mul subset_rfl hy h0 hr hs v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
        (by positivity))) ?_)
    · exact abs_sub_le_iff.2 ⟨by linarith [hs.2, hr.1], by linarith [hs.1, hr.2]⟩
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((hG.isMetricOn r).pos y hy v hv).le
  have h00 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ.le
  have hgrad : ∀ r ∈ Icc 0 τ, gradInner (G r) f f y ≤ S * e := fun r hr =>
    gradInner_self_le (hG.isMetricOn r) hy (by positivity) fun v => (hf1 v).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcmp r hr 0 h00 v) hS)
  refine ⟨hgrad t ht, abs_lap_le (hG.isMetricOn t) hy fun v => ?_⟩
  have hIcc : (Icc (0 : ℝ) τ).Nontrivial :=
    nontrivial_of_mem_mem_ne h00 (right_mem_Icc.2 hτ.le) hτ.ne
  set q : ℝ → ℝ := fun r => ∑ i, ∑ j, v i * v j * hess (G r) f i j y with hq
  have hd : ∀ r ∈ Icc 0 τ, HasDerivWithinAt q
      (-∑ i, ∑ j, v i * v j * ∑ k, gammaRate (G r) k i j y * pd k f y) (Icc 0 τ) r := by
    intro r hr
    rw [← Finset.sum_neg_distrib]
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine HasDerivWithinAt.fun_sum fun j _ => ?_
    rw [← mul_neg]
    exact (((HasDerivWithinAt.fun_sum fun k _ =>
      (hG.hasDerivWithinAt_gamma ordConnected_Icc hIcc hr hy k i j).mul_const (pd k f y))).const_sub
        (pd i (pd j f) y)).const_mul (v i * v j)
  have hv0 : ∀ r, 0 ≤ G r y v v := fun r => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((hG.isMetricOn r).pos y hy v hv).le
  have hlip := SmoothLimit.norm_sub_le_of_hasDerivAt_interior (f := q) (C :=
      3 * √(K₁ * (S * e)) * (e * G 0 y v v)) hτ
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (fun r hr => by
      rw [Real.norm_eq_abs, abs_neg]
      exact (abs_sum_gammaRate_le (hG.isMetricOn r) hy (h1 r (Ioo_subset_Icc_self hr))
        (hgrad r (Ioo_subset_Icc_self hr)) v).trans (mul_le_mul_of_nonneg_left
          (hcmp 0 h00 r (Ioo_subset_Icc_self hr) v) (by positivity))) h00 ht
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hlip
  have hτt : 3 * √(K₁ * (S * e)) * (e * G 0 y v v) * t ≤
      3 * √(K₁ * (S * e)) * (e * G 0 y v v) * τ :=
    mul_le_mul_of_nonneg_left ht.2 (by have := hv0 0; positivity)
  calc |q t| ≤ |q 0| + |q t - q 0| := by
        have := abs_add_le (q 0) (q t - q 0)
        rwa [add_sub_cancel] at this
    _ ≤ (B + 3 * √(K₁ * (S * e)) * e * τ) * G 0 y v v := by linarith [hf2 v, hlip, hτt]
    _ ≤ (B + 3 * √(K₁ * (S * e)) * e * τ) * (e * G t y v v) :=
        mul_le_mul_of_nonneg_left (hcmp t ht 0 h00 v) (by positivity)
    _ = _ := by ring

end Riemannian.Coord
