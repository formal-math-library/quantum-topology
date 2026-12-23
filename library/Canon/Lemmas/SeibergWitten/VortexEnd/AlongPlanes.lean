/-
Derivatives of solutions of the curvature equation along planes.
-/
import Canon.Lemmas.Analysis.LaplacianAlong
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPotential

/-!
# Solutions along planes

Let the zeros of a polynomial in one variable move slowly with a parameter in the plane. We consider
a function on the product that satisfies the curvature equation and is close to the potentials of
the single vortices. Let a complex line be given at each point, and let these lines be nearly
constant and near the zeros nearly tangent to them. Then the solution changes slowly along the
lines.

## Main results

* `SeibergWitten.VortexEnd.exists_abs_fderiv_apply_le`: derivatives along a vector field.
* `SeibergWitten.VortexEnd.exists_abs_fderiv_slope_le`: derivatives along complex lines.
-/

open Complex Filter InnerProductSpace Laplacian Metric Module SeibergWitten.PlaneVortex Topology
open WithLp
open scoped ContDiff

namespace SeibergWitten.VortexEnd

variable {κ : ℝ}

/-- The equation for the derivative of a solution along a vector field. -/
theorem abs_laplacian_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hκ : 0 < κ) {P : E → ℂ} {f : E → ℝ} {v : E → E} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) {q : E} (hP : DifferentiableAt ℝ P q)
    (hΔ : Δ f =ᶠ[𝓝 q] fun p => κ * (‖P p‖ ^ 2 * Real.exp (2 * f p) - 1)) {N M η : ℝ} (hN : 0 ≤ N)
    (h1 : ‖fderiv ℝ f q‖ ≤ N) (h2 : ‖iteratedFDeriv ℝ 2 f q‖ ≤ N) (h3 : ‖fderiv ℝ v q‖ ≤ η)
    (h4 : ‖iteratedFDeriv ℝ 2 v q‖ ≤ η) (h5 : Real.exp (f q) * ‖fderiv ℝ P q (v q)‖ ≤ η)
    (h6 : ‖P q‖ * Real.exp (f q) ≤ M) :
    |Δ (fun y => fderiv ℝ f y (v y)) q -
      2 * κ * (‖P q‖ ^ 2 * Real.exp (2 * f q)) * fderiv ℝ f q (v q)| ≤
        (finrank ℝ E * (3 * N) + 2 * κ * M) * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans h3
  have hM : 0 ≤ M := le_trans (by positivity) h6
  have h7 := LaplacianDecay.abs_laplacian_fderiv_apply_sub_le (contDiff_infty.1 hf 3)
    (contDiff_infty.1 hv 2) q
  have hfq := (contDiff_infty.1 hf 1).differentiable one_ne_zero q
  have h8 : fderiv ℝ (Δ f) q (v q) =
      κ * (‖P q‖ ^ 2 * (Real.exp (2 * f q) * (2 * fderiv ℝ f q (v q))) +
        Real.exp (2 * f q) * (2 * inner ℝ (P q) (fderiv ℝ P q (v q)))) := by
    rw [hΔ.fderiv_eq, (((hP.hasFDerivAt.norm_sq.fun_mul (hfq.hasFDerivAt.const_mul 2).exp).sub_const
      1).const_mul κ).fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, two_smul]
    ring
  have h9 : |κ * (Real.exp (2 * f q) * (2 * inner ℝ (P q) (fderiv ℝ P q (v q))))| ≤
      2 * κ * M * η := by
    have h10 : Real.exp (2 * f q) = Real.exp (f q) * Real.exp (f q) := by
      rw [two_mul, Real.exp_add]
    have h11 := abs_real_inner_le_norm (P q) (fderiv ℝ P q (v q))
    rw [h10, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos (Real.exp_pos _),
      abs_two]
    calc _ ≤ κ * (Real.exp (f q) * Real.exp (f q) * (2 * (‖P q‖ * ‖fderiv ℝ P q (v q)‖))) := by
          gcongr
      _ = 2 * κ * ((‖P q‖ * Real.exp (f q)) * (Real.exp (f q) * ‖fderiv ℝ P q (v q)‖)) := by ring
      _ ≤ 2 * κ * (M * η) := by gcongr
      _ = 2 * κ * M * η := by ring
  have h10 : ‖fderiv ℝ f q‖ * ‖iteratedFDeriv ℝ 2 v q‖ +
      2 * (‖iteratedFDeriv ℝ 2 f q‖ * ‖fderiv ℝ v q‖) ≤ 3 * N * η := by
    calc _ ≤ N * η + 2 * (N * η) := by gcongr
      _ = 3 * N * η := by ring
  have h11 := h7.trans (mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg _))
  rw [h8] at h11
  rw [abs_le] at h9 h11 ⊢
  constructor <;> linarith

/-- **A solution changes slowly** along a vector field that is nearly constant and nearly tangent to
the zeros. -/
theorem exists_abs_fderiv_apply_le (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ N : ℝ, 0 ≤ N →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : Fin m → ℂ → ℂ} {f : WithLp 2 (ℂ × ℂ) → ℝ}
      {v : WithLp 2 (ℂ × ℂ) → WithLp 2 (ℂ × ℂ)} {U : Set (WithLp 2 (ℂ × ℂ))} {x : WithLp 2 (ℂ × ℂ)}
      {R η : ℝ}, IsSlow (fun _ => δ₀) 2 A → ContDiff ℝ ∞ f → ContDiff ℝ ∞ v → IsOpen U →
        closedBall x (R + 1) ⊆ U → 0 < R → 0 ≤ η →
          (∀ q ∈ U, Δ f q = κ * (‖∏ i, (q.snd - A i q.fst)‖ ^ 2 * Real.exp (2 * f q) - 1) ∧
            |f q - familyPotential κ A (ofLp q)| ≤ 1) →
          (∀ q ∈ U, ‖fderiv ℝ f q‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 f q‖ ≤ N ∧ ‖v q‖ ≤ 2 ∧
            ‖fderiv ℝ v q‖ ≤ η ∧ ‖iteratedFDeriv ℝ 2 v q‖ ≤ η ∧ Real.exp (f q) *
              ‖fderiv ℝ (fun p : WithLp 2 (ℂ × ℂ) => ∏ i, (p.snd - A i p.fst)) q (v q)‖ ≤ η) →
            |fderiv ℝ f x (v x)| ≤ C * (η + Real.exp (-(c * R))) ∧
              ‖fderiv ℝ (fun q => fderiv ℝ f q (v q)) x‖ ≤ C * (η + Real.exp (-(c * R))) := by
  obtain ⟨δ₀, hδ₀, -, hB⟩ := exists_slow_barrier ℂ hκ m
  obtain ⟨B, hB⟩ := hB (2 * κ * Real.exp (-2)) (by positivity)
  obtain ⟨c, C₀, hc, hC₀, hle⟩ := LaplacianDecay.exists_le_of_barrier (WithLp 2 (ℂ × ℂ)) B
  refine ⟨δ₀, hδ₀, fun N hN => ?_⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = finrank ℝ (WithLp 2 (ℂ × ℂ)) * (3 * N) + 2 * κ * Real.exp 1 :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₀ * (C₁ + 2 * N) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]
    positivity
  refine ⟨c, C₂ + (finrank ℝ (WithLp 2 (ℂ × ℂ)) * C₂ + (2 * κ * Real.exp 1 ^ 2 * C₂ + C₁) / 2), hc,
    by positivity, fun {A f v U x R η} hA hf hv hU hx hR hη hfU hv' => ?_⟩
  obtain ⟨b, hb, hbB, hbΔ⟩ := hB hA
  obtain ⟨P, hPd⟩ : ∃ P : WithLp 2 (ℂ × ℂ) → ℂ, P = fun p => ∏ i, (p.snd - A i p.fst) := ⟨_, rfl⟩
  have hP : ContDiff ℝ ∞ P := by
    rw [hPd]
    exact contDiff_prod fun i _ => (contDiff_snd.comp contDiff_ofLp).sub
      ((hA.contDiff i).comp (contDiff_fst.comp contDiff_ofLp))
  have hPf (q) (hq : q ∈ U) : ‖P q‖ * Real.exp (f q) ≤ Real.exp 1 ∧
      Real.exp (-2) * (‖P q‖ ^ 2 * Real.exp (2 * familyPotential κ A (ofLp q))) ≤
        ‖P q‖ ^ 2 * Real.exp (2 * f q) := by
    have h1 := abs_le.1 (hfU q hq).2
    have h2 : ‖P q‖ ^ 2 * Real.exp (2 * familyPotential κ A (ofLp q)) ≤ 1 := by
      rw [hPd]
      exact norm_sq_mul_exp_le_one hκ (fun i => A i q.fst) q.snd
    constructor
    · rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      calc _ ≤ ‖P q‖ ^ 2 * (Real.exp (2 * familyPotential κ A (ofLp q)) *
            Real.exp ((2 : ℕ) * 1)) := by
              rw [← Real.exp_add]
              gcongr
              push_cast
              linarith
        _ ≤ 1 * Real.exp ((2 : ℕ) * 1) := by
              rw [← mul_assoc]
              gcongr
        _ = _ := one_mul _
    · rw [mul_left_comm, ← Real.exp_add]
      gcongr
      linarith
  have hΔ (q) (hq : q ∈ U) : Δ f =ᶠ[𝓝 q] fun p => κ * (‖P p‖ ^ 2 * Real.exp (2 * f p) - 1) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    rw [(hfU p hp).1, hPd]
  obtain ⟨H, hHd⟩ : ∃ H : WithLp 2 (ℂ × ℂ) → ℝ, H = fun q => fderiv ℝ f q (v q) := ⟨_, rfl⟩
  have hH : ContDiff ℝ ∞ H := by
    rw [hHd]
    exact (hf.fderiv_right (by simp)).clm_apply hv
  have h1 (q) (hq : q ∈ U) :
      |Δ H q - 2 * κ * (‖P q‖ ^ 2 * Real.exp (2 * f q)) * H q| ≤ C₁ * η := by
    rw [hHd, hC₁]
    exact abs_laplacian_fderiv_apply_le hκ hf hv
      ((contDiff_infty.1 hP 1).differentiable one_ne_zero q) (hΔ q hq) hN (hv' q hq).1
      (hv' q hq).2.1 (hv' q hq).2.2.2.1 (hv' q hq).2.2.2.2.1 (hPd ▸ (hv' q hq).2.2.2.2.2)
      (hPf q hq).1
  have h2 (q) (hq : q ∈ U) : |H q| ≤ 2 * N := by
    rw [hHd, mul_comm]
    exact ((fderiv ℝ f q).le_opNorm _).trans (mul_le_mul (hv' q hq).1 (hv' q hq).2.2.1
      (norm_nonneg _) hN)
  -- the derivative is small
  have h3 (y) (hy : y ∈ closedBall x 1) : |H y| ≤ C₂ * (η + Real.exp (-(c * R))) := by
    have hyU : closedBall y R ⊆ U :=
      (closedBall_subset_closedBall' (add_le_add_right (mem_closedBall.1 hy) R)).trans hx
    have h4 (s : ℝ) (hs : |s| = 1) : s * H y ≤ C₀ * (C₁ * η + 2 * N * Real.exp (-(c * R))) := by
      refine hle (u := fun q => s * H q) (contDiff_infty.1 hb 2) hbB
        (fun q => ⟨by positivity, hbΔ q⟩) hR (by positivity) (by positivity)
        (fun q hq => ⟨?_, ?_⟩) fun q hq hq0 => ?_
      · exact (contDiff_const.mul (contDiff_infty.1 hH 2)).contDiffAt
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, hs, one_mul]
        exact h2 q (hyU hq)
      · have hqU := hyU (ball_subset_closedBall hq)
        have h5 : Δ (fun q => s * H q) q = s * Δ H q :=
          laplacian_smul s (contDiff_infty.1 hH 2).contDiffAt
        have h6 := h1 q hqU
        rw [← one_mul |_|, ← hs, ← abs_mul] at h6
        have h7 := mul_le_mul_of_nonneg_right (hPf q hqU).2 (by positivity : 0 ≤ 2 * κ * (s * H q))
        rw [hPd] at h6 h7
        rw [h5]
        have h8 := (abs_le.1 h6).1
        linarith
    have h5 : C₀ * (C₁ * η + 2 * N * Real.exp (-(c * R))) ≤ C₂ * (η + Real.exp (-(c * R))) := by
      have h6 := Real.exp_pos (-(c * R))
      rw [hC₂, mul_assoc C₀]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      linarith [mul_nonneg hC₁0 h6.le, mul_nonneg hN hη]
    refine (abs_le.2 ⟨?_, ?_⟩).trans h5
    · linarith [h4 (-1) (by simp)]
    · linarith [h4 1 (by simp)]
  obtain ⟨M, hM⟩ : ∃ M, M = η + Real.exp (-(c * R)) := ⟨_, rfl⟩
  have hηM : η ≤ M := by
    rw [hM]
    linarith [Real.exp_pos (-(c * R))]
  rw [← hM] at h3 ⊢
  have hM0 : 0 ≤ M := hη.trans hηM
  have h4 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (f := H) (x := x) (M := C₂ * M)
    (N := (2 * κ * Real.exp 1 ^ 2 * C₂ + C₁) * M) one_pos hU
    ((closedBall_subset_closedBall (by linarith)).trans hx) (contDiff_infty.1 hH 2).contDiffOn h3
    fun y hy => by
      have hyU : y ∈ U := hx (closedBall_subset_closedBall (by linarith) hy)
      have h5 : ‖P y‖ ^ 2 * Real.exp (2 * f y) ≤ Real.exp 1 ^ 2 := by
        refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (hPf y hyU).1 2)
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
      have h6 : |2 * κ * (‖P y‖ ^ 2 * Real.exp (2 * f y)) * H y| ≤
          2 * κ * Real.exp 1 ^ 2 * (C₂ * M) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) (h3 y hy) (abs_nonneg _)
          (by positivity)
      have h7 := mul_le_mul_of_nonneg_left hηM hC₁0
      have h8 := (abs_sub_abs_le_abs_sub _ _).trans (h1 y hyU)
      rw [Real.norm_eq_abs]
      linarith
  rw [hHd] at h3 h4
  refine ⟨(h3 x (mem_closedBall_self zero_le_one)).trans (mul_le_mul_of_nonneg_right ?_ hM0),
    h4.trans (le_of_le_of_eq ?_ (add_mul _ _ _).symm)⟩
  · rw [le_add_iff_nonneg_right]
    positivity
  · linarith [mul_nonneg hC₂0 hM0]

/-- The derivative of a polynomial with moving zeros. -/
theorem norm_fderiv_prod_le {m : ℕ} {A : Fin m → ℂ → ℂ} {q v : WithLp 2 (ℂ × ℂ)}
    (hA : ∀ i, DifferentiableAt ℝ (A i) q.fst) {η : ℝ}
    (h : ∀ i, ‖v.snd - fderiv ℝ (A i) q.fst v.fst‖ ≤ η * (1 + ‖q.snd - A i q.fst‖)) :
    ‖fderiv ℝ (fun p : WithLp 2 (ℂ × ℂ) => ∏ i, (p.snd - A i p.fst)) q v‖ ≤
      m * η * ∏ i, (1 + ‖q.snd - A i q.fst‖) := by
  have h1 (i : Fin m) : HasFDerivAt (fun p : WithLp 2 (ℂ × ℂ) => p.snd - A i p.fst)
      (sndL 2 ℝ ℂ ℂ - (fderiv ℝ (A i) q.fst).comp (fstL 2 ℝ ℂ ℂ)) q :=
    (sndL 2 ℝ ℂ ℂ).hasFDerivAt.fun_sub ((hA i).hasFDerivAt.comp q (fstL 2 ℝ ℂ ℂ).hasFDerivAt)
  rw [(HasFDerivAt.finsetProd fun i _ => h1 i).fderiv, _root_.sum_apply, mul_assoc]
  refine (norm_sum_le_of_le (f := fun i => _) _ fun i _ => ?_).trans_eq
    ((Finset.sum_const (η * ∏ i, (1 + ‖q.snd - A i q.fst‖))).trans ?_)
  · change ‖(∏ j ∈ Finset.univ.erase i, (q.snd - A j q.fst)) *
      (v.snd - fderiv ℝ (A i) q.fst v.fst)‖ ≤ _
    rw [norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    calc _ ≤ (∏ j ∈ Finset.univ.erase i, (1 + ‖q.snd - A j q.fst‖)) *
          (η * (1 + ‖q.snd - A i q.fst‖)) := by
            gcongr with j
            · linarith
            · exact h i
      _ = _ := by ring
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **A solution changes slowly along planes** that are nearly constant and nearly tangent to the
zeros. -/
theorem exists_abs_fderiv_slope_le (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ N : ℝ, 0 ≤ N →
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : Fin m → ℂ → ℂ} {f : ℂ × ℂ → ℝ} {s : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
      {β : ℂ} {T R η : ℝ}, IsSlow (fun _ => δ₀) 2 A → ContDiff ℝ ∞ f → ContDiff ℝ ∞ s → ‖β‖ ≤ 1 →
        0 < R → T + (R + 1) < x.1.re → 0 ≤ η →
          (∀ q : ℂ × ℂ, T < q.1.re → Δ (fun c => f (c, q.2)) q.1 + Δ (fun w => f (q.1, w)) q.2 =
              κ * (‖∏ i, (q.2 - A i q.1)‖ ^ 2 * Real.exp (2 * f q) - 1) ∧
            |f q - familyPotential κ A q| ≤ 1 ∧ ‖fderiv ℝ f q‖ ≤ N ∧ ‖iteratedFDeriv ℝ 2 f q‖ ≤ N) →
          (∀ q : ℂ × ℂ, T < q.1.re → ‖s q‖ ≤ 1 ∧ ‖fderiv ℝ s q‖ ≤ η ∧ ‖iteratedFDeriv ℝ 2 s q‖ ≤ η ∧
            ∀ i, ‖β * s q - fderiv ℝ (A i) q.1 β‖ ≤ η * (1 + ‖q.2 - A i q.1‖)) →
            |fderiv ℝ f x (β, β * s x)| ≤ C * (η + Real.exp (-(c * R))) ∧
              ‖fderiv ℝ (fun q => fderiv ℝ f q (β, β * s q)) x‖ ≤
                C * (η + Real.exp (-(c * R))) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_fderiv_apply_le hκ m
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  refine ⟨δ₀, hδ₀, fun N hN => ?_⟩
  obtain ⟨c, C, hc, hC, h⟩ := h N hN
  obtain ⟨K', hK'⟩ : ∃ K', K' = max 1 (m * (Real.exp 1 * K)) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K' := by
    rw [hK']
    exact le_max_left _ _
  refine ⟨c, 2 * (C * K'), hc, by positivity,
    fun {A f s x β T R η} hA hf hs hβ hR hx hη hfT hsT => ?_⟩
  let v (q : WithLp 2 (ℂ × ℂ)) : WithLp 2 (ℂ × ℂ) := toLp 2 (β, β * s (ofLp q))
  have hsL : ContDiff ℝ ∞ fun q : WithLp 2 (ℂ × ℂ) => s (ofLp q) := hs.comp contDiff_ofLp
  -- the derivatives of the vector field
  let L : ℂ →L[ℝ] WithLp 2 (ℂ × ℂ) := ((prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm :
    ℂ × ℂ →L[ℝ] WithLp 2 (ℂ × ℂ)).comp ((ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      (ContinuousLinearMap.mul ℝ ℂ β))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    change ‖toLp 2 ((0 : ℂ), β * z)‖ ≤ _
    rw [prod_norm_eq_of_L2, one_mul]
    change √(‖(0 : ℂ)‖ ^ 2 + ‖β * z‖ ^ 2) ≤ _
    rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hβ
  have hvL : fderiv ℝ v = fderiv ℝ (L ∘ fun q => s (ofLp q)) := by
    have h1 : v = fun q => toLp 2 (β, 0) + (L ∘ fun q => s (ofLp q)) q := funext fun q =>
      WithLp.ofLp_injective 2 (Prod.ext (add_zero β).symm (zero_add _).symm)
    rw [h1]
    exact funext fun q => fderiv_const_add _
  have hv (n : ℕ) (q) :
      ‖iteratedFDeriv ℝ n (fderiv ℝ v) q‖ ≤ ‖iteratedFDeriv ℝ (n + 1) s (ofLp q)‖ := by
    rw [hvL, norm_iteratedFDeriv_fderiv]
    refine (L.norm_iteratedFDeriv_comp_left hsL.contDiffAt (mod_cast le_top)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (norm_iteratedFDeriv_comp_ofLp_le hs _ q)
  have h1 := h (f := fun q => f (ofLp q)) (v := v) (U := {q | T < q.fst.re}) (x := toLp 2 x)
    (R := R) (η := K' * η) hA (hf.comp contDiff_ofLp)
    (contDiff_toLp.comp (contDiff_const.prodMk (contDiff_const.mul hsL)))
    (isOpen_lt continuous_const (continuous_re.comp (fstL 2 ℝ ℂ ℂ).continuous)) (fun q hq => ?_) hR
    (by positivity) (fun q hq => ⟨?_, (hfT _ hq).2.1⟩) fun q hq => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 (q : WithLp 2 (ℂ × ℂ)) :
        fderiv ℝ (fun q : WithLp 2 (ℂ × ℂ) => f (ofLp q)) q (v q) =
          fderiv ℝ f (ofLp q) (β, β * s (ofLp q)) := by
      have h3 := ((contDiff_infty.1 hf 1).differentiable one_ne_zero (ofLp q)).hasFDerivAt.comp q
        (prodContinuousLinearEquiv 2 ℝ ℂ ℂ).hasFDerivAt
      exact DFunLike.congr_fun h3.fderiv (v q)
    simp only [h2] at h1
    have h3 : ContDiff ℝ ∞ fun q : WithLp 2 (ℂ × ℂ) =>
        fderiv ℝ f (ofLp q) (β, β * s (ofLp q)) :=
      ((hf.fderiv_right (by simp)).comp contDiff_ofLp).clm_apply
        (contDiff_const.prodMk (contDiff_const.mul hsL))
    have h4 := norm_iteratedFDeriv_comp_toLp_le h3 1 x
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, pow_one] at h4
    have h5 : C * (K' * η + Real.exp (-(c * R))) ≤ C * K' * (η + Real.exp (-(c * R))) := by
      rw [mul_assoc, mul_add K']
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos _).le hK1
    have h6 : 0 ≤ C * K' * (η + Real.exp (-(c * R))) := by positivity
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have h2 := (abs_le.1 ((abs_re_le_norm _).trans ((WithLp.norm_fst_le _ _).trans
      (mem_closedBall_iff_norm.1 hq)))).1
    change -(R + 1) ≤ (q.fst - x.1).re at h2
    rw [sub_re] at h2
    exact (by linarith : T < q.fst.re)
  · exact (LaplacianDecay.laplacian_prod (contDiff_infty.1 hf 2) q).trans (hfT _ hq).1
  · rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_comp_ofLp_le hf 1 q).trans ?_
    rw [norm_iteratedFDeriv_one]
    exact (hfT _ hq).2.2.1
  · exact (norm_iteratedFDeriv_comp_ofLp_le hf 2 q).trans (hfT _ hq).2.2.2
  · rw [prod_norm_eq_of_L2, Real.sqrt_le_left zero_le_two]
    change ‖β‖ ^ 2 + ‖β * s (ofLp q)‖ ^ 2 ≤ _
    have h2 := pow_le_one₀ (n := 2) (norm_nonneg β) hβ
    have h3 : ‖β * s (ofLp q)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by
      rw [norm_mul]
      exact mul_le_one₀ hβ (norm_nonneg _) (hsT _ hq).1)
    linarith
  · have h2 := hv 0 q
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h2
    exact (h2.trans (hsT _ hq).2.1).trans (le_mul_of_one_le_left hη hK1)
  · rw [← norm_iteratedFDeriv_fderiv]
    exact ((hv 1 q).trans (hsT _ hq).2.2.1).trans (le_mul_of_one_le_left hη hK1)
  · have h2 := norm_fderiv_prod_le (v := v q) (fun i => (contDiff_infty.1 (hA.contDiff i)
      1).differentiable one_ne_zero _) (hsT _ hq).2.2.2
    have h3 := (hK (fun i => A i q.fst) q.snd).2
    have h4 : Real.exp (f (ofLp q)) ≤ Real.exp 1 * Real.exp (familyPotential κ A (ofLp q)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hfT _ hq).2.1).2])
    calc _ ≤ Real.exp 1 * Real.exp (familyPotential κ A (ofLp q)) *
          (m * η * ∏ i, (1 + ‖q.snd - A i q.fst‖)) :=
          mul_le_mul h4 h2 (norm_nonneg _) (by positivity)
      _ = m * (Real.exp 1 * (Real.exp (familyPotential κ A (ofLp q)) *
          ∏ i, (1 + ‖q.snd - A i q.fst‖))) * η := by ring
      _ ≤ m * (Real.exp 1 * K) * η := by
          gcongr
          exact h3
      _ ≤ K' * η := by
          gcongr
          rw [hK']
          exact le_max_right _ _

end SeibergWitten.VortexEnd
