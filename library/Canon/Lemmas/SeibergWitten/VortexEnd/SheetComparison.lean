/-
Comparison of approximate solutions of the curvature equation near ends with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPotential

/-!
# Comparison of approximate solutions near ends with many sheets

Two functions near the potentials of the polynomials of an end nearly solve the curvature equation
in a ball. Then they are close to each other at its centre.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_abs_sub_le`.
-/

open Complex InnerProductSpace Laplacian Metric Polynomial SeibergWitten.PlaneVortex WithLp

namespace SeibergWitten.VortexEnd

variable {τ φ S κ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- **Comparison of approximate solutions** of the curvature equation of ends with many sheets. -/
theorem IsSheets.exists_abs_sub_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ) :
    ∃ S₀ : ℝ, S ≤ S₀ ∧ ∀ M : ℝ, ∃ c C : ℝ, 0 < c ∧
    ∀ (ρ R η : ℝ) (g : Fin 2 → ℂ → ℂ → ℝ) (b₀ w₀ : ℂ), 1 ≤ ρ → 1 < R →
      (∀ b w : ℂ, ρ ^ 2 * ‖b - b₀‖ ^ 2 + ‖w - w₀‖ ^ 2 ≤ R ^ 2 → S₀ < b.re ∧ ∀ j,
        ContDiffAt ℝ 2 (fun p : ℂ × ℂ => g j p.1 p.2) (b, w) ∧
          |g j b w - potential κ (sheetPolynomial ρ a b) w| ≤ M ∧
          |Δ (fun c => g j c w) b + ρ ^ 2 * Δ (g j b) w -
            κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a) (g j) b w‖ ^ 2 - 1)| ≤ ρ ^ 2 * η) →
      |g 0 b₀ w₀ - g 1 b₀ w₀| ≤ C * (η + Real.exp (-(c * R))) ∧
        ‖fderiv ℝ (fun p : ℂ × ℂ => g 0 p.1 p.2 - g 1 p.1 p.2) (b₀, w₀)‖ ≤
          C * ρ * (η + Real.exp (-(c * R))) ∧
        ‖fderiv ℝ (fun w => g 0 b₀ w - g 1 b₀ w) w₀‖ ≤ C * (η + Real.exp (-(c * R))) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_sub_le_of_isSlow ℂ hκ m
  obtain ⟨μ, s, -, hs, hslow⟩ := ha.exists_isSlow hτ 2 hδ₀ one_pos
  refine ⟨s + 1, by linarith, fun M => ?_⟩
  obtain ⟨c, C, hc, hC, hle⟩ := h M
  set D : ℝ := (Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) : ℝ)
  set B : ℝ := C * (2 + 2 * |M| * Real.exp c)
  set K : ℝ := 2 * κ * Real.exp (2 * |M|)
  refine ⟨c, B + 2 * (D * B + 1 + K * B), hc, fun ρ R η g b₀ w₀ hρ hR H => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨δ, hA, hδ, -⟩ := hslow ρ hρ
  -- in lengths `ρ⁻¹`
  let G (j : Fin 2) (x : WithLp 2 (ℂ × ℂ)) : ℝ := g j (ρ⁻¹ • x.fst) x.snd
  set A : Fin m → ℂ → ℂ := fun i => scaledSheet ρ s (a i)
  have hball {x : WithLp 2 (ℂ × ℂ)} (hx : x ∈ closedBall (toLp 2 (ρ • b₀, w₀)) R) :
      ρ ^ 2 * ‖ρ⁻¹ • x.fst - b₀‖ ^ 2 + ‖x.snd - w₀‖ ^ 2 ≤ R ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.1 hx) 2
    rw [prod_norm_sq_eq_of_L2] at h1
    have h2 : x.fst - ρ • b₀ = ρ • (ρ⁻¹ • x.fst - b₀) := by
      rw [smul_sub, smul_inv_smul₀ hρ0.ne']
    refine le_trans (le_of_eq ?_) h1
    show _ = ‖x.fst - ρ • b₀‖ ^ 2 + ‖x.snd - w₀‖ ^ 2
    rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hG {x : WithLp 2 (ℂ × ℂ)} (hx : x ∈ closedBall (toLp 2 (ρ • b₀, w₀)) R) (j : Fin 2) :
      ContDiffAt ℝ 2 (G j) x ∧ |G j x - familyPotential κ A (ofLp x)| ≤ M ∧
        |Δ (G j) x - κ * (‖∏ i, (x.snd - A i x.fst)‖ ^ 2 * Real.exp (2 * G j x) - 1)| ≤ η := by
    obtain ⟨h1, h2⟩ := H _ _ (hball hx)
    obtain ⟨h2, h3, h4⟩ := h2 j
    have h5 : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => g j (ρ⁻¹ • p.1) p.2) (ofLp x) :=
      ContDiffAt.comp (f := fun p : ℂ × ℂ => (ρ⁻¹ • p.1, p.2)) (ofLp x) h2
        ((contDiff_fst.const_smul _).prodMk contDiff_snd).contDiffAt
    have hA' (i : Fin m) : A i x.fst = ρ * a i (ρ⁻¹ • x.fst) := by
      show ρ • cutSheet s (a i) _ = _
      rw [cutSheet_of_add_one_le _ h1.le, real_smul]
    refine ⟨h5.comp x (prodContinuousLinearEquiv 2 ℝ ℂ ℂ).contDiff.contDiffAt, ?_, ?_⟩
    · refine (congrArg (fun P => |G j x - potential κ P x.snd|) ?_).trans_le h3
      exact Finset.prod_congr rfl fun i _ => congrArg (X - Polynomial.C ·) (hA' i)
    · have h6 : Δ (G j) x = ρ⁻¹ ^ 2 * Δ (fun c => g j c x.snd) (ρ⁻¹ • x.fst) +
          Δ (g j (ρ⁻¹ • x.fst)) x.snd := by
        refine h5.laplacian_prod.trans (congrArg (· + _) ?_)
        refine ContDiffAt.laplacian_comp_smul (f := fun c => g j c x.snd) ?_
        exact ContDiffAt.comp (f := fun c => (c, x.snd)) (ρ⁻¹ • x.fst) h2
          (contDiff_id.prodMk contDiff_const).contDiffAt
      have h7 : ‖endSection (sheetPolynomial ρ a) (g j) (ρ⁻¹ • x.fst) x.snd‖ ^ 2 =
          ‖∏ i, (x.snd - A i x.fst)‖ ^ 2 * Real.exp (2 * G j x) := by
        rw [endSection, norm_mul_exp_sq, sheetPolynomial, eval_prod]
        simp only [eval_sub, eval_X, eval_C, hA']
        rfl
      rw [h7] at h4
      refine le_of_mul_le_mul_left ?_ (pow_pos hρ0 2)
      refine le_trans (le_of_eq ?_) h4
      rw [← abs_of_pos (pow_pos hρ0 2), ← abs_mul, abs_of_pos (pow_pos hρ0 2), h6]
      congr 1
      field_simp
  set p₀ : WithLp 2 (ℂ × ℂ) := toLp 2 (ρ • b₀, w₀)
  have hη : 0 ≤ η := (abs_nonneg _).trans (hG (mem_closedBall_self (by linarith)) 0).2.2
  set N := η + Real.exp (-(c * R)) with hN
  have hN0 : 0 ≤ N := add_nonneg hη (Real.exp_pos _).le
  have hB : 0 ≤ B := by positivity
  have h1 {q : WithLp 2 (ℂ × ℂ)} (hq : q ∈ closedBall p₀ 1) : |G 0 q - G 1 q| ≤ B * N := by
    have h2 := hle (p := q) (R := R - 1) (η := 2 * η) (N := 2 * |M|)
      (hA.mono le_rfl fun b => ⟨(hδ b).1.le, (hδ b).2⟩) (by linarith) fun x hx => by
        have hx' : x ∈ closedBall p₀ R := by
          refine mem_closedBall.2 ((dist_triangle x q p₀).trans ?_)
          linarith [mem_closedBall.1 hx, mem_closedBall.1 hq]
        obtain ⟨h3, h4, h5⟩ := hG hx' 0
        obtain ⟨h6, h7, h8⟩ := hG hx' 1
        have := le_abs_self M
        exact ⟨h3, h6, h4, h7, abs_le.2 ⟨by linarith [abs_le.1 h4, abs_le.1 h7],
          by linarith [abs_le.1 h4, abs_le.1 h7]⟩, abs_le.2 ⟨by linarith [abs_le.1 h5, abs_le.1 h8],
            by linarith [abs_le.1 h5, abs_le.1 h8]⟩⟩
    have h3 : Real.exp (-(c * (R - 1))) = Real.exp c * Real.exp (-(c * R)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h3] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left ?_ hC).trans_eq (mul_assoc ..).symm)
    have h4 : 0 ≤ 2 * Real.exp (-(c * R)) + 2 * |M| * Real.exp c * η := by positivity
    rw [hN]
    linarith
  have h2 {q : WithLp 2 (ℂ × ℂ)} (hq : q ∈ closedBall p₀ 1) :
      ‖Δ (G 0 - G 1) q‖ ≤ 2 * η + K * (B * N) := by
    have h3 := hG (closedBall_subset_closedBall hR.le hq)
    obtain ⟨h4, h5, h6⟩ := h3 0
    obtain ⟨h7, h8, h9⟩ := h3 1
    set P := ‖∏ i, (q.snd - A i q.fst)‖ ^ 2
    have h10 (i j : Fin 2) : P * Real.exp (2 * G i q) - P * Real.exp (2 * G j q) ≤
        2 * Real.exp (2 * |M|) * |G i q - G j q| := by
      have h11 : P * Real.exp (2 * G i q) ≤ Real.exp (2 * |M|) := by
        have h12 := mul_le_of_le_one_left (Real.exp_pos (2 * |M|)).le
          (norm_sq_mul_exp_le_one hκ (fun i => A i q.fst) q.snd)
        refine le_trans ?_ h12
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h13 : G i q - potential κ (∏ i, (X - Polynomial.C (A i q.fst))) q.snd ≤ M :=
          (le_abs_self _).trans (h3 i).2.1
        linarith [le_abs_self M]
      have h12 : Real.exp (2 * G j q) = Real.exp (2 * G i q) * Real.exp (2 * (G j q - G i q)) := by
        rw [← Real.exp_add]
        ring_nf
      have h14 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (G j q - G i q)))
        (by positivity : 0 ≤ P * Real.exp (2 * G i q))
      have h15 := mul_le_mul h11 (le_refl |G i q - G j q|) (abs_nonneg _) (Real.exp_pos _).le
      have h16 := mul_le_mul_of_nonneg_left (le_abs_self (G i q - G j q))
        (by positivity : 0 ≤ P * Real.exp (2 * G i q))
      rw [h12]
      linarith
    have h11 := h10 0 1
    have h12 := h10 1 0
    rw [abs_sub_comm] at h12
    have h13 := mul_le_mul_of_nonneg_left (h1 hq) (by positivity : 0 ≤ 2 * Real.exp (2 * |M|))
    have h14 := mul_le_mul_of_nonneg_left (h11.trans h13) hκ.le
    have h15 := mul_le_mul_of_nonneg_left (h12.trans h13) hκ.le
    rw [h4.laplacian_sub h7, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [abs_le.1 h6, abs_le.1 h9], by linarith [abs_le.1 h6, abs_le.1 h9]⟩
  have h3 := LaplacianDecay.norm_fderiv_le_of_contDiffOn (f := G 0 - G 1) (x := p₀) one_pos
    isOpen_ball (closedBall_subset_ball hR) (fun q hq => ((hG (ball_subset_closedBall hq) 0).1.sub
      (hG (ball_subset_closedBall hq) 1).1).contDiffWithinAt) (fun q hq => h1 hq) fun q hq => h2 hq
  -- back to the original lengths
  let L : ℂ × ℂ →L[ℝ] WithLp 2 (ℂ × ℂ) :=
    (prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap ∘L
      (ρ • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hL : ‖L‖ ≤ 2 * ρ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [prod_norm_sq_eq_of_L2]
    show ‖ρ • p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ _
    have h4 : ‖ρ • p.1‖ ≤ ρ * ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_mul_of_nonneg_left (norm_fst_le p) hρ0.le
    have h5 : ‖p.2‖ ≤ ρ * ‖p‖ := (norm_snd_le p).trans (le_mul_of_one_le_left (norm_nonneg _) hρ)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    linarith [sq_nonneg (ρ * ‖p‖)]
  have h4 : (fun p : ℂ × ℂ => g 0 p.1 p.2 - g 1 p.1 p.2) = (G 0 - G 1) ∘ L := funext fun p => by
    show _ = g 0 (ρ⁻¹ • ρ • p.1) p.2 - g 1 (ρ⁻¹ • ρ • p.1) p.2
    rw [inv_smul_smul₀ hρ0.ne']
  have h5 : fderiv ℝ ((G 0 - G 1) ∘ L) (b₀, w₀) = (fderiv ℝ (G 0 - G 1) p₀) ∘L L := by
    have h6 := hG (mem_closedBall_self (by linarith : 0 ≤ R))
    refine (fderiv_comp (g := G 0 - G 1) (b₀, w₀)
      (((h6 0).1.sub (h6 1).1).differentiableAt two_ne_zero) L.differentiableAt).trans ?_
    rw [L.fderiv]
    rfl
  have h6 := h1 (mem_closedBall_self zero_le_one)
  have h7 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (G 0 - G 1) p₀) L).trans
    (mul_le_mul h3 hL (norm_nonneg _) ((norm_nonneg _).trans h3))
  have h8 : g 0 b₀ w₀ - g 1 b₀ w₀ = G 0 p₀ - G 1 p₀ := congrFun h4 (b₀, w₀)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hK : 0 ≤ K := by positivity
  have hDN : 0 ≤ D * (B * N) := by positivity
  have hKN : 0 ≤ K * (B * N) := by positivity
  have hηN : η ≤ N := le_add_of_nonneg_right (Real.exp_pos _).le
  have h9 : D * (B * N) / 1 + (2 * η + K * (B * N)) * 1 / 2 ≤ (D * B + 1 + K * B) * N := by linarith
  have h10 : HasFDerivAt (fun w => g 0 b₀ w - g 1 b₀ w)
      ((fderiv ℝ (G 0 - G 1) p₀ ∘L L) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ) w₀ := by
    have h11 := hG (mem_closedBall_self (by linarith : 0 ≤ R))
    have h12 : HasFDerivAt ((G 0 - G 1) ∘ L) (fderiv ℝ (G 0 - G 1) p₀ ∘L L) (b₀, w₀) :=
      HasFDerivAt.comp (g := G 0 - G 1) (b₀, w₀)
        (((h11 0).1.sub (h11 1).1).differentiableAt two_ne_zero).hasFDerivAt L.hasFDerivAt
    rw [← h4] at h12
    exact h12.comp w₀ (hasFDerivAt_prodMk_right b₀ w₀)
  rw [h4, h5, h8, h10.fderiv]
  refine ⟨by linarith, h7.trans ?_, ContinuousLinearMap.opNorm_le_bound _ ?_ fun w => ?_⟩
  · have h10 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ 2 * ρ)
    have h11 : 0 ≤ B * ρ * N := by positivity
    linarith
  · positivity
  · have h11 : ‖L (0, w)‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), prod_norm_sq_eq_of_L2]
      show ‖ρ • (0 : ℂ)‖ ^ 2 + ‖w‖ ^ 2 = _
      simp
    have h12 := ((fderiv ℝ (G 0 - G 1) p₀).le_opNorm (L (0, w))).trans
      (mul_le_mul_of_nonneg_right (h3.trans h9) (norm_nonneg _))
    rw [h11] at h12
    refine h12.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    have h13 : 0 ≤ (B + (D * B + 1 + K * B)) * N := by positivity
    linarith

end SeibergWitten.VortexEnd
