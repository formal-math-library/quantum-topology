/-
The curvature equation near ends of curves with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowEstimates
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowSheets

/-!
# Solutions near ends with many sheets

Near an end with many sheets the curvature equation for sections `P exp g` has a solution `g` for
all variables. It is close to the potentials of the polynomials `P`, uniformly in the length `ρ⁻¹`,
and the distance decays exponentially with the height.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.exists_laplacian_eq`: the solution.
* `SeibergWitten.VortexEnd.IsSheets.exists_isNearPotential`: a solution with a given small distance
  from the potentials.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial SeibergWitten.PlaneVortex WithLp
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The derivatives of a function in the maximum norm of the product. -/
theorem norm_iteratedFDeriv_comp_toLp_le {V W F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : WithLp 2 (V × W) → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : V × W) :
    ‖iteratedFDeriv ℝ n (fun p => f (toLp 2 p)) p‖ ≤
      2 ^ n * ‖iteratedFDeriv ℝ n f (toLp 2 p)‖ := by
  have h1 : ‖((prodContinuousLinearEquiv 2 ℝ V W).symm : V × W →L[ℝ] WithLp 2 (V × W))‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun p => by
      change ‖toLp 2 p‖ ≤ _
      rw [prod_norm_eq_of_L2]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
      change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ _
      rw [mul_pow]
      linarith [sq_nonneg ‖p‖]
  refine (congrArg norm (((prodContinuousLinearEquiv 2 ℝ V W).symm :
    V × W →L[ℝ] WithLp 2 (V × W)).iteratedFDeriv_comp_right hf p (mod_cast le_top))).trans_le ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 n) (norm_nonneg _)

variable {κ : ℝ}

/-- Symmetries of the potentials. -/
private theorem familyPotential_add {V : Type*} [NormedAddCommGroup V] {m : ℕ} {A : Fin m → V → ℂ}
    (hκ : 0 < κ) {σ : Equiv.Perm (Fin m)} {v : V} {c : ℂ}
    (hc : ‖c‖ = 1) (hA : ∀ i b, A i (b + v) = c * A (σ i) b) (b : V) (z : ℂ) :
    ‖∏ i, (c * z - A i (b + v))‖ = ‖∏ i, (z - A i b)‖ ∧
      familyPotential κ A (b + v, c * z) = familyPotential κ A (b, z) := by
  have h1 (z : ℂ) : ∏ i, (c * z - A i (b + v)) = c ^ m * ∏ i, (z - A i b) := by
    simp only [hA, ← mul_sub]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Equiv.prod_comp σ fun i => z - A i b]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  refine ⟨by rw [h1, norm_mul, norm_pow, hc, one_pow, one_mul], ?_⟩
  refine (potential_eq_comp_mul hκ (monic_prod_X_sub_C _ _) (monic_prod_X_sub_C _ _)
    (a := (c ^ m)⁻¹) (by rw [norm_inv, norm_pow, hc, one_pow, inv_one]) hc (fun z => ?_) z).symm
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [h1, inv_mul_cancel_left₀ (pow_ne_zero m hc0)]

/-- **Symmetries of the solutions** for slow families. -/
theorem exists_apply_add_eq (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {A : Fin m → V → ℂ}
      {g : WithLp 2 (V × ℂ) → ℝ} {M : ℝ} {σ : Equiv.Perm (Fin m)} {v : V} {c : ℂ},
        IsSlow (fun _ => δ₀) 2 A → ContDiff ℝ 2 g →
          (∀ p, |g p - familyPotential κ A (ofLp p)| ≤ M) →
            (∀ p, Δ g p = κ * (‖∏ i, (p.snd - A i p.fst)‖ ^ 2 * Real.exp (2 * g p) - 1)) →
              ‖c‖ = 1 → (∀ i b, A i (b + v) = c * A (σ i) b) →
                ∀ b z, g (toLp 2 (b + v, c * z)) = g (toLp 2 (b, z)) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_eq_of_isSlow V hκ m
  refine ⟨δ₀, hδ₀, fun {A g M σ v c} hA hg hgM hgΔ hc hAv b z => ?_⟩
  let L : WithLp 2 (V × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (V × ℂ) :=
    LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ V) (rotation ⟨c, mem_sphere_zero_iff_norm.2 hc⟩)
  have hL (p : WithLp 2 (V × ℂ)) : toLp 2 (v, 0) + L p = toLp 2 (p.fst + v, c * p.snd) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (add_comm _ _) ?_)
    exact zero_add _
  have h1 : (fun p => g (toLp 2 (v, 0) + L p)) = g := by
    refine h hA ?_ hg (fun p => ?_) hgM (fun p => ?_) hgΔ
    · exact hg.comp (contDiff_const.add L.contDiff)
    · rw [hL]
      refine (congrArg (fun t => |g _ - t|) ?_).trans_le (hgM (toLp 2 (p.fst + v, c * p.snd)))
      exact (familyPotential_add hκ hc hAv p.fst p.snd).2.symm
    · rw [LaplacianDecay.laplacian_comp_isometry L g, hgΔ, hL]
      exact congrArg (fun t => κ * (t ^ 2 * _ - 1)) (familyPotential_add hκ hc hAv p.fst p.snd).1
  exact (congrArg g (hL (toLp 2 (b, z)))).symm.trans (congrFun h1 _)

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- **The curvature equation near an end with many sheets** has a solution close to the potentials,
uniformly in the length `ρ⁻¹`. The distance decays exponentially with the height. -/
theorem IsSheets.exists_laplacian_eq (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ) :
    ∃ μ C S' : ℝ, 0 < μ ∧ S ≤ S' ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∃ g : ℂ → ℂ → ℝ,
      ContDiff ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2) ∧
        (∀ b z, g (b + τ * I) (exp (-(φ * I)) * z) = g b z) ∧
          (∀ b z, S' < b.re → Δ (fun c => g c z) b + ρ ^ 2 * Δ (g b) z =
            κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a) g b z‖ ^ 2 - 1)) ∧
            ∀ (n : ℕ) (b z : ℂ), n ≤ 2 → S' < b.re → ‖iteratedFDeriv ℝ n (fun p : ℂ × ℂ =>
              g (p.1 / ρ) p.2 - potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2) (ρ * b, z)‖ ≤
                C * Real.exp (-(μ * b.re)) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_laplacian_eq_of_isSlow ℂ hκ m
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_apply_add_eq ℂ hκ m
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_abs_sub_familyPotential_le ℂ hκ m
  obtain ⟨ν, K, hν, h₃⟩ := h₃ 1
  obtain ⟨C, h₄⟩ := exists_norm_iteratedFDeriv_sub_le ℂ hκ m 2 K
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = min (min δ₁ δ₂) (min δ₃ 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ₀ := by
    rw [hδ₀]
    exact lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ one_pos)
  obtain ⟨⟨hδ1, hδ2⟩, hδ3, hδ4⟩ : (δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₂) ∧ δ₀ ≤ δ₃ ∧ δ₀ ≤ 1 := by
    simpa only [le_min_iff] using hδ₀.le
  obtain ⟨μ, s, hμ, hs, h⟩ := ha.exists_isSlow hτ 4 hδ0 (lt_min hν one_half_pos)
  obtain ⟨σ, hσ⟩ := ha.exists_scaledSheet_add
  refine ⟨2 * μ, 4 * (|C| * Real.exp (2 * μ * s)), s + 1, by positivity, by linarith,
    fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  obtain ⟨δ, hA, hδ, hδν, hδμ⟩ := h ρ hρ
  obtain ⟨g, hg, hgM, hgΔ⟩ := h₁ (hA.mono (by norm_num) fun b => ⟨(hδ b).1.le, (hδ b).2.trans hδ1⟩)
  have hgK := h₃ (hA.mono (by norm_num) fun b => ⟨(hδ b).1.le, le_rfl⟩)
    (fun b => ⟨(hδ b).1.le, (hδ b).2.trans hδ3⟩) (fun b c => (hδν b c).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (norm_nonneg _))) (hδ c).1.le)) (contDiff_infty.1 hg 2) hgM hgΔ
  have hgC := h₄ (fun b => ⟨(hδ b).1, (hδ b).2.trans hδ4⟩) (fun b c => (hδν b c).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (norm_nonneg _)).trans_eq (by ring))) (hδ c).1.le)) hA hg hgK hgΔ
  -- the sheets above the cut
  have hAa (b : ℂ) (hb : s + 1 < b.re) (i : Fin m) : scaledSheet ρ s (a i) (ρ * b) = ρ * a i b := by
    rw [scaledSheet, real_smul, real_smul, ofReal_inv, inv_mul_cancel_left₀ hρ',
      cutSheet_of_add_one_le _ hb.le]
  refine ⟨fun b z => g (toLp 2 (ρ * b, z)), ?_, fun b z => ?_, fun b z hb => ?_,
    fun n b z hn hb => ?_⟩
  · exact hg.comp (contDiff_toLp.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  · have h5 : (ρ * (b + τ * I) : ℂ) = ρ * b + ρ * τ * I := by ring
    have h6 : ‖exp (-(φ * I))‖ = 1 := by
      rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
    beta_reduce
    rw [h5]
    exact h₂ (hA.mono (by norm_num) fun b => ⟨(hδ b).1.le, (hδ b).2.trans hδ2⟩)
      (contDiff_infty.1 hg 2) hgM hgΔ h6 (hσ hρ0 hs.le) _ _
  · have h5 : ContDiff ℝ 2 fun q : ℂ × ℂ => g (toLp 2 q) :=
      (contDiff_infty.1 hg 2).comp (prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.contDiff
    have h6 := LaplacianDecay.laplacian_prod h5 (toLp 2 (ρ * b, z))
    have h7 : Δ (fun c : ℂ => g (toLp 2 (ρ * c, z))) b =
        ρ ^ 2 * Δ (fun c => g (toLp 2 (c, z))) (ρ * b) :=
      LaplacianDecay.laplacian_comp_smul (h5.comp (contDiff_id.prodMk contDiff_const)) ρ b
    refine (congrArg (· + _) h7).trans ((mul_add _ _ _).symm.trans ?_)
    rw [endSection, norm_mul_exp_sq, mul_comm κ, mul_assoc]
    refine congrArg (ρ ^ 2 * ·) (h6.symm.trans ((hgΔ _).trans ?_))
    simp only [toLp_fst, toLp_snd, hAa b hb, sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  · have h5 : (fun p : ℂ × ℂ => g (toLp 2 (ρ * (p.1 / ρ), p.2)) -
        potential κ (sheetPolynomial ρ a (p.1 / ρ)) p.2) =ᶠ[𝓝 (ρ * b, z)] fun p =>
          (fun p => g p - familyPotential κ (fun i => scaledSheet ρ s (a i)) (ofLp p))
            (toLp 2 p) := by
      have h6 : Tendsto (fun p : ℂ × ℂ => (p.1 / ρ).re) (𝓝 (ρ * b, z)) (𝓝 b.re) := by
        have h7 : Continuous fun p : ℂ × ℂ => (p.1 / ρ).re := by fun_prop
        exact (h7.tendsto _).trans_eq
          (congrArg (fun c : ℂ => 𝓝 c.re) (mul_div_cancel_left₀ b hρ'))
      filter_upwards [h6.eventually (lt_mem_nhds hb)] with p hp
      have h7 : ρ * (p.1 / ρ) = p.1 := mul_div_cancel₀ _ hρ'
      have h8 := hAa _ hp
      rw [h7] at h8 ⊢
      simp only [familyPotential, h8, sheetPolynomial]
    rw [(h5.iteratedFDeriv ℝ n).self_of_nhds]
    have h6 := contDiff_familyPotential hκ hA.contDiff
    refine (norm_iteratedFDeriv_comp_toLp_le (hg.sub (h6.comp contDiff_ofLp)) n _).trans ?_
    refine (mul_le_mul (pow_le_pow_right₀ one_le_two hn) (hgC n hn (toLp 2 (ρ * b, z)))
      (norm_nonneg _) (by positivity)).trans ?_
    have h7 := pow_le_pow_left₀ (hδ _).1.le (hδμ b (by linarith)) 2
    have h8 : Real.exp (-(μ * (b.re - s))) ^ 2 =
        Real.exp (2 * μ * s) * Real.exp (-(2 * μ * b.re)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      ring_nf
    rw [h8] at h7
    have h9 := mul_le_mul (le_abs_self C) h7 (by positivity) (abs_nonneg C)
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq (by ring)

/-- **Solutions near an end with many sheets** at a given small distance from the potentials. -/
theorem IsSheets.exists_isNearPotential (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ S' : ℝ, S ≤ S' ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∃ g : ℂ → ℂ → ℝ,
      IsNearPotential κ ρ τ φ S' ε (sheetPolynomial ρ a) g ∧
        ∀ b z, S' < b.re → Δ (fun c => g c z) b + ρ ^ 2 * Δ (g b) z =
          κ * ρ ^ 2 * (‖endSection (sheetPolynomial ρ a) g b z‖ ^ 2 - 1) := by
  obtain ⟨μ, C, S₁, hμ, hS, h⟩ := ha.exists_laplacian_eq hτ hκ
  have h1 : Tendsto (fun s => |C| * Real.exp (-(μ * s))) atTop (𝓝 (|C| * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
  rw [mul_zero] at h1
  obtain ⟨S', hS', hC⟩ := ((eventually_ge_atTop S₁).and (h1.eventually_le_const hε)).exists
  refine ⟨S', hS.trans hS', fun ρ hρ => ?_⟩
  obtain ⟨g, hg, hgφ, hgΔ, hgC⟩ := h ρ hρ
  refine ⟨g, ⟨hg.contDiffOn, fun b z _ => hgφ b z, fun n b z hn hb => ?_⟩,
    fun b z hb => hgΔ b z (hS'.trans_lt hb)⟩
  refine (hgC n b z hn (hS'.trans_lt hb)).trans (le_trans ?_ hC)
  gcongr
  exact le_abs_self C

end SeibergWitten.VortexEnd
