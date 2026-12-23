/-
Functions which have a square root after a complex variable is squared.
-/
import Canon.Lemmas.Manifold.EquationFactor

/-!
# Functions with a square root after the variable is squared

Let `G` be a smooth complex function of a parameter and a complex variable `z`.  If `G(p, w²)` is
the square of a smooth function `V(p, w)` whose derivative in the direction of `w` is injective,
then `G` is divisible by `z` or by the conjugate of `z`, with a smooth quotient.

## Main result

* `Manifold.exists_eq_mul_or_eq_mul_conj`.
-/

open scoped ContDiff Topology ComplexConjugate
open Filter

noncomputable section

namespace Manifold

private theorem norm_conj_pow_div_pow {k j : ℕ} (h : j < k) (z : ℂ) :
    ‖conj z ^ k / z ^ j‖ = ‖z‖ ^ (k - j) := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_conj]
  obtain rfl | hz := eq_or_ne z 0
  · simp [(Nat.zero_lt_of_lt h).ne', (Nat.sub_pos_of_lt h).ne']
  · rw [pow_sub₀ _ (norm_ne_zero_iff.2 hz) h.le, div_eq_mul_inv]

/-- Powers of the conjugate divided by powers of the variable. -/
private theorem contDiff_conj_pow_div_pow (m : ℕ) {k j : ℕ} (h : j + m + 1 ≤ k) :
    ContDiff ℝ m fun z : ℂ => conj z ^ k / z ^ j := by
  induction m generalizing k j with
  | zero =>
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun z => ?_)
    obtain rfl | hz := eq_or_ne z 0
    · have h1 : Tendsto (fun z : ℂ => ‖z‖ ^ (k - j)) (𝓝 0) (𝓝 0) :=
        (continuous_norm.pow _).tendsto' 0 0 (by simp [(Nat.sub_pos_of_lt h).ne'])
      have h2 : conj (0 : ℂ) ^ k / 0 ^ j = 0 := by simp [show k ≠ 0 by omega]
      rw [ContinuousAt, h2, tendsto_zero_iff_norm_tendsto_zero]
      exact h1.congr fun z => (norm_conj_pow_div_pow h z).symm
    · exact ((Complex.continuous_conj.pow k).continuousAt).div (continuous_pow j).continuousAt
        (pow_ne_zero j hz)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun z => (k * (conj z ^ (k - 1) / z ^ j)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) -
      (j * (conj z ^ k / z ^ (j + 1))) • ContinuousLinearMap.id ℝ ℂ, ?_, fun z => ?_⟩
    · exact ((contDiff_const.mul (ih (by omega))).smul contDiff_const).sub
        ((contDiff_const.mul (ih (by omega))).smul contDiff_const)
    · obtain rfl | hz := eq_or_ne z 0
      · have h1 : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => conj z ^ k / z ^ j) 0 0 := by
          refine Asymptotics.IsBigO.hasFDerivAt (n := k - j) (.of_bound 1 (.of_forall fun z => ?_))
            (by omega)
          rw [norm_conj_pow_div_pow (by omega) z, sub_zero, one_mul, norm_pow, norm_norm]
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
        simp [show k - 1 ≠ 0 by omega, show k ≠ 0 by omega]
      · have h1 := (Complex.conjCLE.hasFDerivAt (x := z)).pow k
        have h2 := (((hasDerivAt_id z).pow j).inv (pow_ne_zero j hz)).hasFDerivAt.restrictScalars ℝ
        refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
        have h3 : (j : ℂ) * z ^ (j - 1) * z = j * z ^ j := by
          obtain _ | j := j
          · simp
          · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
        simp only [add_apply, smul_apply, sub_apply]
        simp
        field_simp
        linear_combination (-conj z ^ k * u * z ^ j) * h3

/-- The Wirtinger derivative with respect to the conjugate, up to the factor two. -/
private def dbar (f : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I

private theorem contDiffAt_dbar {f : ℂ → ℂ} {w : ℂ} (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (dbar f) w := by
  have h1 (u : ℂ) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w u) w :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (h1 1).add (contDiffAt_const.mul (h1 _))

private theorem dbar_mul {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    dbar (fun w => f w * g w) w = dbar f w * g w + f w * dbar g w := by
  simp only [dbar, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem dbar_id (w : ℂ) : dbar (fun w => w) w = 0 := by
  simp [dbar]

private theorem dbar_conj_pow (n : ℕ) (w : ℂ) :
    dbar (fun w => conj w ^ n) w = 2 * n * conj w ^ (n - 1) := by
  have h1 : fderiv ℝ (fun w : ℂ => conj w ^ n) w = _ :=
    ((Complex.conjCLE.hasFDerivAt (x := w)).pow n).fderiv
  rw [dbar, h1]
  simp only [smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one,
    Complex.conj_I, smul_eq_mul, nsmul_eq_mul]
  linear_combination (-n * conj w ^ (n - 1)) * Complex.I_mul_I

/-- A product with a power of the conjugate which is divisible by the variable. -/
private theorem eq_zero_of_conj_pow_mul_eq (n : ℕ) {b c : ℂ → ℂ} (hb : ContDiffAt ℝ ∞ b 0)
    (hc : ContDiffAt ℝ ∞ c 0) (h : ∀ᶠ w in 𝓝 0, conj w ^ n * b w = w * c w) : b 0 = 0 := by
  induction n generalizing b c with
  | zero => simpa using h.self_of_nhds
  | succ n ih =>
    have hd {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f 0) : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ f w :=
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun w hw =>
        hw.differentiableAt (by simp)
    have h1 : ∀ᶠ w in 𝓝 0, conj w ^ n * (2 * (n + 1) * b w + conj w * dbar b w) =
        w * dbar c w := by
      filter_upwards [h.eventually_nhds, hd hb, hd hc] with w h1 h2 h3
      have h4 : dbar (fun w => conj w ^ (n + 1) * b w) w = dbar (fun w => w * c w) w := by
        simp only [dbar, Filter.EventuallyEq.fderiv_eq h1]
      rw [dbar_mul (f := fun w => conj w ^ (n + 1)) (Complex.conjCLE.differentiableAt.pow _) h2,
        dbar_mul (f := fun w => w) differentiableAt_id h3, dbar_conj_pow, dbar_id] at h4
      push_cast at h4
      linear_combination h4
    have h2 := ih ((contDiffAt_const.mul hb).add
      ((Complex.conjCLE.contDiff.contDiffAt).mul (contDiffAt_dbar hb))) (contDiffAt_dbar hc) h1
    simpa [Nat.cast_add_one_ne_zero] using h2

/-- A function whose pullback by the square is divisible by the variable is divisible by the
variable. -/
private theorem exists_contDiff_eq_mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × ℂ → ℂ} (hG : ContDiff ℝ ∞ G) (h : ∀ p, ∃ c : ℂ → ℂ, ContDiffAt ℝ ∞ c 0 ∧
      ∀ᶠ w in 𝓝 0, G (p, w ^ 2) = w * c w) :
    ∃ A : P × ℂ → ℂ, ContDiff ℝ ∞ A ∧ ∀ q, G q = q.2 * A q := by
  have key (k : ℕ) : ∃ A B : P × ℂ → ℂ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      ∀ q, G q = q.2 * A q + conj q.2 ^ k * B q := by
    induction k with
    | zero => exact ⟨0, G, contDiff_const, hG, fun q => by simp⟩
    | succ k ih =>
      obtain ⟨A, B, hA, hB, h1⟩ := ih
      have h2 (p : P) : B (p, 0) = 0 := by
        obtain ⟨c, hc, h3⟩ := h p
        have h4 {f : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => f (p, w ^ 2) :=
          hf.comp (contDiff_const.prodMk (contDiff_id.pow 2))
        have h5 := eq_zero_of_conj_pow_mul_eq (2 * k) (h4 hB).contDiffAt
          (hc.sub (contDiff_id.mul (h4 hA)).contDiffAt) (by
            filter_upwards [h3] with w h3
            rw [h1] at h3
            simp only [map_pow, ← pow_mul] at h3
            simp only [id]
            linear_combination h3)
        simpa using h5
      obtain ⟨L, hL, h3⟩ := exists_contDiff_apply_eq hB h2
      have h4 (u : ℂ) : ContDiff ℝ ∞ fun q => L q u := hL.clm_apply contDiff_const
      have h5 : ContDiff ℝ ∞ fun q : P × ℂ => conj q.2 ^ k :=
        (Complex.conjCLE.contDiff.comp contDiff_snd).pow k
      refine ⟨fun q => A q + conj q.2 ^ k * ((L q 1 - Complex.I * L q Complex.I) / 2),
        fun q => (L q 1 + Complex.I * L q Complex.I) / 2,
        hA.add (h5.mul (((h4 1).sub (contDiff_const.mul (h4 _))).div_const 2)),
        ((h4 1).add (contDiff_const.mul (h4 _))).div_const 2, fun q => ?_⟩
      rw [h1, ← h3, apply_eq_mul_add_mul_conj]
      ring
  choose A B hA hB h1 using key
  have h2 (m : ℕ) : ContDiff ℝ m fun q : P × ℂ => A (m + 2) q +
      conj q.2 ^ (m + 2) / q.2 ^ 1 * B (m + 2) q :=
    ((hA _).of_le (mod_cast le_top)).add (((contDiff_conj_pow_div_pow m (by omega)).comp
      contDiff_snd).mul ((hB _).of_le (mod_cast le_top)))
  have h3 (m : ℕ) (q : P × ℂ) (hq : q.2 ≠ 0) : q.2 * (A (m + 2) q +
      conj q.2 ^ (m + 2) / q.2 ^ 1 * B (m + 2) q) = G q := by
    rw [h1 (m + 2)]
    field_simp
  have h4 (m : ℕ) : (fun q : P × ℂ => A (m + 2) q + conj q.2 ^ (m + 2) / q.2 ^ 1 * B (m + 2) q) =
      fun q => A (0 + 2) q + conj q.2 ^ (0 + 2) / q.2 ^ 1 * B (0 + 2) q :=
    (h2 m).continuous.ext_on ((dense_compl_singleton (0 : ℂ)).preimage isOpenMap_snd)
      (h2 0).continuous fun q hq => mul_left_cancel₀ hq ((h3 m q hq).trans (h3 0 q hq).symm)
  refine ⟨_, contDiff_infty.2 fun m => h4 m ▸ h2 m, fun q => ?_⟩
  by_cases hq : q.2 = 0
  · rw [h1 1, hq]
    simp
  · exact (h3 0 q hq).symm

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The Wirtinger derivative with respect to the second variable, up to the factor two. -/
private def dz (f : P × ℂ → ℂ) (q : P × ℂ) : ℂ :=
  fderiv ℝ f q (0, 1) - Complex.I * fderiv ℝ f q (0, Complex.I)

private theorem contDiffAt_dz {f : P × ℂ → ℂ} {q : P × ℂ} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (dz f) q := by
  have h1 (u : P × ℂ) : ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q u) q :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (h1 _).sub (contDiffAt_const.mul (h1 _))

/-- The derivative of a square root. -/
private theorem mul_dz_eq {G V : P × ℂ → ℂ} {q : P × ℂ} (hG : DifferentiableAt ℝ G (q.1, q.2 ^ 2))
    (hV : DifferentiableAt ℝ V q) (h : ∀ᶠ q in 𝓝 q, V q ^ 2 = G (q.1, q.2 ^ 2)) :
    V q * dz V q = q.2 * dz G (q.1, q.2 ^ 2) := by
  have h1 : HasFDerivAt (fun q : P × ℂ => (q.1, q.2 ^ 2)) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2)
  have h2 := ((hV.hasFDerivAt.pow 2).congr_of_eventuallyEq (h.mono fun _ h => h.symm)).unique
    (hG.hasFDerivAt.comp q h1)
  have h3 (u : ℂ) : 2 * V q * fderiv ℝ V q (0, u) =
      fderiv ℝ G (q.1, q.2 ^ 2) (0, 2 * q.2 * u) := by
    simpa using congrArg (fun L : P × ℂ →L[ℝ] ℂ => L (0, u)) h2
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : ℂ, dz G (q.1, q.2 ^ 2) = 2 * a ∧
      ∀ u, fderiv ℝ G (q.1, q.2 ^ 2) (0, u) = a * u + b * conj u :=
    ⟨_, _, (mul_div_cancel₀ _ two_ne_zero).symm,
      apply_eq_mul_add_mul_conj (fderiv ℝ G (q.1, q.2 ^ 2) ∘L .inr ℝ P ℂ)⟩
  have h5 := h3 1
  have h6 := h3 Complex.I
  rw [hab] at h5 h6
  simp only [map_mul, map_one, Complex.conj_I, Complex.conj_ofNat] at h5 h6
  rw [ha, dz]
  linear_combination (1 / 2) * h5 - Complex.I / 2 * h6 + (b * conj q.2 - a * q.2) * Complex.I_sq

/-- The case of a square root whose derivative is not conjugate linear. -/
private theorem exists_eq_mul_of_sq [FiniteDimensional ℝ P] {G V : P × ℂ → ℂ} {p : P}
    (hG : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ G q) (hV : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ V q)
    (h : ∀ᶠ q in 𝓝 (p, 0), V q ^ 2 = G (q.1, q.2 ^ 2))
    (hd : fderiv ℝ V (p, 0) (0, 1) ≠ Complex.I * fderiv ℝ V (p, 0) (0, Complex.I)) :
    ∃ A : P × ℂ → ℂ, ContDiff ℝ ∞ A ∧ ∀ᶠ q in 𝓝 (p, 0), G q = q.2 * A q := by
  have h1 : Tendsto (fun q : P × ℂ => (q.1, q.2 ^ 2)) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h2 : ∀ᶠ q in 𝓝 (p, 0), dz V q ≠ 0 :=
    (contDiffAt_dz hV.self_of_nhds).continuousAt.eventually_ne (sub_ne_zero.2 hd)
  obtain ⟨D, hD, hDo, hpD⟩ := eventually_nhds_iff.1
    (hG.and (hV.and (h2.and ((h1.eventually hG).and h.eventually_nhds))))
  obtain ⟨χ, hχ, -, hχD, -, W, hW, hpW, hχ1⟩ := DiracSystem.exists_cutoff
    (isCompact_singleton (x := (p, (0 : ℂ)))) hDo (Set.singleton_subset_iff.2 hpD)
  obtain ⟨A, hA, hAG⟩ := exists_contDiff_eq_mul (G := fun q => χ q • G q)
    (DiracSystem.contDiff_smul_of_contDiffOn hDo hχ hχD fun q hq => (hD q hq).1.contDiffWithinAt)
    fun t => by
      have h3 : Tendsto (fun w : ℂ => (t, w)) (𝓝 0) (𝓝 (t, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      have h4 : Tendsto (fun w : ℂ => (t, w ^ 2)) (𝓝 0) (𝓝 (t, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      by_cases ht : (t, (0 : ℂ)) ∈ D
      · refine ⟨fun w => χ (t, w ^ 2) • (w * (dz G (t, w ^ 2) * (dz V (t, w))⁻¹) ^ 2), ?_, ?_⟩
        · obtain ⟨h5, h6, h7, -⟩ := hD _ ht
          have h8 : ContDiffAt ℝ ∞ (fun w : ℂ => dz G (t, w ^ 2)) 0 :=
            ContDiffAt.comp (0 : ℂ) (by simpa using contDiffAt_dz h5)
              (contDiffAt_const.prodMk (contDiffAt_id.pow 2))
          have h9 : ContDiffAt ℝ ∞ (fun w : ℂ => dz V (t, w)) 0 :=
            (contDiffAt_dz h6).comp (0 : ℂ) (contDiffAt_const.prodMk contDiffAt_id)
          exact (hχ.comp (contDiff_const.prodMk (contDiff_id.pow 2))).contDiffAt.smul
            (contDiffAt_id.mul ((h8.mul (h9.inv h7)).pow 2))
        · filter_upwards [h3.eventually (hDo.mem_nhds ht)] with w hw
          obtain ⟨-, h6, h7, h8, h9⟩ := hD _ hw
          have h10 := mul_dz_eq (h8.differentiableAt (by simp)) (h6.differentiableAt (by simp)) h9
          rw [← h9.self_of_nhds, mul_smul_comm, ← mul_assoc, (eq_mul_inv_iff_mul_eq₀ h7).2 h10]
          congr 1
          ring
      · refine ⟨0, contDiffAt_const, ?_⟩
        filter_upwards [h4.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds
          fun h => ht (hχD h))] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
  refine ⟨A, hA, ?_⟩
  filter_upwards [hW.mem_nhds (hpW rfl)] with q hq
  rw [← hAG, hχ1 q hq, one_smul]

/-- **A function with a square root** after the variable is squared is divisible by the variable or
by its conjugate. -/
theorem exists_eq_mul_or_eq_mul_conj [FiniteDimensional ℝ P] {G V : P × ℂ → ℂ} {p : P}
    (hG : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ G q) (hV : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ V q)
    (h : ∀ᶠ q in 𝓝 (p, 0), V q ^ 2 = G (q.1, q.2 ^ 2))
    (hd : ∀ c, fderiv ℝ V (p, 0) (0, c) = 0 → c = 0) :
    ∃ A : P × ℂ → ℂ, ContDiff ℝ ∞ A ∧ ((∀ᶠ q in 𝓝 (p, 0), G q = A q * q.2) ∨
      ∀ᶠ q in 𝓝 (p, 0), G q = A q * conj q.2) := by
  by_cases h1 : fderiv ℝ V (p, 0) (0, 1) = Complex.I * fderiv ℝ V (p, 0) (0, Complex.I)
  · have h2 {f : P × ℂ → ℂ} (hf : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ f q) :
        ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ (fun q => conj (f q)) q :=
      hf.mono fun q hq => Complex.conjCLE.contDiff.contDiffAt.comp q hq
    obtain ⟨A, hA, hA'⟩ := exists_eq_mul_of_sq (h2 hG) (h2 hV)
      (h.mono fun q hq => (map_pow conj _ 2).symm.trans (congrArg conj hq)) fun h3 => by
        have h4 : fderiv ℝ (fun q => conj (V q)) (p, 0) = _ := (Complex.conjCLE.hasFDerivAt.comp _
          (hV.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [h4] at h3
        have h5 : fderiv ℝ V (p, 0) (0, 1) = -Complex.I * fderiv ℝ V (p, 0) (0, Complex.I) := by
          simpa using congrArg conj h3
        refine Complex.I_ne_zero (hd _ ?_)
        linear_combination (Complex.I / 2) * (h1 - h5) +
          fderiv ℝ V (p, 0) (0, Complex.I) * Complex.I_sq
    exact ⟨fun q => conj (A q), Complex.conjCLE.contDiff.comp hA, .inr (hA'.mono fun q hq => by
      rw [← map_mul, mul_comm, ← hq, Complex.conj_conj])⟩
  · obtain ⟨A, hA, hA'⟩ := exists_eq_mul_of_sq hG hV h h1
    exact ⟨A, hA, .inl (hA'.mono fun q hq => hq.trans (mul_comm _ _))⟩

end

end Manifold
