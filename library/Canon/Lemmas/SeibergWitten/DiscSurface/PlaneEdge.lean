/-
Operators with a wall behind one edge.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.FiniteNet
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable
import Canon.Lemmas.SeibergWitten.DiscSurface.WallEstimates

/-!
# Strips along an edge

An equation of order one on a page has a wall behind the edge, which ends behind a barrier. It can
be solved near the edge, up to an error from cutting off the solutions in the page. The errors are
near finitely many functions, which depend on the equation in the page only.

## Main result

* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_of_edge`
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- Between the edges the leading coefficients are constant. -/
theorem IsWallOperator.apply_eq {K κ ℓ r τ : ℝ} {p q : ℂ} {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' D : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' D) {z : ℂ} (hz : z ∈ V)
    (hz' : z.re ∈ Icc 0 ℓ) (b : ℂ) : A z b = I * b ∧ A' z b = τ * b := by
  obtain ⟨M, N, S, -, -, -, -, h1⟩ := h.exists_factors
  obtain ⟨-, -, -, h2, h3⟩ := h1 z hz
  simp [h3 b, h2 hz']

/-- Functions for which translates of one equation in the page are bounded are near translates of
finitely many functions. -/
theorem exists_finite_near_translate {ℓ τ ε : ℝ} {J B : Set ℝ} {S : ℂ → ℂ →L[ℝ] ℂ} (hℓ : 0 < ℓ)
    (hτ : |τ| = 1) (hε : 0 < ε) (hJ : IsOpen J) (hB : IsCompact B) (hBJ : B ⊆ J)
    (hS : ContDiffOn ℝ ∞ S {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ}) :
    ∃ T : Set (ℂ → ℂ), T.Finite ∧
      (∀ f ∈ T, IsPlaneTest {z | z.im ∈ J ∧ z.re ∈ Ioo (3 / 16 * ℓ) (3 / 4 * ℓ)} f) ∧
      ∀ {t : ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ} {g : ℂ → ℂ}, |t| ≤ ℓ / 16 →
        (∀ z : ℂ, z.im ∈ J → z.re ∈ Ioo (ℓ / 8) (7 / 8 * ℓ) →
          Q z = S (z + t) ∧ ∀ b, A z b = I * b ∧ A' z b = τ * b) →
        ContDiff ℝ ∞ g → Integrable (fun z => ‖g z‖ ^ 2) →
        Integrable (fun z => ‖planeOperator A A' Q g z‖ ^ 2) → ∫ z, ‖g z‖ ^ 2 ≤ 1 →
        ∫ z, ‖planeOperator A A' Q g z‖ ^ 2 ≤ 1 →
          ∃ f ∈ T, ∫ z in {z : ℂ | z.im ∈ B ∧ z.re + t ∈ Icc (ℓ / 4) (ℓ / 2)},
            ‖g z - f (z + t)‖ ^ 2 ≤ ε := by
  let W (a b : ℝ) : Set ℂ := {z | z.im ∈ J ∧ z.re ∈ Ioo a b}
  have hW (a b : ℝ) : IsOpen (W a b) :=
    (hJ.preimage continuous_im).inter (isOpen_Ioo.preimage continuous_re)
  let P : Set ℂ := Icc (ℓ / 4) (ℓ / 2) ×ℂ B
  have hP : IsCompact P := isCompact_Icc.reProdIm hB
  obtain ⟨Q', hQ', hPQ, hQW⟩ := exists_compact_between hP (hW (3 / 16 * ℓ) (3 / 4 * ℓ))
    fun z hz => ⟨hBJ hz.2, by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hell : IsPlaneElliptic (fun _ => I • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => τ • ContinuousLinearMap.id ℝ ℂ) (W (ℓ / 16) ℓ) := by
    intro z _ x y hxy
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h1 : (x * I + y * τ) * b = 0 := by simpa [add_mul, mul_assoc] using hb
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => hxy ?_
    have h3 := congrArg re h2
    have h4 := congrArg im h2
    have h5 : τ ≠ 0 := by
      rintro rfl
      simp at hτ
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, zero_add, zero_re, add_im, mul_im, add_zero, zero_mul, zero_im, mul_eq_zero, h5,
      or_false] at h3 h4
    exact Prod.ext h4 h3
  obtain ⟨T, hT, hTQ, h1⟩ := exists_finite_near (hW (ℓ / 16) ℓ) contDiffOn_const contDiffOn_const hS
    hell hP hQ' hPQ (hQW.trans fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩) hε
  refine ⟨T, hT, fun f hf => (hTQ f hf).mono (interior_subset.trans hQW),
    fun {t A A' Q g} ht hAQ hg hgi hDi hg1 hD1 => ?_⟩
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hshift (f : ℂ → ℝ) (hf : Integrable f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∫ z, f z ≤ 1) :
      ∫ z in Q', f (z - t) ≤ 1 :=
    (setIntegral_le_integral (hf.comp_sub_right _) (.of_forall fun z => hf0 _)).trans
      ((integral_sub_right_eq_self f _).trans_le hf1)
  have h2 : ∫ z in Q', ‖planeOperator (fun _ => I • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => τ • ContinuousLinearMap.id ℝ ℂ) S (fun z => g (z - t)) z‖ ^ 2 ≤ 1 := by
    refine le_of_eq_of_le (setIntegral_congr_fun hQ'.measurableSet fun z hz => ?_)
      (hshift _ hDi (fun z => sq_nonneg _) hD1)
    obtain ⟨h3, h4, h5⟩ := hQW hz
    obtain ⟨h6, h7⟩ := hAQ (z - t) (by simpa using h3) ⟨by simp; linarith, by simp; linarith⟩
    simp [planeOperator, fderiv_comp_sub, h6, (h7 _).1, (h7 _).2]
  obtain ⟨f, hf, h2⟩ := h1 (fun z => g (z - t)) (hg.comp (contDiff_id.sub contDiff_const))
    (hshift _ hgi (fun z => sq_nonneg _) hg1) h2
  refine ⟨f, hf, le_of_eq_of_le ?_ h2⟩
  have h3 := (measurePreserving_add_right volume (t : ℂ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (t : ℂ)) (fun z => ‖g (z - t) - f z‖ ^ 2) P
  simp only [add_sub_cancel_right] at h3
  rw [← h3]
  congr 2
  ext z
  simp [P, mem_reProdIm, and_comm]

/-- **The error of a cut-off** behind a barrier, up to a term in the page. -/
theorem IsWallOperator.integral_cutoff_le {K κ ℓ r τ C ε x₀ : ℝ} {p q : ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' D : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q univ B m c A A' D) {β φ θ : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ) (hθ : ContDiff ℝ ∞ θ)
    (hβ1 : ∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) (hφθ : ∀ x, φ x - θ x ∈ Icc 0 1)
    (hθ0 : ∀ x, x ∉ Icc 0 ℓ → deriv θ x = 0) (hC : 0 ≤ C) {g : ℂ → ℂ} (hg : IsPlaneTest univ g)
    (hgφ : ∫ z : ℂ, deriv φ z.re ^ 2 * ‖g z‖ ^ 2 ≤ C ^ 2 *
      (ε ^ 2 * (∫ z, ‖planeOperator A A' D g z‖ ^ 2) +
        4 * ∫ z in {z | z.re < x₀}, ‖planeOperator A A' D g z‖ ^ 2))
    {X : Set ℂ} (hX : ∀ z ∈ X, x₀ ≤ z.re) :
    ∫ z, ‖fderiv ℝ (fun z : ℂ => β z.im * (φ z.re - θ z.re)) z 1 • A z (g z) +
      fderiv ℝ (fun z : ℂ => β z.im * (φ z.re - θ z.re)) z I • A' z (g z) +
        (β z.im * deriv θ z.re) • (I * g z)‖ ^ 2 ≤
      (3 * (1 + C) * ε) ^ 2 * (∫ z, (‖g z‖ ^ 2 + ‖planeOperator A A' D g z‖ ^ 2)) +
        32 * C ^ 2 * ∫ z in univ \ X, ‖planeOperator A A' D g z‖ ^ 2 := by
  obtain ⟨hA, hA', hD, hAM⟩ := h.contDiffOn
  obtain ⟨hDc, hDs⟩ := hg.continuous_planeOperator isOpen_univ hA.continuousOn hA'.continuousOn
    hD.continuousOn
  have hDi := integrable_norm_sq hDc hDs
  have h1 (z : ℂ) : fderiv ℝ (fun z : ℂ => β z.im * (φ z.re - θ z.re)) z 1 • A z (g z) +
      fderiv ℝ (fun z : ℂ => β z.im * (φ z.re - θ z.re)) z I • A' z (g z) +
        (β z.im * deriv θ z.re) • (I * g z) = (β z.im * deriv φ z.re) • A z (g z) +
          (deriv β z.im * (φ z.re - θ z.re)) • A' z (g z) := by
    rw [(fderiv_mul_re_im hβ (hφ.sub hθ) z).1, (fderiv_mul_re_im hβ (hφ.sub hθ) z).2,
      deriv_fun_sub (hφ.differentiable (by simp) _) (hθ.differentiable (by simp) _)]
    by_cases hz : z.re ∈ Icc 0 ℓ
    · rw [(h.apply_eq (mem_univ z) hz (g z)).1]
      module
    · rw [hθ0 _ hz]
      module
  simp only [h1]
  have hρ : Continuous fun x => deriv φ x ^ 2 := (hφ.continuous_deriv (by simp)).pow 2
  refine (integral_norm_sq_cutoff_le (fun z => hAM z (mem_univ z)) hg.contDiff.continuous
    hg.hasCompactSupport hρ (ε := ε) fun z => ⟨?_, ?_⟩).trans ?_
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hβ1 _).1.1 (hβ1 _).1.2)
  · rw [abs_mul, abs_of_nonneg (hφθ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hφθ _).2).trans (hβ1 _).2
  have h2 : ∫ z in {z : ℂ | z.re < x₀}, ‖planeOperator A A' D g z‖ ^ 2 ≤
      ∫ z in univ \ X, ‖planeOperator A A' D g z‖ ^ 2 :=
    setIntegral_mono_set hDi.integrableOn (.of_forall fun z => sq_nonneg _)
      (LE.le.eventuallyLE fun z hz => ⟨mem_univ z, fun h => (hX z h).not_gt hz⟩)
  rw [integral_add (integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport) hDi]
  have hG : 0 ≤ ∫ z, ‖g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hE : 0 ≤ ∫ z, ‖planeOperator A A' D g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hE₀ : 0 ≤ ∫ z in {z : ℂ | z.re < x₀}, ‖planeOperator A A' D g z‖ ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  generalize ∫ z, ‖g z‖ ^ 2 = G at *
  generalize ∫ z, ‖planeOperator A A' D g z‖ ^ 2 = E at *
  generalize ∫ z in univ \ X, ‖planeOperator A A' D g z‖ ^ 2 = E₁ at *
  generalize ∫ z in {z : ℂ | z.re < x₀}, ‖planeOperator A A' D g z‖ ^ 2 = E₀ at *
  have h3 := hgφ.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h2 four_pos.le) _) (sq_nonneg C))
  have h4 : 0 ≤ (C * ε) ^ 2 * (G + E) := by positivity
  have h5 : 0 ≤ C * ε ^ 2 * (G + E) := by positivity
  nlinarith [mul_nonneg (sq_nonneg ε) hG, mul_nonneg (sq_nonneg ε) hE,
    mul_nonneg (sq_nonneg (C * ε)) hG]

/-- A smooth step in a page. -/
private theorem exists_pageStep {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ (θ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ θ ∧
    2 ≤ M ∧ (∀ x, θ x ∈ Icc 0 1) ∧ (∀ x, x ≤ ℓ / 4 → θ x = 0) ∧ (∀ x, ℓ / 2 ≤ x → θ x = 1) ∧
      (∀ x, |deriv θ x| ≤ M) ∧ ∀ x, x ∉ Icc (ℓ / 4) (ℓ / 2) → deriv θ x = 0 := by
  obtain ⟨C, hC, h⟩ := exists_smoothStep
  obtain ⟨θ, hθ, h01, h1, h0, hd, h1'⟩ := h (ℓ / 2) (L := ℓ / 4) (by positivity)
  have h2 : ℓ / 2 - ℓ / 4 = ℓ / 4 := by ring
  rw [h2] at h0
  refine ⟨θ, C / (ℓ / 4) + 2, hθ, le_add_of_nonneg_left (by positivity), h01, h0, h1,
    fun x => (hd x).trans (by linarith), fun x hx => ?_⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · exact (EventuallyEq.deriv_eq (f := fun _ => 0) ((eventually_lt_nhds hx).mono fun y hy =>
      h0 y hy.le)).trans (deriv_const x 0)
  · exact h1' x hx.le

/-- **Strips along an edge**: the equation can be solved up to finitely many values in the page, and
a small error. The set of the values depends only on the equation in the page. -/
theorem exists_isPlaneSolvable_of_edge {K : ℝ} (hK : 0 < K) : ∃ c₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε > 0, ∃ a : ℝ, ∀ κ ℓ : ℝ, 0 ≤ κ → 0 < ℓ → ℓ ≤ 1 → κ * ℓ ≤ c₀ → ∀ {τ : ℝ} {J : Set ℝ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {β : ℝ → ℝ}, |τ| = 1 → IsOpen J →
      ContDiffOn ℝ ∞ S₀ {z | z.im ∈ J ∧ z.re ∈ Ioo (ℓ / 16) ℓ} → ContDiff ℝ ∞ β →
      HasCompactSupport β → (∀ x, β x ∈ Icc 0 1 ∧ |deriv β x| ≤ ε) → tsupport β ⊆ J →
      ∃ (b : ℂ → ℂ →L[ℝ] ℂ) (T : Set (ℂ → ℂ)), ContDiff ℝ ∞ b ∧
        tsupport b ⊆ {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ / 4) (ℓ / 2)} ∧ T.Finite ∧
        (∀ f ∈ T, IsPlaneTest {z | z.im ∈ J ∧ z.re ∈ Ioo (3 / 16 * ℓ) (3 / 4 * ℓ)} f) ∧ ∃ r₀ > 0,
        ∀ {r t x₀ x₁ : ℝ} {p : ℂ} {S : Set ℝ} {m c : ℂ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, 0 < r →
          r ≤ r₀ → |t| ≤ ℓ / 16 → IsWallOperator K κ ℓ r τ p (-p) univ S m c A A' Q →
          IsBarrier a r univ S m x₀ x₁ →
          (∀ z, z.im ∈ J → z.re ∈ Ioo (ℓ / 8) (7 / 8 * ℓ) → Q z = S₀ (z + t)) →
            IsPlaneSolvable (planeOperator A A' Q) {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8)}
              {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (5 / 8 * ℓ)} C (C * ε)
              {h | ∃ f ∈ T, ∀ z, h z = b (z + t) (f (z + t))} := by
  obtain ⟨c₀, hc₀, C, hC, h17⟩ := exists_isWallOperator_le hK two_pos
  obtain ⟨C', hC', hstep⟩ := exists_smoothStep
  refine ⟨c₀, hc₀, 2 * (C + 1) * (7 + 6 * C'), by positivity, fun ε hε => ?_⟩
  obtain ⟨a, h17⟩ := h17 (ε ^ 2) (by positivity)
  refine ⟨a, fun κ ℓ hκ hℓ hℓ1 hκℓ τ J S₀ β hτ hJ hS₀ hβ hβc hβ1 hβJ => ?_⟩
  obtain ⟨r₀, hr₀, h17⟩ := h17 κ ℓ hκ hℓ hκℓ
  -- the cut-off in the page
  obtain ⟨θ, M, hθ, hM, hθ01, hθ0, hθ1, hθM, hθd⟩ := exists_pageStep hℓ
  have hM0 : 0 < M := two_pos.trans_le hM
  let a₀ (z : ℂ) : ℂ →L[ℝ] ℂ := -(β z.im * deriv θ z.re) • I • ContinuousLinearMap.id ℝ ℂ
  have ha₀ : ContDiff ℝ ∞ a₀ := ((hβ.comp imCLM.contDiff).mul
    ((contDiff_infty_iff_deriv.1 hθ).2.comp reCLM.contDiff)).neg.smul contDiff_const
  have ha₀M (z : ℂ) : ‖a₀ z‖ ≤ M := by
    have h1 : ‖I • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul, norm_I, one_mul]
      exact ContinuousLinearMap.norm_id_le
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hβ1 _).1.1]
    calc β z.im * |deriv θ z.re| * ‖I • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 * M * 1 := by
          gcongr
          exacts [(hβ1 _).1.2, hθM _]
      _ = M := by ring
  have ha₀s : tsupport a₀ ⊆ {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (ℓ / 4) (ℓ / 2)} := by
    refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport β).preimage continuous_im).inter
      (isClosed_Icc.preimage continuous_re))
    have h1 : β z.im * deriv θ z.re ≠ 0 := fun h => hz (ContinuousLinearMap.ext fun b => by
      simp [a₀, h])
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h1),
      by_contra fun h => right_ne_zero_of_mul h1 (hθd _ h)⟩
  obtain ⟨T, hT, hTJ, hnet⟩ := exists_finite_near_translate hℓ hτ
    (pow_pos (div_pos hε hM0) 2) hJ hβc.isCompact hβJ hS₀
  have hL : 0 < 2 * (C * ℓ ^ 2 + 1) := by positivity
  have hb : tsupport (fun z => (2 * (C * ℓ ^ 2 + 1)) • a₀ z) = tsupport a₀ :=
    congrArg closure (Function.support_const_smul_of_ne_zero _ a₀ hL.ne')
  refine ⟨fun z => (2 * (C * ℓ ^ 2 + 1)) • a₀ z, T, ha₀.const_smul _, by rwa [hb], hT, hTJ, r₀,
    hr₀, fun {r t x₀ x₁ p S m c A A' Q} hr hrr ht hW hbar hQ => ?_⟩
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨φ, hφ, hφ1, hφ2, hφ0, hφC, hφd⟩ := hstep x₁ hr
  have hx₁ : x₁ ≤ 0 := hbar.le.trans hbar.nonpos
  obtain ⟨hA, hA', hQ', hAM⟩ := hW.contDiffOn
  have hpq : 2 ≤ ‖p - -p‖ := by
    obtain ⟨_, _, _, -, -, -, h1, -⟩ := hW.exists_factors
    rw [sub_neg_eq_add, ← two_mul, norm_mul, h1.norm_left]
    simp
  have hest {g : ℂ → ℂ} (hg : IsPlaneTest univ g) := h17 hr hrr isOpen_univ
    (fun _ _ _ => mem_univ _) hW hpq hg
  clear h17
  have hshift {E : Type} [NormedAddCommGroup E] (f : ℂ → E) {z : ℂ}
      (hz : z ∈ tsupport fun z => f (z + t)) : z + t ∈ tsupport f :=
    tsupport_comp_subset_preimage f (continuous_add_const (t : ℂ)) hz
  have hθt : ContDiff ℝ ∞ fun x => θ (x + t) := hθ.comp (contDiff_id.add contDiff_const)
  have hχ01 (x : ℝ) : φ x - θ (x + t) ∈ Icc 0 1 := by
    rcases le_total x₁ x with hx | hx
    · rw [hφ2 x hx]
      exact ⟨sub_nonneg.2 (hθ01 _).2, sub_le_self 1 (hθ01 _).1⟩
    · rw [hθ0 (x + t) (by linarith), sub_zero]
      exact hφ1 x
  let ψ (z : ℂ) : ℝ := β z.im * (φ z.re - θ (z.re + t))
  have hψ : ContDiff ℝ ∞ ψ := (hβ.comp imCLM.contDiff).mul ((hφ.sub hθt).comp reCLM.contDiff)
  have h := isPlaneSolvable_of_cutoff (c := C * ℓ ^ 2) (M := M) (N := 32 * C' ^ 2)
    (δ := 3 * (1 + C') * ε) (ε := ε / M) (by positivity) (by positivity) hM0.le
    (by positivity) isOpen_univ hA hA' hQ' (fun w hw => (hest hw).1)
    (X := {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8)})
    (X' := {z | z.im ∈ tsupport β ∧ z.re ∈ Icc (x₁ - r) (5 / 8 * ℓ)}) (Q := univ)
    ((isClosed_singleton.preimage (hβ.continuous.comp continuous_im)).inter
      (isClosed_Icc.preimage continuous_re)) isClosed_univ (subset_univ _) (subset_univ _)
    (fun z _ => ⟨(hAM z (mem_univ z)).1.trans hM, (hAM z (mem_univ z)).2.trans hM⟩)
    hψ ?_ ?_ ?_ (a := fun z => a₀ (z + t)) (ha₀.comp (contDiff_id.add contDiff_const))
    (fun z => ha₀M _) (T := (fun (f : ℂ → ℂ) z => f (z + t)) '' T) ?_ ?_ ?_
  · have hℓ2 : C * ℓ ^ 2 + 1 ≤ C + 1 := by
      gcongr
      exact mul_le_of_le_one_right hC (pow_le_one₀ hℓ.le hℓ1)
    refine h.mono (by positivity) ?_ (by positivity) ?_ Subset.rfl Subset.rfl ?_
    · refine hℓ2.trans ?_
      nlinarith [mul_nonneg hC hC']
    · rw [mul_div_cancel₀ ε hM0.ne']
      calc 2 * (C * ℓ ^ 2 + 1) * (ε + 2 * (3 * (1 + C') * ε))
        _ ≤ 2 * (C + 1) * (ε + 2 * (3 * (1 + C') * ε)) := by gcongr
        _ = _ := by ring
    · rintro g ⟨_, ⟨f, hf, rfl⟩, hg⟩
      exact ⟨f, hf, hg⟩
  · intro z
    obtain ⟨h1, h2⟩ := (hβ1 z.im).1
    obtain ⟨h3, h4⟩ := hχ01 z.re
    exact ⟨mul_nonneg h1 h3, mul_le_one₀ h2 h3 h4⟩
  · rintro z ⟨h1, h2, h3⟩
    simp only [ψ, h1, hφ2 _ (hbar.le.trans h2), hθ0 (z.re + t) (by linarith), sub_zero, mul_one]
  · refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport β).preimage continuous_im).inter
      (isClosed_Icc.preimage continuous_re))
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      by_contra fun h => right_ne_zero_of_mul hz ?_⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [hφ0 _ h.le, hθ0 (z.re + t) (by linarith), sub_zero]
    · rw [hφ2 z.re (by linarith), hθ1 (z.re + t) (by linarith), sub_self]
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨(hTJ f hf).contDiff.comp (contDiff_id.add contDiff_const),
      (hTJ f hf).hasCompactSupport.comp_homeomorph (Homeomorph.addRight (t : ℂ)), subset_univ _⟩
  · intro g hg hg1 hD1
    obtain ⟨hDc, hDs⟩ := hg.continuous_planeOperator isOpen_univ hA.continuousOn hA'.continuousOn
      hQ'.continuousOn
    rw [setIntegral_univ] at hg1 hD1
    obtain ⟨f, hf, h1⟩ := hnet ht (fun z h1 h2 => ⟨hQ z h1 h2, hW.apply_eq (mem_univ z)
      ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩) hg.contDiff
        (integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport)
          (integrable_norm_sq hDc hDs) hg1 hD1
    refine ⟨_, ⟨f, hf, rfl⟩, (setIntegral_mono_set (integrable_norm_sq (hg.contDiff.continuous.sub
      ((hTJ f hf).contDiff.continuous.comp (continuous_add_const (t : ℂ))))
        (hg.hasCompactSupport.sub ((hTJ f hf).hasCompactSupport.comp_homeomorph
          (Homeomorph.addRight (t : ℂ))))).integrableOn (.of_forall fun z => sq_nonneg _)
            (LE.le.eventuallyLE fun z hz => ?_)).trans h1⟩
    simpa using ha₀s (hshift a₀ hz)
  · intro g hg
    have h1 := hW.integral_cutoff_le hβ hφ hθt hβ1 hχ01 (fun x hx =>
      (deriv_comp_add_const θ t x).trans (hθd _ fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩))
        hC' hg (integral_sq_mul_le ((hφ.continuous_deriv (by simp)).comp continuous_re) hr
          (fun z => hφC _) (fun z hz => hφd _ (not_lt.1 hz)) hg.contDiff.continuous
            hg.hasCompactSupport (((hest hg).2.2 x₀ x₁).1 hbar))
        (X := {z | β z.im = 1 ∧ z.re ∈ Icc x₀ (ℓ / 8)}) fun z hz => hz.2.1
    rw [setIntegral_univ]
    refine le_of_eq_of_le (integral_congr_ae (.of_forall fun z => ?_)) h1
    simp [ψ, a₀, deriv_comp_add_const]

end SeibergWitten.DiscSurface
