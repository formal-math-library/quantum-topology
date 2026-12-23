/-
The Hopf density and its truncation as functions of a two-jet.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Bochner

/-!
# The Hopf density of a two-jet and its truncation

The derivative of the conjugate Hopf density `Φ` of a map is `(p₁ ∓ i p₂) Φ` up to pairings of
the tension and the defects with the first derivative, `p` being the derivative of the logarithm
of the round density.  So the derivative of the truncation `Φ L / (L + e)` is bounded by the
tension and the defects weighted by `(e + δ)^(k - 1)`, which is what the Bochner inequality
controls, and `L` times the energy.

## Main definitions

* `Riemannian.Width.jetHopf`, `Riemannian.Width.jetHopfDeriv`.
* `Riemannian.Width.jetTruncHopf`, `Riemannian.Width.jetTruncHopfDeriv`.

## Main results

* `Riemannian.Width.hasFDerivAt_jetTruncHopf`: the derivative of the truncated Hopf density of a map.
* `Riemannian.Width.norm_jetTruncHopfDeriv_le`: the bound.
-/

open Complex Filter
open scoped ComplexConjugate ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E → E →L[ℝ] E →L[ℝ] ℝ) (L : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E)
  (H : ℂ →L[ℝ] ℂ →L[ℝ] E)

/-- The conjugate Hopf density of a jet. -/
def jetHopf : ℂ :=
  ⟨(G x (P 1) (P 1) - G x (P I) (P I)) / 2, -G x (P 1) (P I)⟩

/-- The derivative of the conjugate Hopf density of a jet. -/
def jetHopfDeriv (v : ℂ) : ℂ :=
  ⟨G x (jetHessian G x P H v 1) (P 1) - G x (jetHessian G x P H v I) (P I),
    -(G x (jetHessian G x P H v 1) (P I) + G x (P 1) (jetHessian G x P H v I))⟩

/-- The conjugate Hopf density of a jet, truncated where the energy density exceeds `L`. -/
def jetTruncHopf : ℂ :=
  (L / (L + jetEnergy G z x P)) • jetHopf G x P

/-- The derivative of the truncated conjugate Hopf density of a jet. -/
def jetTruncHopfDeriv (v : ℂ) : ℂ :=
  (L / (L + jetEnergy G z x P)) • jetHopfDeriv G x P H v -
    (L * jetEnergyDeriv G z x P H v / (L + jetEnergy G z x P) ^ 2) • jetHopf G x P

omit [FiniteDimensional ℝ E] in
/-- The conjugate Hopf density of the jet of a map is that of the map. -/
theorem jetHopf_eq (u : ℂ → E) :
    jetHopf G (u z) (fderiv ℝ u z) = conj (hopfDensity G u z) :=
  rfl

variable {G L z x P H}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
variable [NormedSpace ℝ E] in
/-- A complex number with both squares bounded has bounded length. -/
theorem norm_le_sqrt_of_sq_add_sq_le {w : ℂ} {S : ℝ} (h : w.re ^ 2 + w.im ^ 2 ≤ S) :
    ‖w‖ ≤ Real.sqrt S := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← normSq_eq_norm_sq, normSq_apply]
  linarith

/-- The derivative of the logarithm of the round density has length at most two. -/
theorem sq_roundLogDeriv_le (z : ℂ) :
    roundLogDeriv z 1 ^ 2 + roundLogDeriv z I ^ 2 ≤ 2 ^ 2 := by
  have h : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  simp only [roundLogDeriv, one_re, one_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add,
    div_pow, ← add_div]
  rw [div_le_iff₀ (by positivity)]
  have e : normSq z = z.re ^ 2 + z.im ^ 2 := by rw [normSq_apply]; ring
  nlinarith [sq_nonneg (1 - normSq z)]

section Derivative

variable {U : Set E} {u : ℂ → E}

/-- The truncated conjugate Hopf density of a map has the derivative of its jet. -/
theorem hasFDerivAt_jetTruncHopf (hG : IsMetricOn G U) (hy : u z ∈ U) (hu : ContDiffAt ℝ ∞ u z)
    (hL : 0 < L) :
    ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => jetTruncHopf G L w (u w) (fderiv ℝ u w)) D z ∧ ∀ r, D r =
        jetTruncHopfDeriv G L z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) r := by
  obtain ⟨hud, hAd, -⟩ := hasFDerivAt_jet hu
  have hW : ∀ a : ℂ, HasFDerivAt (fun w => fderiv ℝ u w a) _ z := fun a =>
    hAd.clm_apply (hasFDerivAt_const a z)
  obtain ⟨M₁, hM₁, hM₁a⟩ := exists_hasFDerivAt_pairing hG hy hud.differentiableAt (hW 1) (hW 1)
  obtain ⟨M₂, hM₂, hM₂a⟩ := exists_hasFDerivAt_pairing hG hy hud.differentiableAt (hW I) (hW I)
  obtain ⟨M₃, hM₃, hM₃a⟩ := exists_hasFDerivAt_pairing hG hy hud.differentiableAt (hW 1) (hW I)
  obtain ⟨De, hDe, hDea⟩ := hasFDerivAt_roundEnergyDensity hG hy hu
  have hne : L + roundEnergyDensity G u z ≠ 0 := by
    have : 0 ≤ jetEnergy G z (u z) (fderiv ℝ u z) := jetEnergy_nonneg fun v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact (hG.pos _ hy v hv).le
    rw [jetEnergy_eq] at this
    linarith
  have hl : HasFDerivAt (fun w => L / (L + jetEnergy G w (u w) (fderiv ℝ u w)))
      ((-L / (L + roundEnergyDensity G u z) ^ 2) • De) z := by
    simp only [jetEnergy_eq, div_eq_mul_inv]
    refine (((hasDerivAt_inv hne).comp_hasFDerivAt z (hDe.const_add L)).const_mul L).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    ring
  have hΦ : HasFDerivAt (fun w => jetHopf G (u w) (fderiv ℝ u w))
      (ofRealCLM.comp ((2 : ℝ)⁻¹ • (M₁ - M₂)) + I • ofRealCLM.comp (-M₃)) z := by
    refine ((ofRealCLM.hasFDerivAt.comp z ((hM₁.sub hM₂).const_mul (2 : ℝ)⁻¹)).add
      ((ofRealCLM.hasFDerivAt.comp z hM₃.neg).const_smul I)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ?_)
    apply Complex.ext <;> simp [jetHopf]
    ring
  refine ⟨_, (hl.smul hΦ).congr_of_eventuallyEq (Eventually.of_forall fun w => rfl), fun r => ?_⟩
  simp only [jetTruncHopfDeriv, jetEnergy_eq, ← hDea, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  have hΦr : (ofRealCLM (((2 : ℝ)⁻¹ • (M₁ - M₂)) r)) + I • ofRealCLM ((-M₃) r) =
      jetHopfDeriv G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) r := by
    apply Complex.ext <;>
      simp [jetHopfDeriv, jetHessian, hM₁a, hM₂a, hM₃a, hG.symm (u z) (fderiv ℝ u z 1),
        hG.symm (u z) (fderiv ℝ u z I)]
    ring
  simp only [← hΦr, smul_apply, smul_eq_mul]
  match_scalars <;> ring

end Derivative

variable (hs : ∀ y v w, G y v w = G y w v)
include hs

variable (hp : ∀ v, 0 ≤ G x v v) (hH : ∀ v w, H v w = H w v)
include hp

omit [FiniteDimensional ℝ E] in
/-- The conjugate Hopf density of a jet is at most its energy density. -/
theorem norm_jetHopf_le : ‖jetHopf G x P‖ ≤ roundDensity z * jetEnergy G z x P := by
  have hr := roundDensity_pos z
  have he : roundDensity z * jetEnergy G z x P = (G x (P 1) (P 1) + G x (P I) (P I)) / 2 := by
    rw [jetEnergy]
    field_simp
  have h := apply_sq_le (hs x) hp (P 1) (P I)
  refine (norm_le_sqrt_of_sq_add_sq_le (S := (roundDensity z * jetEnergy G z x P) ^ 2) ?_).trans_eq
    (Real.sqrt_sq (mul_nonneg hr.le (jetEnergy_nonneg hp)))
  simp only [jetHopf, he]
  linarith

include hH

/-- The derivative of the conjugate Hopf density is bounded by the tension, the defects and the
energy density. -/
theorem norm_jetHopfDeriv_le {v : ℂ} (hv : v = 1 ∨ v = I) :
    ‖jetHopfDeriv G x P H v‖ ≤
      Real.sqrt ((tensionSq G x P H + defectSq G z x P H) * roundDensity z * jetEnergy G z x P) +
        2 * (roundDensity z * jetEnergy G z x P) := by
  have hr := roundDensity_pos z
  have hHc := jetHessian_comm (P := P) (x := x) hs hH I 1
  set τ := jetTension G x P H with hτ
  set α := defectFst G z x P H with hα
  set β := defectSnd G z x P H with hβ
  set p := roundLogDeriv z 1
  set q := roundLogDeriv z I
  set e := jetEnergy G z x P with he
  have h11 : (2 : ℝ) • jetHessian G x P H 1 1 = τ + α + p • (P 1) - q • (P I) := by
    rw [hτ, hα, jetTension, defectFst]
    module
  have hII : (2 : ℝ) • jetHessian G x P H I I = τ - α - p • (P 1) + q • (P I) := by
    rw [hτ, hα, jetTension, defectFst]
    module
  have h1I : (2 : ℝ) • jetHessian G x P H 1 I = β + p • (P I) + q • (P 1) := by
    rw [hβ, defectSnd]
    abel
  have hρe : G x (P 1) (P 1) + G x (P I) (P I) = 2 * (roundDensity z * e) := by
    rw [he, jetEnergy]
    field_simp
  have he0 : 0 ≤ e := jetEnergy_nonneg hp
  have hΦ : ‖jetHopf G x P‖ ≤ roundDensity z * e := norm_jetHopf_le hs hp
  -- the pairings of the tension and of the defects
  have hT : G x τ (P 1) ^ 2 + G x τ (P I) ^ 2 ≤ tensionSq G x P H * (2 * (roundDensity z * e)) := by
    rw [← hρe, mul_add]
    exact add_le_add (apply_sq_le (hs x) hp τ (P 1)) (apply_sq_le (hs x) hp τ (P I))
  have hD₁ : (G x α (P 1) - G x β (P I)) ^ 2 + (G x β (P 1) + G x α (P I)) ^ 2 ≤
      defectSq G z x P H * (2 * (roundDensity z * e)) := by
    have h := sq_add_sq_pairing_le (hs x) hp α (-β) (P 1) (P I)
    rw [hρe] at h
    simp only [map_neg, neg_apply, neg_neg] at h
    refine le_trans (le_of_eq ?_) (h.trans_eq (by rw [defectSq]))
    ring
  have hD₂ : (G x β (P 1) + G x α (P I)) ^ 2 + (G x α (P 1) - G x β (P I)) ^ 2 ≤
      defectSq G z x P H * (2 * (roundDensity z * e)) := (add_comm _ _).trans_le hD₁
  obtain ⟨M, c, hM, hc, hd⟩ : ∃ M c : ℂ, (2 * M.re) ^ 2 + (2 * M.im) ^ 2 ≤
      4 * ((tensionSq G x P H + defectSq G z x P H) * roundDensity z * e) ∧ c.re ^ 2 + c.im ^ 2 ≤ 2 ^ 2 ∧
      jetHopfDeriv G x P H v = M + c * jetHopf G x P := by
    rcases hv with rfl | rfl
    · refine ⟨⟨(G x τ (P 1) + (G x α (P 1) - G x β (P I))) / 2, -(G x τ (P I) + (G x β (P 1) + G x α (P I))) / 2⟩,
        ⟨p, -q⟩, ?_, ?_, ?_⟩
      · dsimp only
        nlinarith [sq_nonneg (G x τ (P 1) - (G x α (P 1) - G x β (P I))),
          sq_nonneg (G x τ (P I) - (G x β (P 1) + G x α (P I)))]
      · simpa using sq_roundLogDeriv_le z
      · have e1 := congrArg (fun w => G x w (P 1)) h11
        have e2 := congrArg (fun w => G x w (P I)) h1I
        have e3 := congrArg (fun w => G x w (P I)) h11
        have e4 := congrArg (fun w => G x w (P 1)) h1I
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
          hs x (P I) (P 1)] at e1 e2 e3 e4
        refine Complex.ext ?_ ?_ <;>
          simp only [jetHopfDeriv, jetHopf, add_re, add_im, mul_re, mul_im,
            hs x (P 1) (jetHessian G x P H 1 I)] <;> linarith
    · refine ⟨⟨(-G x τ (P I) + (G x β (P 1) + G x α (P I))) / 2, -(G x τ (P 1) - (G x α (P 1) - G x β (P I))) / 2⟩,
        ⟨q, p⟩, ?_, ?_, ?_⟩
      · dsimp only
        nlinarith [sq_nonneg (G x τ (P I) + (G x β (P 1) + G x α (P I))),
          sq_nonneg (G x τ (P 1) + (G x α (P 1) - G x β (P I)))]
      · simpa [add_comm] using sq_roundLogDeriv_le z
      · have e1 := congrArg (fun w => G x w (P I)) hII
        have e2 := congrArg (fun w => G x w (P 1)) h1I
        have e3 := congrArg (fun w => G x w (P 1)) hII
        have e4 := congrArg (fun w => G x w (P I)) h1I
        simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
          hs x (P I) (P 1)] at e1 e2 e3 e4
        refine Complex.ext ?_ ?_ <;>
          simp only [jetHopfDeriv, jetHopf, add_re, add_im, mul_re, mul_im, hHc,
            hs x (P 1) (jetHessian G x P H I I)] <;> linarith
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add (norm_le_sqrt_of_sq_add_sq_le ?_) ?_)
  · linarith
  · rw [norm_mul]
    exact mul_le_mul ((norm_le_sqrt_of_sq_add_sq_le hc).trans_eq (Real.sqrt_sq zero_le_two)) hΦ
      (norm_nonneg _) zero_le_two

/-- **The bound.**  The derivative of the truncated conjugate Hopf density is bounded by the
weighted tension and defects and `L` times the energy. -/
theorem norm_jetTruncHopfDeriv_le {k δ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hL : 1 ≤ L) {v : ℂ} (hv : v = 1 ∨ v = I) :
    ‖jetTruncHopfDeriv G L z x P H v‖ ≤
      (jetEnergy G z x P + δ) ^ (k - 1) *
          ((tensionSq G x P H + defectSq G z x P H) / roundDensity z) +
        14 * L * (roundDensity z * jetEnergy G z x P) := by
  have hr := roundDensity_pos z
  have hr4 : roundDensity z ≤ 4 := by
    have hn : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
    rw [roundDensity, div_le_iff₀ (by positivity)]
    nlinarith [normSq_nonneg z]
  have hg := gradSq_jetEnergy_le (z := z) (P := P) hs hp hH
  have hΦd := norm_jetHopfDeriv_le (z := z) (P := P) hs hp hH hv
  set S := tensionSq G x P H + defectSq G z x P H with hS
  set e := jetEnergy G z x P with he
  set ρ := roundDensity z
  have he0 : 0 ≤ e := jetEnergy_nonneg hp
  have hS0 : 0 ≤ S := add_nonneg (hp _) (add_nonneg (hp _) (hp _))
  set R := Real.sqrt (S * ρ * e) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = S * ρ * e := Real.sq_sqrt (by positivity)
  have hde : |jetEnergyDeriv G z x P H v| * ρ ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    calc jetEnergyDeriv G z x P H v ^ 2 * ρ ^ 2 ≤ jetGradSq G z x P H * ρ ^ 2 := by
          gcongr
          rcases hv with rfl | rfl <;> simp [jetGradSq, sq_nonneg]
      _ ≤ e * S / ρ * ρ ^ 2 := by gcongr
      _ = S * ρ * e := by field_simp
  have hΦ : ‖jetHopf G x P‖ ≤ ρ * e := norm_jetHopf_le hs hp
  set l := L / (L + e) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  -- the truncation costs no more than the Hopf density itself
  have hmain : ‖jetTruncHopfDeriv G L z x P H v‖ ≤ l * (2 * R) + 2 * (ρ * e) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_div,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L), abs_of_nonneg (sq_nonneg (L + e))]
    have h1 : l * ‖jetHopfDeriv G x P H v‖ ≤ l * R + 2 * (ρ * e) :=
      (mul_le_mul_of_nonneg_left hΦd hl0).trans
        (by rw [mul_add]; linarith [mul_le_of_le_one_left (show 0 ≤ 2 * (ρ * e) by positivity) hl1])
    have h2 : L * |jetEnergyDeriv G z x P H v| / (L + e) ^ 2 * ‖jetHopf G x P‖ ≤ l * R := by
      calc _ ≤ L * |jetEnergyDeriv G z x P H v| / (L + e) ^ 2 * (ρ * e) := by gcongr
        _ = l * (|jetEnergyDeriv G z x P H v| * ρ) * (e / (L + e)) := by rw [hl]; field_simp
        _ ≤ l * R * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
        _ = l * R := mul_one _
    linarith
  set m := (e + δ) ^ (k - 1) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by linarith) _
  -- arithmetic and geometric mean
  have h3 : l * (2 * R) ≤ m * (S / ρ) + ρ ^ 2 * (e * l ^ 2 / m) := by
    have e1 : m * (S / ρ) + ρ ^ 2 * (e * l ^ 2 / m) - l * (2 * R) =
        ((m * R - ρ * l * (ρ * e)) ^ 2) / (ρ ^ 2 * e * m) ∨ ρ * e = 0 := by
      rcases eq_or_ne e 0 with h | h
      · exact Or.inr (by rw [h, mul_zero])
      · refine Or.inl ?_
        field_simp
        linear_combination (-m ^ 2) * hR2
    rcases e1 with h | h
    · have : 0 ≤ ((m * R - ρ * l * (ρ * e)) ^ 2) / (ρ ^ 2 * e * m) := by positivity
      linarith
    · have : R = 0 := by rw [hR, mul_assoc, h, mul_zero, Real.sqrt_zero]
      rw [this, mul_zero, mul_zero]
      positivity
  have h4 : e * l ^ 2 / m ≤ 3 * (L * e) := by
    have h5 : 1 / m ≤ 2 + e := by
      rw [hm, one_div, ← Real.rpow_neg (by linarith), neg_sub]
      rcases le_total (e + δ) 1 with h | h
      · exact (Real.rpow_le_one (by linarith) h (by linarith)).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 - k ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
    have h6 : e * l ≤ L := by
      rw [hl, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc e * l ^ 2 / m = e * l ^ 2 * (1 / m) := by ring
      _ ≤ e * l ^ 2 * (2 + e) := by gcongr
      _ = 2 * e * l ^ 2 + e * (e * l) * l := by ring
      _ ≤ 2 * e * 1 + e * L * 1 := by
        gcongr
        exact pow_le_one₀ hl0 hl1
      _ ≤ 3 * (L * e) := by nlinarith
  have h7 : ρ ^ 2 * (e * l ^ 2 / m) ≤ 12 * L * (ρ * e) := by
    calc ρ ^ 2 * (e * l ^ 2 / m) ≤ ρ ^ 2 * (3 * (L * e)) :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
      _ = ρ * (ρ * (3 * (L * e))) := by ring
      _ ≤ 4 * (ρ * (3 * (L * e))) := by gcongr
      _ = 12 * L * (ρ * e) := by ring
  nlinarith [mul_nonneg hr.le he0]

end Riemannian.Width
