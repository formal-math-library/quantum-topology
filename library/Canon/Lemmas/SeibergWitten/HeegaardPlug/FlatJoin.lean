/-
A function of the lines is joined to a function near the zero of a flat ball.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatLineFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCutoff

/-!
# Joining functions in a flat ball

Behind the pages the lines with the number `y` carry the function `m * y ^ 2`, where `m` depends on
the time. We join it to a function that is not smaller, and equal near the ends of the lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_join`: if both functions grow along
  the lines, then so does the new one.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ r : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {F₀ : ExactField o}
  {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- A function that joins two others decreases if they do. -/
private theorem join_neg {φ φ' m m' y κ Γ Γ' U' V' : ℝ} (hκ : 0 < κ) (hU : -κ * U' = φ')
    (hV : -κ * V' = φ' * m + φ * m') (hφ : φ ∈ Icc 0 1)
    (h0 : φ = 0 ∧ φ' = 0 ∨ 0 < φ ∧ 0 < m' ∧ m * y ^ 2 ≤ Γ) (hφ' : φ' ≤ 0) (hy : y ≠ 0)
    (hΓ : Γ' < 0) : V' * y ^ 2 - U' * Γ + (1 - φ) * Γ' < 0 := by
  have h1 : κ * (V' * y ^ 2 - U' * Γ + (1 - φ) * Γ') =
      φ' * (Γ - m * y ^ 2) - φ * (m' * y ^ 2) + (1 - φ) * (κ * Γ') := by
    linear_combination Γ * hU - y ^ 2 * hV
  refine neg_of_mul_neg_right (h1.trans_lt ?_) hκ.le
  have h2 := mul_neg_of_pos_of_neg hκ hΓ
  rcases h0 with ⟨rfl, rfl⟩ | ⟨h3, h4, h5⟩
  · simpa using h2
  · have h6 := mul_nonpos_of_nonpos_of_nonneg hφ' (sub_nonneg.2 h5)
    have h7 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hφ.2) h2.le
    have h8 : 0 < φ * (m' * y ^ 2) := by positivity
    linarith

/-- **Joining a function of the lines** to a function near the zero. -/
theorem AlignedField.HasFlatLines.exists_join [T2Space M] (hN : N.HasFlatLines ρ r f)
    (hμ : 0 < μ) (hδ : 0 < δ) (hB : H.core < B) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ) (hw : 0 < w)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) {m : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) (hm0 : ∀ t < N.delay j, 0 < m t ∧ 0 < deriv m t) {Γ : ℂ × ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hΓ0 : ∀ q, q.2 ≠ 0 → 0 < Γ q) {s : ℝ}
    (hmΓ : ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), p.2 ≤ N.delay j - μ / 2 →
      m p.2 * p.1.im ^ 2 ≤ Γ ((f j).symm (N.line j p)) ∧ (N.delay j - μ * s ≤ p.2 →
        m p.2 * p.1.im ^ 2 = Γ ((f j).symm (N.line j p)))) :
    ∃ U k : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ U (f j).source ∧ ContDiffOn ℝ ∞ k (f j).source ∧
      (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), ∃ q, (f j).symm (N.line j p) = q ∧
        flatArea (zeroSign j) ρ w q = p.1.im ∧ U q ∈ Icc 0 1 ∧
        (p.2 ≤ N.delay j - μ / 2 → m p.2 * p.1.im ^ 2 ≤ k q) ∧
        (N.delay j - μ * s ≤ p.2 → k q = Γ q) ∧
        (0 ≤ p.2 → p.2 ≤ N.delay j - μ → |p.1.im| < δ / 2 * Real.exp (-2 * p.2 / μ) →
          U q = 1 ∧ k q = m p.2 * p.1.im ^ 2) ∧
        (q.2 ≠ 0 → 0 < k q ∧ (0 < p.2 → 0 ≤ fderiv ℝ U q (q.1, -2 * q.2) ∧
          (fderiv ℝ Γ q (q.1, -2 * q.2) < 0 → fderiv ℝ k q (q.1, -2 * q.2) < 0)))) ∧
      ∀ q ∈ (f j).source, (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ f j q) →
        U q = 0 ∧ fderiv ℝ U q = 0 ∧ k q = Γ q ∧
          fderiv ℝ k q (q.1, -2 * q.2) = fderiv ℝ Γ q (q.1, -2 * q.2) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  set Q := flatArea (zeroSign j) ρ w with hQ
  have hQs : ContDiff ℝ ∞ Q := contDiff_flatArea _ _ _
  obtain ⟨φ, hφ, hφI, hφ0, ⟨C, hC, hCD, hC0⟩, hφ1, hφt⟩ :=
    exists_lineCutoff (D := N.delay j) hδ hμ
  obtain ⟨U, hU, hUN, hU0⟩ := hN.exists_flatFunction hB hF₀ hf hρ hw hr j hφ
    (fun q => (hφI q).1) hC hCD hC0
  obtain ⟨V, hV, hVN, hV0⟩ := hN.exists_flatFunction hB hF₀ hf hρ hw hr j
    (φ := fun q => φ q * m q.2) (hφ.mul (hm.comp contDiff_snd)) (fun q => by
      rcases le_or_gt (N.delay j - 3 / 4 * μ) q.2 with h | h
      · simp [hφ0 q h]
      · exact mul_nonneg (hφI q).1 (hm0 q.2 (by linarith)).1.le) hC hCD
    fun q hq => by simp [hC0 q hq]
  let k (q : ℂ × ℝ) : ℝ := V q * Q q ^ 2 + (1 - U q) * Γ q
  have hd {q : ℂ × ℝ} (hq : q ∈ (f j).source) {U : ℂ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U (f j).source) :
      DifferentiableAt ℝ U q :=
    (hU.contDiffAt ((f j).open_source.mem_nhds hq)).differentiableAt (by simp)
  have hk {q : ℂ × ℝ} (hq : q ∈ (f j).source) : fderiv ℝ k q (q.1, -2 * q.2) =
      fderiv ℝ V q (q.1, -2 * q.2) * Q q ^ 2 - fderiv ℝ U q (q.1, -2 * q.2) * Γ q +
        (1 - U q) * fderiv ℝ Γ q (q.1, -2 * q.2) := by
    have h1 := ((hd hq hV).hasFDerivAt.mul ((hd hq hQs.contDiffOn).hasFDerivAt.pow 2)).add
      (((hd hq hU).hasFDerivAt.const_sub 1).mul (hd hq hΓ.contDiffOn).hasFDerivAt)
    have h2 := fderiv_flatArea_apply (zeroSign j) ρ w q
    rw [← hQ] at h2
    generalize (q.1, -2 * q.2) = X at h2 ⊢
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A X) h1.fderiv).trans ?_
    simp [h2]
    ring
  refine ⟨U, k, hU, (hV.mul (hQs.contDiffOn.pow 2)).add ((contDiffOn_const.sub hU).mul
    hΓ.contDiffOn), fun p hp => ?_, fun q hq hqN => ?_⟩
  · obtain ⟨ht, q, hq, -, h1, h2, κ, hκ, h3⟩ := hN.exists_fderiv_eq hB hF₀ hf hρ hw hr j hp
    have hqs : q ∈ (f j).source := hq ▸ (f j).map_target ht
    have h4 : Q q = p.1.im := by rw [h2, hQ, flatArea_flatPoint hσ hρ hw h1]
    obtain ⟨h5, h6⟩ := hUN p hp
    obtain ⟨h7, h8⟩ := hVN p hp
    have h9 := hmΓ p hp
    rw [h3, hq, map_smul, smul_eq_mul] at h6 h8
    rw [hq] at h5 h7 h9
    have h10 : k q = φ (p.1.im, p.2) * (m p.2 * p.1.im ^ 2) + (1 - φ (p.1.im, p.2)) * Γ q := by
      simp only [k, h4, h5, h7]
      ring
    have h11 : fderiv ℝ (fun q : ℝ × ℝ => φ q * m q.2) (p.1.im, p.2) (0, 1) =
        fderiv ℝ φ (p.1.im, p.2) (0, 1) * m p.2 + φ (p.1.im, p.2) * deriv m p.2 := by
      have h9 := (hφ.differentiable (by simp) (p.1.im, p.2)).hasFDerivAt.mul
        ((hm.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt (p.1.im, p.2)
          (hasFDerivAt_snd (𝕜 := ℝ)))
      refine (congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) h9.fderiv).trans ?_
      simp
      ring
    obtain ⟨h12, h13⟩ := hφI (p.1.im, p.2)
    have h14 : φ (p.1.im, p.2) = 0 ∧ fderiv ℝ φ (p.1.im, p.2) (0, 1) = 0 ∨
        0 < φ (p.1.im, p.2) ∧ p.2 < N.delay j - 3 / 4 * μ := by
      rcases h12.eq_or_lt with h | h
      · refine .inl ⟨h.symm, ?_⟩
        rw [IsLocalMin.fderiv_eq_zero (.of_forall fun q => h ▸ (hφI q).1)]
        rfl
      · exact .inr ⟨h, not_le.1 fun h' => h.ne' (hφ0 _ h')⟩
    obtain ⟨hm1, hm2⟩ := hm0 p.2 hp.1.2
    refine ⟨q, hq, h4, h5 ▸ hφI _, fun h => ?_, fun h => ?_, fun h h' h'' => ?_,
      fun h => ⟨?_, fun h' => ⟨?_, fun h'' => ?_⟩⟩⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 h13) (sub_nonneg.2 (h9 h).1)]
    · rcases h14 with ⟨h15, -⟩ | ⟨-, h15⟩
      · rw [h10, h15]
        ring
      · rw [h10, (h9 (by linarith)).2 h]
        ring
    · have h15 := hφ1 (p.1.im, p.2) h h' h''
      rw [h10, h5, h15]
      exact ⟨rfl, by ring⟩
    · rw [h10]
      rcases h14 with ⟨h15, -⟩ | ⟨h15, -⟩
      · simpa [h15] using hΓ0 q h
      · have h16 : p.1.im ≠ 0 := h4 ▸ flatArea_ne_zero hσ hρ hw h1 h
        have h17 := mul_nonneg (sub_nonneg.2 h13) (hΓ0 q h).le
        positivity
    · exact nonneg_of_mul_nonpos_right (h6.trans_le (hφt (p.1.im, p.2) h')) (neg_neg_of_pos hκ)
    · rw [hk hqs, h4, h5]
      refine join_neg hκ h6 (h8.trans h11) (hφI _) (h14.imp id fun h => ⟨h.1, hm2, (h9 ?_).1⟩)
        (hφt _ h') (h4 ▸ flatArea_ne_zero hσ hρ hw h1 ‹_›) h''
      linarith [h.2]
  · obtain ⟨h1, h2⟩ := hU0 q hq hqN
    obtain ⟨h3, h4⟩ := hV0 q hq hqN
    refine ⟨h1, h2, by simp [k, h1, h3], ?_⟩
    rw [hk hq, h1, h2, h4]
    simp

end SeibergWitten.HeegaardPlug
