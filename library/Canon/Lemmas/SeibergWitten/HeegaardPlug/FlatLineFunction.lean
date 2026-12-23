/-
Functions of the lines behind the pages of an aligned field in the flat balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineExtension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls

/-!
# Functions of the lines in a flat ball

A function of the number of the line and of the time gives a function on the flat ball about a zero
of a plug, if it has compact support. We know its derivative in the direction of the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_flatFunction`: these functions.
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.le_time`: the time increases along the
  lines.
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

/-- **Functions of the lines behind the pages** in a flat ball. Off the lines they are zero, to the
second order. -/
theorem AlignedField.HasFlatLines.exists_flatFunction [T2Space M] (hN : N.HasFlatLines ρ r f)
    (hB : H.core < B) (hF₀ : F₀.form = F.form) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (hρ : 0 < ρ) (hw : 0 < w) (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ q, 0 ≤ φ q) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCD : ∀ q ∈ C, (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j))
    (h0 : ∀ q ∉ C, φ q = 0) :
    ∃ U : ℂ × ℝ → ℝ, ContDiffOn ℝ ∞ U (f j).source ∧
      (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), U ((f j).symm (N.line j p)) = φ (p.1.im, p.2) ∧
        fderiv ℝ U ((f j).symm (N.line j p)) (fderiv ℝ ((f j).symm ∘ N.line j) p (0, 1)) =
          fderiv ℝ φ (p.1.im, p.2) (0, 1)) ∧
      ∀ q ∈ (f j).source, (∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ f j q) →
        U q = 0 ∧ fderiv ℝ U q = 0 := by
  obtain ⟨u, hu, h1, h2⟩ := N.exists_function hw j hφ hC hCD h0
  have hn (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :=
    hN.exists_fderiv_eq hB hF₀ hf hρ hw hr j hp
  have hU : ContDiffOn ℝ ∞ (u ∘ f j) (f j).source :=
    (hu.comp_contMDiffOn (hf j).isSmoothChart.contMDiffOn).contDiffOn
  have h3 (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
      (u ∘ f j) ((f j).symm (N.line j p)) = φ (p.1.im, p.2) := by
    rw [Function.comp_apply, (f j).right_inv (hn p hp).1, h1 p hp]
  have hu0 (x : M) : 0 ≤ u x := by
    by_cases hx : ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p = x
    · obtain ⟨p, hp, rfl⟩ := hx
      exact h1 p hp ▸ hφ0 _
    · exact (h2 x fun p hp _ h => hx ⟨p, hp, h⟩).ge
  refine ⟨u ∘ f j, hU, fun p hp => ⟨h3 p hp, ?_⟩, fun q hq hqN => ?_⟩
  · obtain ⟨ht, q, hq, hc, -⟩ := hn p hp
    have h4 : (u ∘ f j) ∘ (f j).symm ∘ N.line j =ᶠ[𝓝 p] fun p => φ (p.1.im, p.2) := by
      filter_upwards [(isOpen_lineDomain _ _ _ _).mem_nhds hp] with p' hp' using h3 p' hp'
    have h5 := ((hU.contDiffAt ((f j).open_source.mem_nhds ((f j).map_target ht))).differentiableAt
      (by simp)).hasFDerivAt.comp p (hc.differentiableAt (by simp)).hasFDerivAt
    have h6 := (hφ.differentiable (by simp) (p.1.im, p.2)).hasFDerivAt.comp p
      ((imCLM.comp (.fst ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ)).hasFDerivAt
    have h7 := congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (0, 1))
      (h5.fderiv.symm.trans (h4.fderiv_eq.trans h6.fderiv))
    simpa using h7
  · have h4 : (u ∘ f j) q = 0 := h2 _ fun p hp _ => hqN p hp
    exact ⟨h4, IsLocalMin.fderiv_eq_zero (.of_forall fun q' => h4.trans_le (hu0 _))⟩

/-- A function that decreases along the linear field increases along the lines. -/
theorem AlignedField.HasFlatLines.le_time [T2Space M] (hN : N.HasFlatLines ρ r f) (hμ : 0 < μ)
    (hδ : 0 < δ) (hB : H.core < B) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ) (hw : 0 < w)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) {τ : ℂ × ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ (f j).source)
    (hτ' : ∀ q ∈ (f j).source, q ≠ 0 → fderiv ℝ τ q (q.1, -2 * q.2) < 0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hτN : ∀ p ∈ lineDomain δ μ (-δ) t₀, τ ((f j).symm (N.line j p)) = p.2) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp' : t₀ ≤ p.2) :
    t₀ ≤ τ ((f j).symm (N.line j p)) := by
  have h0 (t : ℝ) (ht : t ∈ Icc 0 p.2) : |p.1.im| < δ * Real.exp (-2 * max t 0 / μ) :=
    hp.2.trans_le (by gcongr ?_ * Real.exp (?_ / _); linarith [max_le_max_right 0 ht.2])
  have h1 (t : ℝ) (ht : t ∈ Icc 0 p.2) :
      ∃ k > 0, HasDerivAt (fun t => τ ((f j).symm (N.line j (p.1, t)))) k t := by
    obtain ⟨h1, q, hq, h2, h3, -, k, hk, h4⟩ := hN.exists_fderiv_eq hB hF₀ hf hρ hw hr j
      (p := (p.1, t)) ⟨⟨by linarith [ht.1], ht.2.trans_lt hp.1.2⟩, h0 t ht⟩
    have hqs : q ∈ (f j).source := hq ▸ (f j).map_target h1
    have h5 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) t :=
      (hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)
    have h6 := (h2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h5
    have h7 := ((hτ.contDiffAt ((f j).open_source.mem_nhds hqs)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t h6 hq.symm
    refine ⟨_, ?_, h7⟩
    rw [h4, map_smul, smul_eq_mul, neg_mul, gt_iff_lt, neg_pos]
    exact mul_neg_of_pos_of_neg hk (hτ' q hqs fun h => by simp [h] at h3)
  have h2 : StrictMonoOn (fun t => τ ((f j).symm (N.line j (p.1, t)))) (Icc 0 p.2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p.2) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨k, -, hk⟩ := h1 t ht
      exact hk.continuousAt.continuousWithinAt
    · obtain ⟨k, hk, hk'⟩ := h1 t (interior_subset ht)
      exact hk'.deriv.symm ▸ hk
  refine le_of_forall_lt_imp_le_of_dense fun t ht => (le_max_left t 0).trans ?_
  have h3 : max t 0 < t₀ := max_lt ht ht₀
  have h4 : max t 0 ∈ Icc 0 p.2 := ⟨le_max_right t 0, h3.le.trans hp'⟩
  exact (hτN (p.1, max t 0) ⟨⟨by linarith [h4.1], h3⟩, h0 _ h4⟩).symm.trans_le
    (h2.monotoneOn h4 ⟨ht₀.le.trans hp', le_rfl⟩ h4.2)

end SeibergWitten.HeegaardPlug
