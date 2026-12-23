/-
Rules for sections on the product of the line with a three-manifold whose zeros are curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.EndSection
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseZeros

/-!
# Changes of normal sections

Normal sections of holomorphic curves, their ends and their seams, when the section or the part of
the product changes.

## Main results

* `SeibergWitten.VortexSurface.IsMovingSectionAt.defect_eq_zero`: at simple zeros the derivative is
  complex linear.
* `SeibergWitten.VortexSurface.IsPositiveMultiple.exists_isSeam`: positive multiples are multiples
  by smooth functions.
* `SeibergWitten.VortexSurface.IsTransverseSection.congr_compl`: changes on closed sets.
* `SeibergWitten.VortexSurface.HasEnd.congr_of_le`: changes for a bounded time.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexEnd VortexLine

/-- Positive multiples on smaller sets. -/
theorem IsPositiveMultiple.mono {Y : Type*} {Ω Ω' : Set (ℝ × Y)} {c c' : ℝ}
    {σ τ σ' : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ σ') (hΩ : Ω' ⊆ Ω) (hc : c ≤ c')
    (hτ : ∀ p ∈ Ω', τ p.1 p.2 = σ p.1 p.2) : IsPositiveMultiple Ω' c' τ σ' := by
  obtain ⟨C, d, hd, h⟩ := h
  refine ⟨C, d, hd, fun p hp => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h p (hΩ hp)
  rw [hτ p hp]
  exact ⟨f, h1, h2, h3, h4, fun h6 => h5 (hc.trans h6)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Ω' L L' : Set (ℝ × Y)}
  {σ τ σ' P B : ℝ → Y → ℍ[ℝ]}

/-- Normal sections on smaller sets. -/
theorem IsNormalSection.mono (h : IsNormalSection he u v Ω σ P B) (hΩ : Ω' ⊆ Ω) :
    IsNormalSection he u v Ω' σ P B := by
  obtain ⟨C, hC⟩ := h.exists_pathDirac_le
  obtain ⟨D, hD⟩ := h.exists_normalVector_le
  exact { h with
    exists_pathDirac_le := ⟨C, fun t y hy => hC t y (hΩ hy)⟩
    exists_normalVector_le := ⟨D, fun t y hy => hD t y (hΩ hy)⟩ }

/-- Seams on smaller sets. -/
theorem IsSeam.mono {c : ℝ} {q : ℝ → Y → ℂ} (h : IsSeam he u Ω L c σ σ' P B q) (hΩ : Ω' ⊆ Ω)
    (hL : L' ⊆ L) (hτ : ∀ p ∈ Ω', τ p.1 p.2 = σ p.1 p.2) : IsSeam he u Ω' L' c τ σ' P B q where
  contMDiff := h.contMDiff
  exists_norm_le := h.exists_norm_le
  exists_le_re := h.exists_le_re
  eq_smul t y hy h' := by
    rw [hτ (t, y) hy] at h' ⊢
    exact h.eq_smul t y (hΩ hy) (h'.imp_left (hL ·))
  im_eq_zero t y hy h' := h.im_eq_zero t y (hΩ hy) (by rwa [hτ (t, y) hy] at h')
  pathDirac_eq_zero t y hy h' := h.pathDirac_eq_zero t y (hΩ hy) (hL h')
  eq_zero t y hy h' := h.eq_zero t y (hΩ hy) (hL h')

/-- **At the simple zeros** of a section its derivative is complex linear. -/
theorem IsMovingSectionAt.defect_eq_zero {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ}
    {Z : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (hσ : IsMovingSectionAt he u T k Z v σ p)
    (hT : ∀ i, ∀ q : ℝ × ℂ, ‖q.2‖ < (T i).radius → v p.1 (T i q) = ![1, 0, 0])
    (hk : ∀ i t, 1 < k i → p.2 ≠ T i (t, 0)) (h0 : σ p.1 p.2 = 0) (a : ℍ[ℝ]) :
    defect e (v p.1) σ p.1 p.2 a = 0 := by
  rcases hσ.eventually_eq_zero_iff.self_of_nhds.1 h0 with h | ⟨i, t, hi, h⟩
  · exact hσ.eventually_defect.self_of_nhds h a
  obtain ⟨s, y⟩ := p
  obtain rfl : y = T i (t, 0) := h
  have hi' : k i = 1 := le_antisymm (not_lt.1 fun h => hk i t h rfl) (Nat.one_le_iff_ne_zero.2 hi)
  obtain ⟨f, -, hf⟩ := hσ.exists_eq i t hi rfl
  have h1 : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
  have h2 : DifferentiableAt ℝ f (s, t, 0) := hf.self_of_nhds.1.differentiableAt (by simp)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (.snd ℝ ℝ (ℝ × ℂ))) (s, t, 0) :=
    hasFDerivAt_snd.snd
  have h4 : (fun q : ℝ × ℝ × ℂ => σ q.1 (T i q.2)) =ᶠ[𝓝 (s, t, 0)]
      fun q => orbitSpinor (f q * q.2.2) := hf.mono fun q hq => hq.2.trans (by rw [hi', pow_one])
  have h5 := fderiv_orbitSpinor (h2.fun_mul h3.differentiableAt)
  have h6 (h : ℍ[ℝ]) : pathDeriv e σ s (T i (t, 0)) h =
      orbitSpinor (f (s, t, 0) * ⟨h.imJ, h.imK⟩) := by
    refine (pathDeriv_tube (he := he) (T i) (q := (s, t, 0)) h1 (h5.1.congr_of_eventuallyEq h4)
      h).trans ?_
    rw [h4.fderiv_eq, h5.2, fderiv_mul_of_eq_zero h2 h3.differentiableAt rfl, h3.fderiv]
    simp [LinearTube.field, flow]
  rw [defect, h6, h6, hT i _ h1]
  ext <;> simp [orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- **Positive multiples** of a section are multiples by a smooth function where it is not small. -/
theorem IsPositiveMultiple.exists_isSeam {c c' : ℝ} (hc : 0 < c) (hcc' : c < c')
    {σ σ' : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) (hσ' : HasBoundedDerivs e σ')
    (h : IsPositiveMultiple univ c σ σ') (P B : ℝ → Y → ℍ[ℝ]) :
    ∃ q, IsSeam he u univ ∅ c' σ σ' P B q := by
  obtain ⟨C, d, hd, h⟩ := h
  have hc' := hc.trans hcc'
  have h0 : 0 < c' ^ 2 - c ^ 2 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℍ[ℝ] → ℝ,
    θ = fun a => Real.smoothTransition ((‖a‖ ^ 2 - c ^ 2) / (c' ^ 2 - c ^ 2)) := ⟨_, rfl⟩
  have hθs : ContDiff ℝ ∞ θ := by
    rw [hθ]
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hθ0 (a : ℍ[ℝ]) : 0 ≤ θ a ∧ θ a ≤ 1 := by
    rw [hθ]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθc (a : ℍ[ℝ]) (ha : ‖a‖ ≤ c) : θ a = 0 := by
    rw [hθ]
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ h0.le)
    nlinarith [norm_nonneg a]
  have hθc' (a : ℍ[ℝ]) (ha : c' ≤ ‖a‖) : θ a = 1 := by
    rw [hθ]
    refine Real.smoothTransition.one_of_one_le ((one_le_div h0).2 ?_)
    nlinarith
  -- the denominator
  have h1 (a : ℍ[ℝ]) : 0 < θ a * ‖a‖ ^ 2 + (1 - θ a) := by
    rcases le_or_gt ‖a‖ c with ha | ha
    · simp [hθc a ha]
    · have h2 : 0 < ‖a‖ ^ 2 := by
        have := hc.trans ha
        positivity
      rcases (hθ0 a).2.eq_or_lt with h3 | h3
      · simpa [h3] using h2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (hθ0 a).1 h2.le) (sub_pos.2 h3)
  obtain ⟨F, hF⟩ : ∃ F : ℍ[ℝ] × ℍ[ℝ] → ℝ, F = fun a =>
    (θ a.1 * ⟪a.1, a.2⟫ + (1 - θ a.1)) / (θ a.1 * ‖a.1‖ ^ 2 + (1 - θ a.1)) := ⟨_, rfl⟩
  have hFs : ContDiff ℝ ∞ F := by
    have h2 : ContDiff ℝ ∞ fun a : ℍ[ℝ] × ℍ[ℝ] => θ a.1 := hθs.comp contDiff_fst
    rw [hF]
    exact ((h2.mul (contDiff_fst.inner ℝ contDiff_snd)).add (contDiff_const.sub h2)).div
      ((h2.mul (contDiff_fst.norm_sq ℝ)).add (contDiff_const.sub h2)) fun a => (h1 a.1).ne'
  have h2 : HasBoundedDerivs e fun t y => (F (σ t y, σ' t y) : ℂ) :=
    (hσ.prodMk he hσ').comp he (ofRealCLM.contDiff.comp hFs)
  have h3 (t : ℝ) (y : Y) : min d 1 ≤ F (σ t y, σ' t y) ∧
      (c' ≤ ‖σ t y‖ → σ' t y = F (σ t y, σ' t y) • σ t y) := by
    obtain ⟨f, hf, -, -, -, h4⟩ := h (t, y) trivial
    dsimp only at h4
    rcases le_or_gt ‖σ t y‖ c with h5 | h5
    · simp only [hF, hθc _ h5]
      exact ⟨by simp, fun h6 => absurd h5 (hcc'.trans_le h6).not_ge⟩
    · have h6 := h4 h5.le
      have h7 : 0 < ‖σ t y‖ := hc.trans h5
      have h8 : ⟪σ t y, σ' t y⟫ = f * ‖σ t y‖ ^ 2 := by
        rw [h6, real_inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [hF, h8]
      refine ⟨(le_div_iff₀ (h1 _)).2 ?_, fun h9 => ?_⟩
      · have h9 := mul_nonneg (hθ0 (σ t y)).1 (sq_nonneg ‖σ t y‖)
        nlinarith [min_le_left d 1, min_le_right d 1, (hθ0 (σ t y)).2]
      · rw [hθc' _ h9, one_mul, one_mul, sub_self, add_zero, add_zero, mul_div_assoc,
          div_self (by positivity), mul_one]
        exact h6
  refine ⟨_, h2.contMDiff, h2.exists_norm_le, ⟨min d 1, lt_min hd one_pos, fun t y => (h3 t y).1⟩,
    fun t y _ h4 => ?_, fun t y _ _ => ofReal_im _, fun t y _ h4 => h4.elim,
    fun t y _ h4 => h4.elim⟩
  refine ((h3 t y).2 (h4.resolve_left id)).trans ?_
  simp [spinorSMul, Quaternion.mul_coe_eq_smul]

/-- **Transverse sections** remain so when they are changed to normal sections on a closed set. -/
theorem IsTransverseSection.congr_compl {Ω : Set (ℝ × Y)} {σ τ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsTransverseSection he u v σ) (hτ : IsNormalSection he u v Ω τ P B) (hΩ : IsClosed Ω)
    (h : ∀ p ∉ Ω, τ p.1 p.2 = σ p.1 p.2) : IsTransverseSection he u v τ := by
  obtain ⟨c, hc, h1⟩ := hσ.exists_le
  obtain ⟨C, h2⟩ := hτ.exists_normalVector_le
  obtain ⟨d, hd, hd1, hd'⟩ : ∃ d > 0, d ≤ 1 ∧ (|C| + 1) * d ≤ 3 / 4 :=
    ⟨min 1 (3 / 4 / (|C| + 1)), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨hτ.contMDiff, fun l => ?_, hτ.imQ_mul, min (min c d) (1 / 2), by positivity,
    fun t y hy w hw => ?_⟩
  · obtain ⟨C, hC⟩ := hτ.exists_norm_le l
    exact ⟨C, fun t y => (hC t y).1⟩
  · by_cases hp : (t, y) ∈ Ω
    · have h3 : ‖τ t y‖ < d := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h4 : ‖τ t y‖ ^ 2 ≤ d := by nlinarith [norm_nonneg (τ t y)]
      have h5 : C * ‖τ t y‖ ^ 2 ≤ 3 / 4 := (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
        (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans hd')
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w)).trans
        ((sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_)
      nlinarith [(abs_le.1 (h2 t y hp w hw)).1, sq_nonneg ‖w‖]
    · have h3 : ∀ᶠ q in 𝓝 (t, y), τ q.1 q.2 = σ q.1 q.2 :=
        (hΩ.isOpen_compl.eventually_mem hp).mono h
      have h4 : normalVector e τ t y w = normalVector e σ t y w := by
        rw [normalVector, normalVector, pathDeriv_congr h3]
      rw [h4]
      have h5 : ‖σ t y‖ < c := by
        rw [← h (t, y) hp]
        exact hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
        (norm_nonneg w)).trans (h1 t y h5 w hw)

/-- The end of a section depends only on its values at large times. -/
theorem HasEnd.congr_of_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x : Y → ℍ[ℝ]}
    {σ τ : ℝ → Y → ℍ[ℝ]} (h : HasEnd e x σ)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => τ p.1 p.2) {R : ℝ}
    (hR : ∀ t, R ≤ t → ∀ y, τ t y = σ t y) : HasEnd e x τ := by
  have hx := h.contMDiff (he := he) hσ
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun l => ?_⟩
  obtain ⟨C, hC⟩ := h l
  have h1 := contMDiff_pathDerivs (f := fun s z => τ s z - x z) he
    (hτ.sub (hx.comp contMDiff_snd)) l
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := 0) (b := R)).prod
    isCompact_univ).exists_bound_of_continuousOn h1.continuous.continuousOn
  refine ⟨max C (D * Real.exp (δ * R)), fun t ht y => ?_⟩
  rcases le_or_gt t R with h2 | h2
  · refine (hD (t, y) ⟨⟨ht, h2⟩, trivial⟩).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_right ((norm_nonneg _).trans (hD (t, y) ⟨⟨ht, h2⟩, trivial⟩))
      (Real.one_le_exp ?_)
    nlinarith
  · have h3 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), τ q.1 q.2 - x q.2 = σ q.1 q.2 - x q.2 :=
      (continuousAt_fst.eventually (lt_mem_nhds h2)).mono fun q hq => by rw [hR _ (le_of_lt hq)]
    have h4 := (pathDerivs_congr (e := e) (f := fun s z => τ s z - x z)
      (g := fun s z => σ s z - x z) h3 l).self_of_nhds
    exact (congrArg norm h4).le.trans ((hC t ht y).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.exp_pos _).le))

end SeibergWitten.VortexSurface
