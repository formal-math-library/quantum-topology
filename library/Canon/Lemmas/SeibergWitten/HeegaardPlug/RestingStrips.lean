/-
Strips of still lines that rest while another line slides.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Strips that rest while a line slides

A line slides in the neck of one handle. The strips between two other handles do not move, and the
linearised equations along them stay the same.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isWalledStrip_of_ne`: the strips that rest.
-/

open Complex Filter Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {v : M → Fin 3 → ℝ} {a₀ b₁ : ℝ}
  {i i' : Fin g} {K' κ α : ℝ} {u : ℂ} {F₁ : ℂ → ℝ × M} {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ}
  {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}

/-- The strip between two handles does not meet the others. -/
theorem AlignedField.IsStillStrip.notMem_target
    (h : N.IsStillStrip v y x a₀ b₁ i i' K' κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ)
    (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) (ha₀ : 0 ≤ a₀) (hB : H.radius 0 < B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hP : P (.inl i) (x (.inl i)) ≠ c.symm 0) {j : Fin g ⊕ Fin g} (hj : j ≠ .inl i)
    (hj' : j ≠ .inr i') {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
    (F₁ z).2 ∉ (N.handle j).target := by
  intro hzj
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  -- near one of the two handles
  have key (k : Fin g ⊕ Fin g) (hk : k = .inl i ∨ k = .inr i')
      (hkz : (edgeCoord (zeroSign k) z).re ≤ 0) : False := by
    have hkj : k ≠ j := by
      rintro rfl
      exact hk.elim hj hj'
    by_cases ht : 0 < N.neckTime k z
    · have h1 := h.line k hk z hkz ht
      refine disjoint_left.1 (N.disjoint hkj) (Or.inr ⟨_, ?_, (congrArg Prod.snd h1).symm⟩)
        (Or.inl hzj)
      have h2 : ((N.guide k fun _ => x k).curve
          (0, -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re)).im = 0 := by
        simp [guide, edgeGuide, edgeCurve]
      have h3 : 0 < N.delay k + (1 - 2 * ε) * (edgeCoord (zeroSign k) z).re :=
        (div_pos_iff_of_pos_right hμ).1 ht
      refine ⟨⟨?_, by linarith⟩, ?_⟩
      · nlinarith
      · simp only [h2, abs_zero]
        positivity
    · obtain ⟨⟨r, hr, h1⟩, -⟩ := h.axis k hk z hz (not_lt.1 ht)
      have h2 : spacePoint (r, 0) ∈ ball 0 B := by
        have h3 := norm_spacePoint_sq ((r : ℂ), 0)
        simp only [norm_real, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero] at h3
        rw [mem_ball_zero_iff]
        nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]
      refine disjoint_left.1 (N.disjoint hkj) (Or.inl ?_) (Or.inl hzj)
      rw [h1]
      exact (N.handle k).map_source ((N.isScaled k).source_eq ▸ h2)
  by_cases h0 : z.re ≤ 0
  · exact key _ (.inr rfl) (by simp only [edgeCoord, zeroSign, Sum.elim_inr]; linarith)
  by_cases h1 : 1 ≤ z.re
  · exact key _ (.inl rfl) (by simp only [edgeCoord, zeroSign, Sum.elim_inl]; linarith)
  -- in the page
  have h2 : z.re ∈ Ioo 0 1 := ⟨not_le.1 h0, not_le.1 h1⟩
  have h3 := h.page z (Ioo_subset_Icc_self h2)
  have h4 : (F₁ z).2 = F.page (P (.inl i) (x (.inl i)), 2 - (ε + (1 - 2 * ε) * z.re)) := by
    rw [h3]
    refine congrArg (fun t : ℝ => F.page (P (.inl i) (x (.inl i)), 2 - t)) ?_
    simp
  have h5 : 0 < (1 - 2 * ε) * z.re := mul_pos hε' h2.1
  have h6 : (1 - 2 * ε) * z.re < 1 - 2 * ε := mul_lt_of_lt_one_right hε' h2.2
  have h7 : 2 - (ε + (1 - 2 * ε) * z.re) ∈ Ioo (1 + ε) (2 - ε) := ⟨by linarith, by linarith⟩
  exact hF _ (PlugField.mem_page_source_of_mem_Ioo hP ⟨by simp only; linarith [h7.1, hε.1],
    by simp only; linarith [h7.2, hε.1]⟩) h7 (h4 ▸ N.handle_subset j hzj)

variable [T2Space M]

/-- **Strips that do not meet the handle of the slide** do not move. -/
theorem AlignedField.IsSlide.isWalledStrip_of_ne {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (h : N.IsSlide j E Θ K) {G : ExactField o}
    {s₁ : ℝ} (hs : N.IsStillAt j E K y x G s₁) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4))
    (hB : H.radius (d + 1) + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0)
    {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o}
    (hζ : ζ ∈ Ioc 0 (1 / 4)) (hn : n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2))
    (hnB : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z n E.first E.last ζ) (hΓ : IsSpeedFamily K Θ Z n E.first E.last ζ Γ)
    (hS : N.IsStillStrip v y x a₀ b₁ i i' K' κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃)
    (ha₀ : 0 ≤ a₀) (hP : P (.inl i) (x (.inl i)) ≠ c.symm 0) (hi : j ≠ .inl i) (hi' : j ≠ .inr i')
    (hv : ∀ y, v y ⬝ᵥ v y = 1)
    (hG : ∀ p ∈ N.stillLines y x, (∀ i, p ∉ N.handle i '' closedBall 0 a₀) →
      ∀ᶠ q in 𝓝 p, ∃ k : ℝ, 0 < k ∧ G.field q = k • v q) (c : ℝ → ℝ) {v' : ℝ → M → Fin 3 → ℝ}
    (hv' : ∀ t y, v' t y ⬝ᵥ v' t y = 1) :
    let F₂ (z : ℂ) : ℝ × M := ((F₁ z).1, Θ (c (F₁ z).1) ((Θ s₁).symm (F₁ z).2))
    (∀ z : ℂ, z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) → ∀ᶠ p in 𝓝 (F₂ z), ∃ k : ℝ, 0 < k ∧
      (Γ (c p.1) (deriv c p.1)).field p.2 = k • v' p.1 p.2) →
    IsWalledStrip (K 0).isFrame v' K' κ α (4 * μ) (conj u / u) F₂ E₁ R m c' A₁ A₁' Q
      y₀ y₁ y₂ y₃ := by
  intro F₂ hF₂
  have hR := H.strictMono_radius
  have hE := h.isFlat
  have hd : 0 < d := by linarith [hE.one_le, hE.lt, hE.le_sub]
  have hBd : H.radius d + 1 ≤ B := by linarith [hR (show d < d + 1 by linarith)]
  have hB0 : H.radius 0 < B := by linarith [hR hd]
  -- near the strip nothing moves
  have hrest {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :=
    h.eventually_field_eq hδ ⟨hε.1, by linarith [hε.2]⟩ hBd hF hline hs hn hζ hnB hZ hΓ
      (hS.mem_stillLines z hz).2.1 (by
        rintro ⟨p, hp, hpz⟩
        refine hS.notMem_target hμ hδ hε ha₀ hB0 hF hP hi hi' hz (hpz ▸ (N.handle j).map_source
          ((N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 ?_))
        have h1 : √(p 0 ^ 2 + p 1 ^ 2) < H.radius d := hp.1.2.trans_lt (hR (by linarith))
        have h2 := Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
        have h3 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
        rw [← sq_lt_sq₀ (norm_nonneg _) (by linarith), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        nlinarith [(sq_le_one_iff_abs_le_one _).2 hp.2])
  have hF₁ {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) : F₂ z = F₁ z := by
    have h1 : (Θ s₁).symm (F₁ z).2 = (F₁ z).2 := by
      conv_lhs => rw [← ((hrest hz).self_of_nhds.2 s₁).1]
      exact (Θ s₁).symm_apply_apply _
    exact Prod.ext rfl ((congrArg _ h1).trans ((hrest hz).self_of_nhds.2 _).1)
  -- the fields there
  have hfield {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
      ∀ᶠ p in 𝓝 (F₁ z), v' p.1 p.2 = v p.2 ∧ ∀ k, (K 0).frame k p.2 = N.frame k p.2 := by
    have h1 := hS.mem_stillLines z hz
    filter_upwards [hF₁ hz ▸ hF₂ z hz, continuous_snd.continuousAt.eventually (hrest hz),
      continuous_snd.continuousAt.eventually (hG _ h1.2.1 h1.2.2.2)]
      with p ⟨k, hk, h2⟩ h3 ⟨k', hk', h4⟩
    refine ⟨?_, h3.1⟩
    rw [(h3.2 _).2, h4] at h2
    have h5 : k' ^ 2 = k ^ 2 := by
      have h6 := congrArg (fun w => w ⬝ᵥ w) h2
      simp only [smul_dotProduct, dotProduct_smul, hv, hv', smul_eq_mul, mul_one] at h6
      linarith
    rw [(sq_eq_sq₀ hk'.le hk.le).1 h5] at h2
    exact (smul_right_injective _ hk.ne' h2).symm
  have hU {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))) :
      z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ⟨(hS.isSurfaceChart.congr_field fun z hz => hfield (hU hz)).congr fun z hz =>
    ⟨hF₁ (hU hz), rfl, rfl, rfl, rfl⟩, hS.isWallOperator, hS.left, hS.right⟩

end SeibergWitten.HeegaardPlug
