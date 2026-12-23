/-
The sheets of a holomorphic disc between the pages, for fields that follow the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGraph

/-!
# Sheets between the pages

For late and for early times a sheet of a holomorphic disc is the graph of a holomorphic function in
a coordinate of the surface. We consider this graph in the pages, for a moving field that follows
the disc, and the linearised equation along it.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_endPage`: **a sheet between the pages**.
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- Between the pages a guided field is that of the plug. -/
theorem AlignedField.IsGuided.field_eq_page {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V)
    (hB : H.radius 0 < B)
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {x : S × ℝ}
    (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) : ∀ᶠ y in 𝓝 (F.page x),
      (∀ s, (G s).field y = F.field y) ∧ F.field y ⬝ᵥ F.field y = 1 ∧
        ∀ i, N.frame i y = F.frame i y := by
  have hO : IsOpen (F.page '' (F.page.source ∩ {x | x.2 ∈ Ioo (1 + ε) (2 - ε)})) :=
    F.page.isOpen_image_source_inter (isOpen_Ioo.preimage continuous_snd)
  have hOA : ∀ y ∈ F.page '' (F.page.source ∩ {x | x.2 ∈ Ioo (1 + ε) (2 - ε)}), y ∉ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact hA y hy.1 hy.2
  have h1 (y : M) (hy : y ∉ A) (j : Fin g ⊕ Fin g) : y ∉ N.handle j '' closedBall 0 H.core := by
    rintro ⟨p, hp, rfl⟩
    exact hy (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  have h2 (y : M) (hy : y ∉ A) (s : ℝ) : (G s).form y = F.form y := by
    refine (h.form_eq s y fun j p hp ht h2 => hy (h2 ▸ ?_)).trans (N.form_eq y (h1 y hy))
    exact N.line_mem j p (h.mem_lineDomain j p hp.1 hp.2.le) hp.1.1
  filter_upwards [hO.mem_nhds ⟨x, ⟨hx, hx'⟩, rfl⟩] with y hy
  have h3 (s : ℝ) : (G s).field y = F.field y := ExactField.field_eq_of_eventually
    (by filter_upwards [hO.mem_nhds hy] with z hz using h2 z (hOA z hz) s) fun i => by
      rw [h.frame_eq, N.frame_eq y (hOA y hy)]
  have h4 : N.field y = F.field y := ExactField.field_eq_of_eventually
    (by filter_upwards [hO.mem_nhds hy] with z hz using N.form_eq z (h1 z (hOA z hz)))
    (N.frame_eq y (hOA y hy))
  exact ⟨h3, h4 ▸ N.dotProduct_self y (h1 y (hOA y hy)), N.frame_eq y (hOA y hy)⟩

/-- **A sheet between the pages** at an end of a disc, for a moving field that follows the disc. -/
theorem PlugField.exists_endPage [RiemannSurface S] (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧ F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {y₀ : S} (hy₀ : y₀ ≠ c.symm 0) {x : ℝ} (hx : 0 < x) (C : ℝ) :
    let φ := chartAt ℂ y₀
    ∃ ρ > 0, ∃ K : ℝ, ∀ {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ μ B K' κ ℓ η κ' : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
      {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
      {v : ℝ → M → Fin 3 → ℝ} {f k : ℂ → ℂ} {O U : Set ℂ},
      N.IsGuided K' κ ℓ η q G ξ V → 0 < μ → H.radius 0 < B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) → IsOpen O → DifferentiableOn ℂ f O → ContDiffOn ℝ ∞ k O →
      (∀ ζ ∈ O, ‖f ζ - φ y₀‖ < ρ ∧ ‖deriv f ζ‖ ≤ 1 ∧ ‖k ζ‖ ≤ C ∧ 1 ≤ C * ‖k ζ‖ ∧
        ‖fderiv ℝ k ζ‖ ≤ κ') → IsOpen U →
      let W (z : ℂ) : ℂ := ((1 - 2 * ε : ℝ) * z + μ) / (1 - 2 * ε + 2 * μ : ℝ)
      (∀ z ∈ U, z.re ∈ Icc x (1 - x) ∧ W z ∈ O ∧ ∀ᶠ y in 𝓝 (F.pageChart ε φ (z, f (W z))),
        ∃ t : ℝ, 0 < t ∧ (G y.1).field y.2 = t • v y.1 y.2) →
      ∃ (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (Q : ℂ → ℂ →L[ℝ] ℂ),
        IsSurfaceChart N.isFrame v K U (fun z => F.pageChart ε φ (z, f (W z))) E
          (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) Q ∧ ContDiffOn ℝ ∞ Q U ∧ ∀ z ∈ U,
          ‖Q z‖ ≤ 2 * C * κ' ∧ Q z = ((1 - 2 * ε) / (1 - 2 * ε + 2 * μ)) •
            .mul ℝ ℂ ((I * fderiv ℝ k (W z) 1 - fderiv ℝ k (W z) I) / k (W z)) ∧
          MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, f (W z)) ∧
          ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, f (W z))
            ((0 : ℂ), k (W z) * y) =
              tangentVector N.frame (F.pageChart ε φ (z, f (W z))) (E z y) := by
  intro φ
  obtain ⟨ρ, hρ, K, hK⟩ := F.exists_isSurfaceChart_graph hε hF (κ := φ)
    (IsManifold.chart_mem_maximalAtlas y₀) (s₀ := φ y₀) (mem_chart_target ℂ y₀)
    (by rwa [φ.left_inv (mem_chart_source ℂ y₀)]) (x₁ := x) (x₂ := 1 - x) hx (by linarith) C
  obtain ⟨ρ', hρ', hρs⟩ : ∃ ρ' > 0, ball (φ y₀) ρ' ⊆ φ.target ∩ φ.symm ⁻¹' {c.symm 0}ᶜ :=
    nhds_basis_ball.mem_iff.1 ((φ.symm.isOpen_inter_preimage isOpen_compl_singleton).mem_nhds
      ⟨mem_chart_target ℂ y₀, by
        rw [mem_preimage, φ.left_inv (mem_chart_source ℂ y₀)]
        exact hy₀⟩)
  refine ⟨min ρ ρ', lt_min hρ hρ', K, ?_⟩
  intro A H P ν δ μ B K' κ ℓ η κ' N q G ξ V v f k O U h hμ hB hA hv hO hf hk hfk hU W hUO
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc₂ : 0 < 1 - 2 * ε + 2 * μ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (1 - 2 * ε) / (1 - 2 * ε + 2 * μ) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ div_pos hc₁ hc₂
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hc₂]; linarith
  have hW (z : ℂ) : HasDerivAt W l z := by
    have h1 := (((hasDerivAt_id z).const_mul ((1 - 2 * ε : ℝ) : ℂ)).add_const (μ : ℂ)).div_const
      ((1 - 2 * ε + 2 * μ : ℝ) : ℂ)
    rwa [mul_one, ← ofReal_div, ← hl] at h1
  have hWc : ContDiff ℝ ∞ W := ((contDiff_const.mul contDiff_id).add contDiff_const).div_const _
  have hfd (z : ℂ) (hz : z ∈ U) : HasDerivAt (fun z => f (W z)) (deriv f (W z) * l) z :=
    (hf.differentiableAt (hO.mem_nhds (hUO z hz).2.1)).hasDerivAt.comp z (hW z)
  have hkd (z : ℂ) (hz : z ∈ U) (a : ℂ) :
      fderiv ℝ (fun z => k (W z)) z a = l * fderiv ℝ k (W z) a := by
    have h1 := ((hk.contDiffAt (hO.mem_nhds (hUO z hz).2.1)).differentiableAt
      (by simp)).hasFDerivAt.comp z ((hW z).hasFDerivAt.restrictScalars ℝ)
    refine (congrArg (· a) h1.fderiv).trans ?_
    change fderiv ℝ k (W z) (a • (l : ℂ)) = _
    rw [smul_eq_mul, mul_comm, ← real_smul, map_smul, real_smul]
  have hkU : ContDiffOn ℝ ∞ (fun z => k (W z)) U :=
    hk.comp (hWc.restrict_scalars ℝ).contDiffOn fun z hz => (hUO z hz).2.1
  have h1 (z : ℂ) (hz : z ∈ U) : ‖f (W z) - φ y₀‖ < ρ ∧ ‖deriv (fun z => f (W z)) z‖ ≤ 1 := by
    obtain ⟨h1, h2, -⟩ := hfk _ (hUO z hz).2.1
    refine ⟨h1.trans_le (min_le_left _ _), ?_⟩
    rw [(hfd z hz).deriv, norm_mul, norm_real, Real.norm_of_nonneg hl0.le]
    exact mul_le_one₀ h2 hl0.le hl1
  have h2 (z : ℂ) (hz : z ∈ U) : ∀ᶠ y in 𝓝 (F.pageChart ε φ (z, f (W z))),
      v y.1 y.2 = F.field y.2 ∧ ∀ i, N.frame i y.2 = F.frame i y.2 := by
    obtain ⟨hzx, hzO, hz'⟩ := hUO z hz
    obtain ⟨h3, h4⟩ := hρs (mem_ball_iff_norm.2 ((hfk _ hzO).1.trans_le (min_le_right _ _)))
    have h5 : (F.pageChart ε φ (z, f (W z))).2 =
        F.page (φ.symm (f (W z)), 2 - (ε + (1 - 2 * ε) * z.re)) := by
      simp [PlugField.pageChart, PlugField.pageMap, discMap]
    have h6 : 2 - (ε + (1 - 2 * ε) * z.re) ∈ Ioo (1 + ε) (2 - ε) := by
      have h6 := mul_pos hc₁ (hx.trans_le hzx.1)
      have h7 := mul_pos hc₁ (sub_pos.2 (hzx.2.trans_lt (sub_lt_self 1 hx)))
      constructor <;> linarith
    have h7 : (φ.symm (f (W z)), 2 - (ε + (1 - 2 * ε) * z.re)) ∈ F.page.source := by
      rw [F.page_source]
      exact ⟨h4, ⟨by linarith [h6.1, hε.1], by linarith [h6.2, hε.1]⟩,
        fun h => absurd h (by linarith [h6.1, hε.1]), fun h => absurd h (by linarith [h6.2, hε.1])⟩
    have h8 := h.field_eq_page hB hA h7 h6
    rw [← h5] at h8
    filter_upwards [(continuous_snd.tendsto (F.pageChart ε φ (z, f (W z)))).eventually h8, hz']
      with y ⟨e1, e2, e3⟩ ⟨t, ht, e4⟩
    refine ⟨?_, e3⟩
    rw [e1] at e4
    have e5 : t * t = 1 := by
      rw [e4, smul_dotProduct, dotProduct_smul, hv] at e2
      simpa using e2
    have e6 : t = 1 := by nlinarith
    rw [e4, e6, one_smul]
  obtain ⟨E, hE, hE'⟩ := hK (e := N.frame) (he := N.isFrame) (v := v) hU (fun z hz => (hUO z hz).1)
    (fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt) h1 hkU
    (fun z hz => ⟨(hfk _ (hUO z hz).2.1).2.2.1, (hfk _ (hUO z hz).2.1).2.2.2.1⟩) h2
  have hkd' (a : ℂ) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun z => k (W z)) z a) U :=
    (hkU.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hk0 (z : ℂ) (hz : z ∈ U) : k (W z) ≠ 0 := fun h0 => by
    have h3 := (hfk _ (hUO z hz).2.1).2.2.2.1
    rw [h0, norm_zero, mul_zero] at h3
    exact absurd h3 (by norm_num)
  refine ⟨E, _, hE, ?_, fun z hz => ⟨?_, ?_, hE' z hz⟩⟩
  · simp only [div_eq_mul_inv]
    exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
      (((contDiffOn_const.mul (hkd' 1)).sub (hkd' I)).mul (hkU.inv hk0))
  · obtain ⟨-, -, -, h3, h4⟩ := hfk _ (hUO z hz).2.1
    have h5 (a : ℂ) (ha : ‖a‖ = 1) : ‖fderiv ℝ (fun z => k (W z)) z a‖ ≤ κ' := by
      rw [hkd z hz, norm_mul, norm_real, Real.norm_of_nonneg hl0.le]
      have h6 := (fderiv ℝ k (W z)).le_of_opNorm_le h4 a
      rw [ha, mul_one] at h6
      exact (mul_le_of_le_one_left (norm_nonneg _) hl1).trans h6
    have h6 : 0 < ‖k (W z)‖ := norm_pos_iff.2 (hk0 z hz)
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
    rw [norm_div, div_le_iff₀ h6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    have h7 := h5 1 (by simp)
    have h8 := h5 I (by simp)
    nlinarith [norm_nonneg (fderiv ℝ k (W z)), mul_le_mul_of_nonneg_left h3
      ((norm_nonneg (fderiv ℝ k (W z))).trans h4)]
  · rw [← hl, hkd z hz, hkd z hz]
    ext1 b
    simp
    ring

end SeibergWitten.HeegaardPlug
