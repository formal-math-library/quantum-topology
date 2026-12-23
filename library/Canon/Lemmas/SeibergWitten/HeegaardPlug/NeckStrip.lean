/-
The strips of lines that do not move, in the necks of the handles.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.LocalWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Still strips in the necks

A strip of lines that do not move leads through the necks of two handles, and it meets each of them
in one line only. We may change the wall of the strip in one neck. If its integral along the lines
of the neck remains zero, then the barriers at both ends remain barriers.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip.eq_neck`: the strip in a neck.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip.neckTime_mem_Icc`: **the strip meets the
  neck in one line**.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillStrip.isBarrier_of_neck`: **barriers** remain.
-/

open Complex Metric Set SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

variable {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {a₀ b₁ : ℝ}
  {i j : Fin g} {K κ α : ℝ} {u : ℂ} {F₁ : ℂ → ℝ × M} {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R R' : Set ℝ}
  {m m' c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ} {k : Fin g ⊕ Fin g} {z : ℂ}

/-- The places of a strip where the time in a neck is `t`. -/
theorem neckTime_eq_iff (hμ : 0 < μ) (hε : ε ≤ 1 / 4) {t : ℝ} : N.neckTime k z = t ↔
    (edgeCoord (zeroSign k) z).re = (μ * t - N.delay k) / (1 - 2 * ε) := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  rw [neckTime, div_eq_iff hμ.ne', eq_div_iff h1.ne']
  constructor <;> intro h <;> linarith

/-- The time in a neck grows or falls steadily. -/
theorem hasFDerivAt_neckTime (N : AlignedField F A H P ν ε δ μ B) (k : Fin g ⊕ Fin g) (z : ℂ) :
    HasFDerivAt (N.neckTime k) (-(zeroSign k * (1 - 2 * ε) / μ) • reCLM) z := by
  have h1 := (((reCLM.hasFDerivAt.comp z (hasFDerivAt_edgeCoord (zeroSign k) z)).const_mul
    (1 - 2 * ε)).const_add (N.delay k)).mul_const μ⁻¹
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp [reSign_apply]
  ring

/-- The strip in a neck. -/
theorem IsStillStrip.eq_neck (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁ A₁' Q
    y₀ y₁ y₂ y₃) (hμ : 0 < μ) (hε : ε ≤ 1 / 4) (hB : H.radius d ≤ B)
    (hk : k = .inl i ∨ k = .inr j) (hz : N.neckTime k z ∈ Ioo 0 d) :
    F₁ z = ((1 - 2 * ε) * z.im, N.neck k
      ((x k * Real.smoothTransition ((N.neckTime k z - 1) / (d - 2)) : ℝ), N.neckTime k z)) := by
  obtain ⟨t, ht⟩ : ∃ t, N.neckTime k z = t := ⟨_, rfl⟩
  have h1 : 0 < 1 - 2 * ε := by linarith
  have h2 := (neckTime_eq_iff hμ hε).1 ht
  have h3 := N.lt_delay k
  rw [ht] at hz ⊢
  have h4 : μ * t ≤ μ * d := by gcongr; exact hz.2.le
  have h5 : (1 - 2 * ε) * (edgeCoord (zeroSign k) z).re = μ * t - N.delay k := by
    rw [h2]
    field_simp
  have h6 := h.line k hk z (by rw [h2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
    (ht ▸ hz.1)
  rw [neg_mul, h5, neg_sub] at h6
  have h7 : 2 - 16 * (N.delay k - μ * t) / μ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hμ]
    linarith
  have h8 : (N.guide k fun _ => x k).curve (0, N.delay k - μ * t) =
      (x k * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ) := by
    have h8 : μ * t / μ = t := mul_div_cancel_left₀ t hμ.ne'
    simp [guide, edgeGuide, edgeCurve, Real.smoothTransition.zero_of_nonpos h7, h8, mul_comm]
  rw [h6, h8]
  refine Prod.ext rfl ?_
  have h9 := N.line_eq_handle k (x k * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ) t hz.1
    (by simpa using pow_pos (H.stretch_pos t) 2) (mem_ball_zero_iff.2
      ((H.norm_neckPoint_ofReal _ hz.1.le).trans_lt ((H.strictMono_radius hz.2).trans_le hB)))
  rw [ofReal_im, ofReal_zero, mul_zero, zero_mul, add_zero, ofReal_re] at h9
  exact h9

/-- The strip contains the necks. -/
theorem IsStillStrip.re_mem_Ioo (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁ A₁' Q
    y₀ y₁ y₂ y₃) (hμ : 0 < μ) (hε : ε ≤ 1 / 4) (hk : k = .inl i ∨ k = .inr j)
    (hz : N.neckTime k z ∈ Icc 0 d) : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  obtain ⟨h2, h3⟩ := h.lt_delay
  have h4 := h.left.le
  have h5 := h.left.nonpos
  have h6 := h.right.le
  have h7 := h.right.nonpos
  have h8 : (1 - 2 * ε) * (edgeCoord (zeroSign k) z).re = μ * N.neckTime k z - N.delay k := by
    rw [neckTime, mul_div_cancel₀ _ hμ.ne']
    ring
  have h9 : -N.delay k ≤ (1 - 2 * ε) * (edgeCoord (zeroSign k) z).re := by
    linarith [mul_nonneg hμ.le hz.1]
  have h10 : (edgeCoord (zeroSign k) z).re < 0 := by
    refine (pos_iff_neg_of_mul_neg ?_).1 h1
    nlinarith [N.lt_delay k, hz.2]
  rcases hk with rfl | rfl
  · have h11 := lt_of_mul_lt_mul_left (h3.trans_le h9) h1.le
    norm_num [edgeCoord, zeroSign] at h10 h11
    constructor <;> linarith
  · have h11 := lt_of_mul_lt_mul_left (h2.trans_le h9) h1.le
    norm_num [edgeCoord, zeroSign] at h10 h11
    constructor <;> linarith

/-- **The strip meets the neck in one line.** -/
theorem IsStillStrip.neckTime_mem_Icc (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁
    A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay k),
      N.line k (r, t) = N.handle k p → p 2 = 0)
    (hk : k = .inl i ∨ k = .inr j) (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) {s t : ℝ}
    (hs : 0 < s) (ht : t < d) (hzk : (F₁ z).2 ∈ N.handle k ''
      {p | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc (H.radius s) (H.radius t) ∧ |p 2| ≤ 1}) :
    N.neckTime k z ∈ Icc s t := by
  obtain ⟨p, ⟨hp, hp2⟩, hpz⟩ := hzk
  obtain ⟨h2, h3, -⟩ := h.mem_stillLines z hz
  have hR := H.strictMono_radius
  have hst : s ≤ t := hR.le_iff_le.1 (hp.1.trans hp.2)
  have hpB : p ∈ ball 0 B := by
    have h4 := H.radius_pos (hs.le.trans hst)
    have h5 := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1)))
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith [hR ht]),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← h5]
    nlinarith [hp.2.trans_lt (hR ht), (sq_le_one_iff_abs_le_one _).2 hp2, Real.sqrt_nonneg
      (p 0 ^ 2 + p 1 ^ 2), hR ht]
  rw [← hpz] at h3
  rcases eq_of_mem_stillLines hμ hδ (by linarith [hR (hs.trans_le (hst.trans ht.le))])
    ⟨hε.1, by linarith [hε.2]⟩ hF hline hpB ht hp.2 h3 with ⟨r, hr, rfl⟩ | ⟨t', ht', rfl⟩
  · have h5 : √(spacePoint (r, 0) 0 ^ 2 + spacePoint (r, 0) 1 ^ 2) = r := by
      simp [spacePoint, Real.sqrt_sq hr.1]
    exact absurd (h5 ▸ hp.1) (hr.2.trans_lt (hR hs)).not_ge
  · rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht'.1.le).le] at hp
    obtain ⟨z', hz', hzz⟩ : ∃ z', N.neckTime k z' = t' ∧ z'.im = z.im := by
      refine ⟨edgeCoord (zeroSign k) ⟨(μ * t' - N.delay k) / (1 - 2 * ε), z.im⟩,
        (neckTime_eq_iff hμ hε.2).2 ?_, rfl⟩
      rw [edgeCoord_edgeCoord (by cases k <;> simp [zeroSign])]
    have h4 : N.neckTime k z' ∈ Ioo 0 d := hz' ▸ ⟨ht'.1, ht'.2.trans_lt ht⟩
    have h5 := h.eq_neck hμ hε.2 (by linarith) hk h4
    have h6 := h.re_mem_Ioo hμ hε.2 hk (Ioo_subset_Icc_self h4)
    have h7 {z : ℂ} (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
        z ∈ {z : ℂ | z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))} := by
      rwa [mem_ofPred, ← mul_assoc, show (2 * 4 : ℝ) = 8 by norm_num]
    have h8 : z = z' := h.isSurfaceChart.injOn (h7 hz) (h7 h6) <| by
      rw [h5, hz', hzz]
      refine Prod.ext h2 (hpz.symm.trans ?_)
      rw [mul_comm]
      rfl
    rw [h8, hz']
    exact ⟨hR.le_iff_le.1 hp.1, ht'.2⟩

/-- The barrier behind a neck. -/
private theorem isBarrier_neck (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hε : ε ≤ 1 / 4) {r x₀ x₁ : ℝ} (h : IsBarrier α r univ
      {x : ℝ | (edgeCoord (zeroSign k) x).re ∈ R} (fun z => m (edgeCoord (zeroSign k) z)) x₀ x₁)
    (hx₀ : (1 - 2 * ε) * x₀ < -N.delay k) (hm : Continuous m) (hm' : Continuous m')
    (hR : ∀ z : ℂ, N.neckTime k z ∉ Ioo 0 d → (z.re ∈ R' → z.re ∈ R) ∧ m' z = m z)
    (h0 : ∀ s : ℝ, ∫ t in 0..d, m' (edgeCoord (zeroSign k)
      ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)) = ∫ t in 0..d, m (edgeCoord (zeroSign k)
        ((μ * t - N.delay k) / (1 - 2 * ε) + s * I))) :
    IsBarrier α r univ {x : ℝ | (edgeCoord (zeroSign k) x).re ∈ R'}
      (fun z => m' (edgeCoord (zeroSign k) z)) x₀ x₁ := by
  have hc₁ : 0 < 1 - 2 * ε := by linarith
  have he : Continuous (edgeCoord (zeroSign k)) := continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt
  have h1 (z : ℂ) : edgeCoord (zeroSign k) (edgeCoord (zeroSign k) z) = z :=
    edgeCoord_edgeCoord (by cases k <;> simp [zeroSign]) z
  have h2 (z : ℂ) : N.neckTime k (edgeCoord (zeroSign k) z) =
      (N.delay k + (1 - 2 * ε) * z.re) / μ := by rw [neckTime, h1]
  have h3 : μ * d < N.delay k := by nlinarith [N.lt_delay k]
  refine h.congr (s := -N.delay k / (1 - 2 * ε)) (t := (μ * d - N.delay k) / (1 - 2 * ε)) ?_ ?_ ?_
    ?_ (hm.comp he) (hm'.comp he) (fun z _ hz => ?_) fun z _ => ?_
  · rw [le_div_iff₀ hc₁]
    linarith
  · gcongr
    nlinarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc₁.le
  · refine disjoint_left.2 fun x hx hx' => disjoint_left.1 h.disjoint ?_ hx'
    refine (hR _ fun h4 => ?_).1 hx
    rw [h2, ofReal_re] at h4
    have h5 := (div_pos_iff_of_pos_right hμ).1 h4.1
    have h6 : x < x₀ := hx'
    nlinarith
  · refine (hR _ fun h4 => hz ?_).2
    rw [h2] at h4
    have h5 := (div_pos_iff_of_pos_right hμ).1 h4.1
    have h6 := (div_lt_iff₀ hμ).1 h4.2
    exact ⟨(div_lt_iff₀ hc₁).2 (by linarith), (lt_div_iff₀ hc₁).2 (by linarith)⟩
  · have h4 (m : ℂ → ℝ) : ∫ x in -N.delay k / (1 - 2 * ε)..(μ * d - N.delay k) / (1 - 2 * ε),
        m (edgeCoord (zeroSign k) (x + z.im * I)) = μ / (1 - 2 * ε) * ∫ t in 0..d,
          m (edgeCoord (zeroSign k) ((μ * t - N.delay k) / (1 - 2 * ε) + z.im * I)) := by
      have h4 := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := d)
        (fun x : ℝ => m (edgeCoord (zeroSign k) (x + z.im * I))) (μ / (1 - 2 * ε))
          (-N.delay k / (1 - 2 * ε))
      have h5 (t : ℝ) : μ / (1 - 2 * ε) * t + -N.delay k / (1 - 2 * ε) =
          (μ * t - N.delay k) / (1 - 2 * ε) := by ring
      simp only [h5, mul_zero, zero_add, smul_eq_mul] at h4
      rw [← h4]
      push_cast
      rfl
    rw [h4 m, h4 m', h0]

/-- The barrier at the other end of the strip. -/
private theorem isBarrier_neg (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hε : ε ≤ 1 / 4)
    {r x₀ x₁ : ℝ} (h : IsBarrier α r univ {x : ℝ | (edgeCoord (-zeroSign k) x).re ∈ R}
      (fun z => m (edgeCoord (-zeroSign k) z)) x₀ x₁) (hm : Continuous m) (hm' : Continuous m')
    (hR : ∀ z : ℂ, N.neckTime k z ∉ Ioo 0 d → (z.re ∈ R' → z.re ∈ R) ∧ m' z = m z) :
    IsBarrier α r univ {x : ℝ | (edgeCoord (-zeroSign k) x).re ∈ R'}
      (fun z => m' (edgeCoord (-zeroSign k) z)) x₀ x₁ := by
  have he : Continuous (edgeCoord (-zeroSign k)) := continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt
  have h1 (z : ℂ) (hz : z.re ≤ 0) : N.neckTime k (edgeCoord (-zeroSign k) z) ∉ Ioo 0 d :=
    fun h1 => by
      have h2 : (edgeCoord (zeroSign k) (edgeCoord (-zeroSign k) z)).re = 1 - z.re := by
        cases k <;> norm_num [edgeCoord, zeroSign] <;> ring
      rw [neckTime, h2] at h1
      have h3 := (div_lt_iff₀ hμ).1 h1.2
      nlinarith [N.lt_delay k]
  refine h.congr h.nonpos le_rfl le_rfl ?_ (hm.comp he) (hm'.comp he)
    (fun z hz _ => (hR _ (h1 z hz)).2) fun z _ => by simp
  refine disjoint_left.2 fun x hx hx' => disjoint_left.1 h.disjoint ?_ hx'
  exact (hR _ (h1 x (by simpa using (hx'.trans_le h.nonpos).le))).1 hx

/-- **Barriers remain** if the wall of a strip changes in one neck, and its integral along the lines
of this neck remains zero. -/
theorem IsStillStrip.isBarrier_of_neck (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁
    A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ≤ 1 / 4) (hk : k = .inl i ∨ k = .inr j)
    (hm' : Continuous m')
    (hR : ∀ z : ℂ, N.neckTime k z ∉ Ioo 0 d → (z.re ∈ R' → z.re ∈ R) ∧ m' z = m z)
    (h0 : ∀ s : ℝ, ∫ t in 0..d, m' (edgeCoord (zeroSign k)
      ((μ * t - N.delay k) / (1 - 2 * ε) + s * I)) = 0) :
    IsBarrier α (4 * μ) univ R' m' y₀ y₁ ∧
      IsBarrier α (4 * μ) univ {x | 1 - x ∈ R'} (fun z => m' (1 - conj z)) y₃ y₂ := by
  have h1 (z : ℂ) : edgeCoord (-1) z = z := by
    refine Complex.ext ?_ rfl
    simp only [edgeCoord]
    ring
  have h2 (z : ℂ) : edgeCoord 1 z = 1 - conj z := by
    refine Complex.ext ?_ (by simp [edgeCoord])
    simp only [edgeCoord, sub_re, one_re, conj_re]
    ring
  obtain ⟨_, _, _, -, -, -, hw, -⟩ := h.isWallOperator.exists_factors
  have hm := (contDiffOn_univ.1 hw.contDiffOn_mass).continuous
  have h3 (s : ℝ) := (h0 s).trans (h.integral_neck k hk s).symm
  rcases hk with rfl | rfl
  · have hσ : zeroSign (.inl i : Fin g ⊕ Fin g) = 1 := rfl
    constructor
    · simpa [hσ, h1] using N.isBarrier_neg hμ hε (k := .inl i) (R := R) (m := m)
        (by simpa [hσ, h1] using h.left) hm hm' hR
    · simpa [hσ, h2] using N.isBarrier_neck hμ hd hε (k := .inl i) (R := R) (m := m)
        (by simpa [hσ, h2] using h.right) h.lt_delay.2 hm hm' hR h3
  · have hσ : zeroSign (.inr j : Fin g ⊕ Fin g) = -1 := rfl
    constructor
    · simpa [hσ, h1] using N.isBarrier_neck hμ hd hε (k := .inr j) (R := R) (m := m)
        (by simpa [hσ, h1] using h.left) h.lt_delay.1 hm hm' hR h3
    · simpa [hσ, h2] using N.isBarrier_neg hμ hε (k := .inr j) (R := R) (m := m)
        (by simpa [hσ, h2] using h.right) hm hm' hR

end AlignedField

end SeibergWitten.HeegaardPlug
