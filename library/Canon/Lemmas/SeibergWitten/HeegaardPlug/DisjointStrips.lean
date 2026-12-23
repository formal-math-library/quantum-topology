/-
The strips of lines that do not move are disjoint.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillStrip

/-!
# Still strips are disjoint

The strips of lines that do not move cross the pages at different points, and behind the pages they
run into different handles. So they are disjoint.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.eq_of_isStillStrip`
-/

open Complex HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {v : M → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {a₀ b₁ K κ α : ℝ}

section One

variable {i i' : Fin g} {u : ℂ} {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ} {m c' : ℂ → ℝ}
  {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}

/-- Between an edge and the axis of the handle behind it, a still strip is on the lines that run
into this handle. -/
theorem IsStillStrip.exists_line_eq
    (h : N.IsStillStrip v y x a₀ b₁ i i' K κ α u F₁ E R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ)
    (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) {k : Fin g ⊕ Fin g} (hk : k = .inl i ∨ k = .inr i')
    {z : ℂ} (hkz : (edgeCoord (zeroSign k) z).re ≤ 0) (ht : 0 < N.neckTime k z) :
    ∃ p ∈ lineDomain δ μ (-δ) (N.delay k), N.line k p = (F₁ z).2 ∧
      p.2 = -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 : ((N.guide k fun _ => x k).curve
      (0, -(1 - 2 * ε) * (edgeCoord (zeroSign k) z).re)).im = 0 := by
    simp [guide, edgeGuide, edgeCurve]
  have h2 : 0 < N.delay k + (1 - 2 * ε) * (edgeCoord (zeroSign k) z).re :=
    (div_pos_iff_of_pos_right hμ).1 ht
  refine ⟨_, ⟨⟨?_, ?_⟩, ?_⟩, (congrArg Prod.snd (h.line k hk z hkz ht)).symm, rfl⟩
  · simp only
    nlinarith
  · simp only
    linarith
  · simp only [h1, abs_zero]
    positivity

/-- Behind an edge the points of a still strip are on the lines that run into the handle there, or
in this handle. -/
theorem IsStillStrip.mem_of_nonpos
    (h : N.IsStillStrip v y x a₀ b₁ i i' K κ α u F₁ E R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hμ : 0 < μ)
    (hδ : 0 < δ) (hε : ε ∈ Ioc 0 (1 / 4)) (ha₀ : 0 ≤ a₀) (hB : H.radius 0 < B)
    {k : Fin g ⊕ Fin g} (hk : k = .inl i ∨ k = .inr i') {z : ℂ}
    (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) (hkz : (edgeCoord (zeroSign k) z).re ≤ 0) :
    (F₁ z).2 ∈ (N.handle k).target ∪ N.line k '' lineDomain δ μ (-δ) (N.delay k) ∧
      ((edgeCoord (zeroSign k) z).re < 0 → (F₁ z).2 ∈ A) := by
  by_cases ht : 0 < N.neckTime k z
  · obtain ⟨p, hp, h1, h2⟩ := h.exists_line_eq hμ hδ hε hk hkz ht
    refine ⟨.inr ⟨p, hp, h1⟩, fun h3 => ?_⟩
    rw [← h1]
    refine N.line_mem k p hp ?_
    have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
    nlinarith
  · obtain ⟨⟨r, hr, h1⟩, -⟩ := h.axis k hk z hz (not_lt.1 ht)
    have h2 : spacePoint (r, 0) ∈ ball 0 B := by
      have h3 := norm_spacePoint_sq ((r : ℂ), 0)
      simp only [norm_real, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at h3
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]
    have h3 : (F₁ z).2 ∈ (N.handle k).target := by
      rw [h1]
      exact (N.handle k).map_source ((N.isScaled k).source_eq ▸ h2)
    exact ⟨.inl h3, fun _ => N.handle_subset k h3⟩

/-- Between the edges a still strip is on the pages. -/
theorem IsStillStrip.exists_page_eq
    (h : N.IsStillStrip v y x a₀ b₁ i i' K κ α u F₁ E R m c' A₁ A₁' Q y₀ y₁ y₂ y₃)
    (hε : ε ∈ Ioc 0 (1 / 4)) (hP : P (.inl i) (x (.inl i)) ≠ c.symm 0) {z : ℂ}
    (hz : z.re ∈ Icc 0 1) : ∃ t : ℝ, (P (.inl i) (x (.inl i)), t) ∈ F.page.source ∧
      F.page (P (.inl i) (x (.inl i)), t) = (F₁ z).2 ∧
      (z.re ∈ Ioo 0 1 → t ∈ Ioo (1 + ε) (2 - ε)) := by
  have hε' : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 := mul_nonneg hε'.le hz.1
  have h2 := mul_le_of_le_one_right hε'.le hz.2
  refine ⟨2 - (ε + (1 - 2 * ε) * z.re), PlugField.mem_page_source_of_mem_Ioo hP
    ⟨by simp only; linarith [hε.1], by simp only; linarith [hε.1]⟩, ?_, fun hz => ?_⟩
  · rw [h.page z hz]
    refine congrArg (fun t : ℝ => F.page (P (.inl i) (x (.inl i)), 2 - t)) ?_
    simp
  · have h1 := mul_pos hε' hz.1
    have h2 := mul_lt_of_lt_one_right hε' hz.2
    exact ⟨by linarith, by linarith⟩

end One

/-- **Still strips are disjoint**. -/
theorem eq_of_isStillStrip {τ : Fin g ≃ Fin g} {u : Fin g → ℂ} {F₁ : Fin g → ℂ → ℝ × M}
    {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Fin g → Set ℝ} {m c' : Fin g → ℂ → ℝ}
    {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ : Fin g ⊕ Fin g → ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hε : ε ∈ Ioc 0 (1 / 4)) (hB : H.radius 0 < B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) (ha₀ : 0 ≤ a₀)
    (hP : ∀ i, P (.inl i) (x (.inl i)) ≠ c.symm 0)
    (hx : Function.Injective fun i => P (.inl i) (x (.inl i)))
    (hS : ∀ i, N.IsStillStrip v y x a₀ b₁ i (τ i) K κ α (u i) (F₁ i) (E i) (R i) (m i) (c' i) (A₁ i)
      (A₁' i) (Q i) (y₀ (.inr (τ i))) (y₁ (.inr (τ i))) (y₁ (.inl i)) (y₀ (.inl i))) {i j : Fin g}
    {z z' : ℂ} (hz : z.re ∈ Ioo (y₁ (.inr (τ i)) - 8 * μ) (1 - y₁ (.inl i) + 8 * μ))
    (hz' : z'.re ∈ Ioo (y₁ (.inr (τ j)) - 8 * μ) (1 - y₁ (.inl j) + 8 * μ))
    (h : F₁ i z = F₁ j z') : i = j ∧ z = z' := by
  obtain rfl : i = j := by
    by_contra hij
    -- the handle behind the edge
    have key {i : Fin g} {z : ℂ} (hz : z.re ∉ Ioo 0 1) : ∃ k : Fin g ⊕ Fin g,
        (k = .inl i ∨ k = .inr (τ i)) ∧ (edgeCoord (zeroSign k) z).re ≤ 0 ∧
          (z.re ∉ Icc 0 1 → (edgeCoord (zeroSign k) z).re < 0) := by
      obtain h0 | h0 := le_or_gt z.re 0
      · refine ⟨.inr (τ i), .inr rfl, ?_, fun h1 => ?_⟩
        · simp only [edgeCoord, zeroSign, Sum.elim_inr]
          linarith
        · have h2 : z.re < 0 := h0.lt_of_ne fun h2 => h1 (by simp [h2])
          simp only [edgeCoord, zeroSign, Sum.elim_inr]
          linarith
      · have h1 : 1 ≤ z.re := not_lt.1 fun h1 => hz ⟨h0, h1⟩
        refine ⟨.inl i, .inl rfl, ?_, fun h2 => ?_⟩
        · simp only [edgeCoord, zeroSign, Sum.elim_inl]
          linarith
        · have h3 : 1 < z.re := h1.lt_of_ne fun h3 => h2 (by simp [← h3])
          simp only [edgeCoord, zeroSign, Sum.elim_inl]
          linarith
    -- one point on a page, the other one behind an edge
    have key' {i j : Fin g} {z z' : ℂ} (hz : z.re ∈ Ioo 0 1) (hz' : z'.re ∉ Icc 0 1)
        (hzj : z'.re ∈ Ioo (y₁ (.inr (τ j)) - 8 * μ) (1 - y₁ (.inl j) + 8 * μ))
        (h : F₁ i z = F₁ j z') : False := by
      obtain ⟨t, h1, h2, h3⟩ := (hS i).exists_page_eq hε (hP i) (Ioo_subset_Icc_self hz)
      obtain ⟨k, hk, h4, h5⟩ := key (i := j) fun h => hz' (Ioo_subset_Icc_self h)
      refine hF _ h1 (h3 hz) ?_
      rw [h2, h]
      exact ((hS j).mem_of_nonpos hμ hδ hε ha₀ hB hk hzj h4).2 (h5 hz')
    by_cases h1 : z.re ∈ Icc 0 1 ∧ z'.re ∈ Icc 0 1
    · obtain ⟨t, h2, h3, -⟩ := (hS i).exists_page_eq hε (hP i) h1.1
      obtain ⟨t', h4, h5, -⟩ := (hS j).exists_page_eq hε (hP j) h1.2
      exact hij (hx (congrArg Prod.fst (F.page.injOn h2 h4 (h3.trans (h ▸ h5.symm)))))
    by_cases h2 : z.re ∈ Ioo 0 1
    · exact key' h2 (fun h3 => h1 ⟨Ioo_subset_Icc_self h2, h3⟩) hz' h
    by_cases h3 : z'.re ∈ Ioo 0 1
    · exact key' h3 (fun h4 => h1 ⟨h4, Ioo_subset_Icc_self h3⟩) hz h.symm
    obtain ⟨k, hk, h4, -⟩ := key (i := i) h2
    obtain ⟨k', hk', h5, -⟩ := key (i := j) h3
    have hkk' : k ≠ k' := by
      obtain rfl | rfl := hk <;> obtain rfl | rfl := hk' <;> simp [hij]
    exact disjoint_left.1 (N.disjoint hkk') ((hS i).mem_of_nonpos hμ hδ hε ha₀ hB hk hz h4).1
      (h ▸ ((hS j).mem_of_nonpos hμ hδ hε ha₀ hB hk' hz' h5).1)
  refine ⟨rfl, (hS i).isSurfaceChart.injOn ?_ ?_ h⟩
  · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩

end SeibergWitten.HeegaardPlug.AlignedField
