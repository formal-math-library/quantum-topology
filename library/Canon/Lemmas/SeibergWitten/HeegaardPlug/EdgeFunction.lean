/-
Functions that are one along the surface of a holomorphic disc behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The surface of a disc behind the pages

The surface of a holomorphic disc goes on behind the pages, along the lines of an aligned field and
the axes of its handles. There are functions that are one on this part of the surface, except for a
neighbourhood of the zeros, and zero on the rest of the surface, except for a neighbourhood of the
ends of the pages.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeFunction`: these functions.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isEdgeFunction`: they exist.
* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeFunction.cases`: the points of the surface where
  such a function is not zero.
-/

open Complex Metric Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B x r₁ r₂ : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- The function `θ` is one on the lines behind the pages, and on the axes of the handles from the
distance `r₂` from the zeros on. It is zero in the balls of radius `r₁` about the zeros, in the
pages except for the distance `x` from their ends, outside the plug, and near the short orbit. -/
structure IsEdgeFunction (x r₁ r₂ : ℝ) (θ : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ
  mem_Icc (y : M) : θ y ∈ Icc (0 : ℝ) 1
  line_eq {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j))
    (ht : 0 ≤ p.2) : θ (N.line j p) = 1
  axis_eq {j : Fin g ⊕ Fin g} {r : ℝ} (hr : r ∈ Ico r₂ B) :
    θ (N.handle j (spacePoint (r, 0))) = 1
  ball_eq {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 r₁) :
    θ (N.handle j p) = 0
  page_eq {y : M} (hy : y ∈ F.slab (1 + ε + x) (2 - ε - x)) : θ y = 0
  back_eq {y : M} (hy : y ∈ F.slab (5 / 2) (T + 1 / 2)) : θ y = 0
  short_eq {y : M} (hy : ‖F.winding y‖ ≤ 1 / 2) : θ y = 0

/-- The points of the axis. -/
private theorem norm_axis {r : ℝ} (hr : 0 ≤ r) : ‖spacePoint (r, 0)‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr]
  simp

/-- **The points of the surface** where such a function is not zero are near the ends of the pages,
or behind them. -/
theorem IsEdgeFunction.cases {θ : M → ℝ} (h : N.IsEdgeFunction x r₁ r₂ θ) (hε : 0 < ε)
    {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {p : ℝ × M}
    (hp : p ∈ N.surface q ξ) (hθ : θ p.2 ≠ 0) :
    (∃ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) \ Icc (ε + x) (1 - ε - x) ∧
      ∃ s ∈ points (narrowDisc ε μ q ζ), s ≠ c.symm 0 ∧ discMap F.height F.page (ζ, s) = p) ∨
    (∃ j, ∃ t ∈ Ico 0 (N.delay j), N.line j (ξ j (p.1, t), t) = p.2) ∨
    ∃ j, ∃ r ∈ Ioc r₁ (H.radius 0), N.handle j (spacePoint (r, 0)) = p.2 := by
  obtain (⟨ζ, hζ, s, hs, h0, rfl⟩ | h1) | ⟨j, r, hr, hrp⟩ := hp
  · refine .inl ⟨ζ, ⟨hζ, fun hζ' => hθ (h.page_eq ?_)⟩, s, hs, h0, rfl⟩
    have h1 : (s, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo
      (q := (s, 2 - ζ.re)) h0 ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    exact F.mem_slab ⟨by linarith [hζ'.2], by linarith [hζ'.1]⟩ (F.winding_page _ h1)
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨j, r, ⟨not_le.1 fun h1 => hθ ?_, hr.2⟩, hrp⟩)
    rw [← hrp]
    exact h.ball_eq (mem_closedBall_zero_iff.2 ((norm_axis hr.1).trans_le h1))

/-- **These functions exist.** -/
theorem exists_isEdgeFunction [T2Space M] [CompactSpace M] (hT : 6 < T) (hμ : 0 < μ) (hδ : 0 < δ)
    (hε : ε ∈ Ioc 0 (1 / 4))
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) (hx : 0 < x)
    (hr : r₁ < r₂) (hr₀ : 0 < r₂) (hr₂ : r₂ ≤ H.radius 0) (hB : r₂ < B) :
    ∃ θ, N.IsEdgeFunction x r₁ r₂ θ := by
  have hw := F.contMDiff_winding.continuous
  -- the points where the function is zero
  let U (j : Fin g ⊕ Fin g) (s : Set (EuclideanSpace ℝ (Fin 3))) : Set M := N.handle j '' s
  have hsrc (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  let A₀ : Set M := (⋃ j, U j (closedBall 0 r₁)) ∪ F.slab (1 + ε + x) (2 - ε - x) ∪
    F.slab (5 / 2) (T + 1 / 2) ∪ {y | ‖F.winding y‖ ≤ 1 / 2}
  have hA₀ : IsClosed A₀ := by
    refine (((isClosed_iUnion_of_finite fun j => ?_).union
      (F.isCompact_slab _ _).isClosed).union (F.isCompact_slab _ _).isClosed).union
        (isClosed_le hw.norm continuous_const)
    refine ((isCompact_closedBall 0 r₁).image_of_continuousOn
      ((N.handle j).continuousOn.mono ?_)).isClosed
    rw [hsrc]
    exact closedBall_subset_ball (hr.trans hB)
  -- the points where it is one
  let A₁ : Set M := {y | 3 / 4 ≤ ‖F.winding y‖} ∩
    (F.slab (3 / 4) (1 + ε) ∪ F.slab (2 - ε) (9 / 4)) ∩ ⋂ j, (U j (ball 0 r₂))ᶜ
  have hA₁ : IsClosed A₁ := by
    refine ((isClosed_le continuous_const hw.norm).inter
      ((F.isCompact_slab _ _).isClosed.union (F.isCompact_slab _ _).isClosed)).inter
        (isClosed_iInter fun j => IsOpen.isClosed_compl ?_)
    refine (N.handle j).isOpen_image_of_subset_source isOpen_ball ?_
    rw [hsrc]
    exact ball_subset_ball hB.le
  have hd : Disjoint A₀ A₁ := by
    refine disjoint_left.2 fun y h0 h1 => ?_
    have hy' : 3 / 4 ≤ ‖F.winding y‖ := h1.1.1
    have hy : F.winding y ≠ 0 := norm_pos_iff.1 (by linarith)
    have key {s t s' t' : ℝ} (h : y ∈ F.slab s t) (h' : y ∈ F.slab s' t') (hs : 3 / 4 ≤ s)
        (hs' : 3 / 4 ≤ s') (ht : t ≤ T + 1 / 2) (ht' : t' ≤ T + 1 / 2) :
        ∃ z, z ∈ Icc s t ∧ z ∈ Icc s' t' := by
      obtain ⟨k, z, hz, h2⟩ := F.exists_winding_eq (by linarith) h hy
      obtain ⟨k', z', hz', h3⟩ := F.exists_winding_eq (by linarith) h' hy
      obtain rfl := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [hz.1, hz'.2],
        by linarith [hz.2, hz'.1]⟩) (h2.symm.trans h3)
      exact ⟨z, hz, hz'⟩
    obtain ((h0 | h0) | h0) | h0 := h0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h0
      exact mem_iInter.1 h1.2 j (image_mono (closedBall_subset_ball hr) hj)
    · obtain h2 | h2 := h1.1.2
      all_goals
        obtain ⟨z, hz, hz'⟩ := key h0 h2 (by linarith [hε.1]) (by linarith [hε.2])
          (by linarith [hε.1]) (by linarith [hε.2])
        linarith [hz.1, hz.2, hz'.1, hz'.2]
    · obtain h2 | h2 := h1.1.2
      all_goals
        obtain ⟨z, hz, hz'⟩ := key h0 h2 (by linarith) (by linarith [hε.2]) (by linarith)
          (by linarith [hε.2])
        linarith [hz.1, hz.2, hz'.1, hz'.2, hε.2]
    · linarith [show ‖F.winding y‖ ≤ 1 / 2 from h0]
  obtain ⟨θ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3) hA₀ hA₁ hd
  have hmem {j} {z : ℂ} {t : ℝ} (hz : |z.im| < δ) (ht : (P j z, t) ∈ F.page.source)
      (hyA : F.page (P j z, t) ∈ A ∨ t = 1 + ε ∨ t = 2 - ε)
      (hU : ∀ i, F.page (P j z, t) ∉ U i (ball 0 r₂)) : F.page (P j z, t) ∈ A₁ := by
    have h3 := (F.page_source ▸ ht).2.1
    refine ⟨⟨?_, ?_⟩, mem_iInter.2 hU⟩
    · show 3 / 4 ≤ ‖F.winding _‖
      rw [N.norm_winding_page hz ht]
      norm_num
    · by_cases h4 : t ≤ 1 + ε
      · exact .inl (F.mem_slab ⟨h3.1.le, h4⟩ (F.winding_page _ ht))
      · refine .inr (F.mem_slab ⟨not_lt.1 fun h5 => ?_, h3.2.le⟩ (F.winding_page _ ht))
        obtain h6 | rfl | rfl := hyA
        exacts [hA _ ht ⟨not_le.1 h4, h5⟩ h6, h4 le_rfl, lt_irrefl _ h5]
  refine ⟨θ, θ.contMDiff, h2, fun {j p} hp ht => ?_, fun {j r} hr => ?_, fun {j p} hp => h0 ?_,
    fun {y} hy => h0 (.inl (.inl (.inr hy))), fun {y} hy => h0 (.inl (.inr hy)),
    fun {y} hy => h0 (.inr hy)⟩
  · have hz : |p.1.im| < δ := hp.2.trans_le (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right p.2 0]) hμ.le)))
    have hU (i) : N.line j p ∉ U i (ball 0 r₂) := by
      rintro ⟨y, hy, hyp⟩
      obtain rfl | hij := eq_or_ne i j
      · exact N.line_notMem i p hp ⟨y, ball_subset_closedBall (ball_subset_ball hr₂ hy), hyp⟩
      · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source
          (hsrc i ▸ ball_subset_ball hB.le hy))) (.inr ⟨p, hp, hyp.symm⟩)
    obtain ht | ht := ht.eq_or_lt
    · have h3 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by positivity⟩
      have h4 := N.line_eq_page j p.1 0 hz h3
      rw [show ((p.1, 0) : ℂ × ℝ) = p from Prod.ext rfl ht] at h4
      rw [h4] at hU ⊢
      refine h1 (hmem hz (N.page_mem j p.1 0 hz h3) (.inr ?_) hU)
      rcases j with j | j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr]
      exacts [.inl (by ring), .inr (by ring)]
    · obtain ⟨t, h3, h4⟩ := N.exists_page_eq_line j p hp
      have h5 := N.line_mem j p hp ht
      rw [← h4] at hU h5 ⊢
      exact h1 (hmem hz h3 (.inl h5) hU)
  · have hr' : spacePoint (r, 0) ∈ (N.handle j).source := by
      rw [hsrc, mem_ball_zero_iff, norm_axis (hr₀.le.trans hr.1)]
      exact hr.2
    have hU (i) : N.handle j (spacePoint (r, 0)) ∉ U i (ball 0 r₂) := by
      rintro ⟨y, hy, hyp⟩
      have hy' : y ∈ (N.handle i).source := hsrc i ▸ ball_subset_ball hB.le hy
      obtain rfl | hij := eq_or_ne i j
      · rw [(N.handle i).injOn hy' hr' hyp, mem_ball_zero_iff, norm_axis (hr₀.le.trans hr.1)] at hy
        exact hr.1.not_gt hy
      · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source hy'))
          (.inl (hyp ▸ (N.handle j).map_source hr'))
    obtain ⟨t, h3, h4⟩ := N.exists_page_eq_axis j r ⟨hr₀.trans_le hr.1, hr.2⟩
    have h5 := N.handle_subset j ((N.handle j).map_source hr')
    rw [← h4] at hU h5 ⊢
    exact h1 (hmem (by simpa using hδ) h3 (.inl h5) hU)
  · exact .inl (.inl (.inl (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))

end SeibergWitten.HeegaardPlug.AlignedField
