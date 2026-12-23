import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryEnds
import Mathlib.Order.Monotone.Union

/-!
# Lenses along boundary arcs

Along a boundary ideal arc of a surface with all marked points on the boundary there is a smooth
arc with the same ends, transversal to the boundary at both, which cuts off a lens: the square
with its two vertical sides collapsed maps into the surface with its bottom side onto the boundary
arc, injectively and free of marked points away from these sides. At each end the lens is a piece
of a box, and between them a part of the band of the arc.

## Main results

* `Canon.IdealArc.exists_boundary_lens`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealArc

open MarkedSurface

variable {S : MarkedSurface}

namespace BoundaryEnds

variable {a : IdealArc S} (D : a.BoundaryEnds)

/-- The band time at relative position `z.1` between the cuts and relative height `z.2`. -/
private def midTime (z : ℝ × ℝ) : ℝ :=
  D.start.cut (z.2 * D.ε) + (z.1 - D.start.stop) / (1 - D.finish.stop - D.start.stop) *
    (-D.finish.cut (z.2 * D.ε) - D.start.cut (z.2 * D.ε))

/-- The lens under the arc: pieces of boxes at the ends and a part of the band between them. -/
theorem exists_lens : ∃ Ψ : ℝ × ℝ → S.carrier,
    ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, Ψ (0, θ) = a 0 ∧ Ψ (1, θ) = a 1) ∧
    InjOn Ψ (Ioo 0 1 ×ˢ Icc 0 1) ∧
    (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ψ z ∉ S.marked) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, Ψ (t, 0) ∈ a.inner) ∧
    (∀ t ∈ Icc 0 D.start.stop, Ψ (t, 1) = D.start.arc t) ∧
    (∀ t ∈ Icc (1 - D.finish.stop) 1, Ψ (t, 1) = D.finish.arc (1 - t)) ∧
    ∀ t ∈ Icc D.start.stop (1 - D.finish.stop), Ψ (t, 1) = D.band (D.midTime (t, 1), D.ε) := by
  have hcross := @box_sides S a D
  have hfree := @notMem_marked_box S a D
  unfold midTime
  obtain ⟨b, hbs, hbi, hbd, hmb, hmk, hsig, B, hBd, hBm, P, Q, hP, hQ, σ₀, σ₁, β₀, β₁, ε, hσ₀,
    hσ₁, hβ₀, hβ₁, hε, E₀, E₁, hflip⟩ := D
  dsimp only at hcross hfree ⊢
  obtain ⟨hs0₀, hsc₀, hcd₀, hd₀⟩ := E₀.lt
  obtain ⟨hs0₁, hsc₁, hcd₁, hd₁⟩ := E₁.lt
  set c₀ := E₀.stop
  set c₁ := E₁.stop
  have hlen : 0 < 1 - c₁ - c₀ := by linarith
  set g₀ := E₀.cut
  set g₁ := E₁.cut
  have hθ : ∀ θ ∈ Icc (0 : ℝ) 1, θ * ε ∈ Icc 0 ε := fun θ h =>
    ⟨mul_nonneg h.1 hε.le, mul_le_of_le_one_left hε.le h.2⟩
  set lin : ℝ × ℝ → ℝ := fun z =>
    g₀ (z.2 * ε) + (z.1 - c₀) / (1 - c₁ - c₀) * (-g₁ (z.2 * ε) - g₀ (z.2 * ε)) with hlin
  have hgap : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < -g₁ (θ * ε) - g₀ (θ * ε) := fun θ h => by
    linarith [(E₀.cut_mem _ (hθ θ h)).2, (E₁.cut_mem _ (hθ θ h)).2]
  have hlinI : ∀ t θ, θ ∈ Icc (0 : ℝ) 1 → t ∈ Icc c₀ (1 - c₁) →
      lin (t, θ) ∈ Icc (g₀ (θ * ε)) (-g₁ (θ * ε)) := fun t θ h ht => by
    have h0 : 0 ≤ (t - c₀) / (1 - c₁ - c₀) := div_nonneg (by linarith [ht.1]) hlen.le
    have h1 : (t - c₀) / (1 - c₁ - c₀) ≤ 1 := (div_le_one hlen).2 (by linarith [ht.2])
    constructor <;> simp only [hlin] <;> nlinarith [hgap θ h]
  have hlinm : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, t < t' → lin (t, θ) < lin (t', θ) :=
    fun θ h t t' htt => by
      have := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (sub_lt_sub_right htt c₀) hlen)
        (hgap θ h)
      simp only [hlin]
      linarith
  set Ψ : ℝ × ℝ → S.carrier := fun z => if z.1 ≤ c₀ then E₀.piece z
    else if z.1 < 1 - c₁ then b (lin z, z.2 * ε) else E₁.piece (1 - z.1, z.2) with hΨdef
  have hΨl : ∀ z : ℝ × ℝ, z.1 ≤ c₀ → Ψ z = E₀.piece z := fun z hz => if_pos hz
  have hΨr : ∀ z : ℝ × ℝ, 1 - c₁ ≤ z.1 → Ψ z = E₁.piece (1 - z.1, z.2) := fun z hz => by
    simp only [hΨdef, if_neg (show ¬ z.1 ≤ c₀ by linarith), if_neg (not_lt.2 hz)]
  have hΨm : ∀ z : ℝ × ℝ, z.1 ∈ Icc c₀ (1 - c₁) → z.2 ∈ Icc (0 : ℝ) 1 →
      Ψ z = b (lin z, z.2 * ε) := by
    rintro ⟨t, θ⟩ ⟨h, h'⟩ hz
    rcases h.eq_or_lt with e | h
    · dsimp only at e
      subst e
      rw [hΨl _ le_rfl, E₀.piece_cut θ hz]
      simp [hlin]
      rfl
    rcases h'.eq_or_lt with e | h'
    · dsimp only at e
      subst e
      rw [hΨr _ le_rfl, sub_sub_cancel, E₁.piece_cut θ hz]
      simp only [hlin, div_self hlen.ne', one_mul, add_sub_cancel]
      rfl
    · simp only [hΨdef, if_neg (not_le.2 h), if_pos h']
  have hΨc : ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = Icc 0 c₀ ×ˢ Icc 0 1 ∪
      (Icc c₀ (1 - c₁) ×ˢ Icc 0 1 ∪ Icc (1 - c₁) 1 ×ˢ Icc 0 1) by
        rw [← union_prod, ← union_prod, Icc_union_Icc_eq_Icc (by linarith) (by linarith),
          Icc_union_Icc_eq_Icc (by linarith) (by linarith)]]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
    · exact E₀.continuousOn_piece.congr fun z hz => hΨl z hz.1.2
    · refine (hbs.continuousOn.comp (ContinuousOn.prodMk ?_ (by fun_prop)) fun z hz =>
        (hθ _ hz.2).1).congr fun z hz => hΨm z hz.1 hz.2
      have hg₀ := E₀.continuousOn_cut.comp (f := fun z : ℝ × ℝ => z.2 * ε) (by fun_prop)
        fun z (hz : z ∈ Icc c₀ (1 - c₁) ×ˢ Icc (0 : ℝ) 1) => hθ _ hz.2
      have hg₁ := E₁.continuousOn_cut.comp (f := fun z : ℝ × ℝ => z.2 * ε) (by fun_prop)
        fun z (hz : z ∈ Icc c₀ (1 - c₁) ×ˢ Icc (0 : ℝ) 1) => hθ _ hz.2
      exact hg₀.add ((by fun_prop : Continuous fun z : ℝ × ℝ =>
        (z.1 - c₀) / (1 - c₁ - c₀)).continuousOn.mul (hg₁.neg.sub hg₀))
    · refine (E₁.continuousOn_piece.comp (f := fun z : ℝ × ℝ => (1 - z.1, z.2)) (by fun_prop)
        fun z hz => ?_).congr fun z hz => hΨr z hz.1.1
      exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  -- a point under the arc is of one of three kinds
  have hkind : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z ∈ Ioc 0 c₀ ×ˢ Icc (0 : ℝ) 1 ∨
      z.1 ∈ Ioo c₀ (1 - c₁) ∨ (1 - z.1, z.2) ∈ Ioc 0 c₁ ×ˢ Icc (0 : ℝ) 1 := fun z hz => by
    rcases le_or_gt z.1 c₀ with h | h
    · exact .inl ⟨⟨hz.1.1, h⟩, hz.2⟩
    rcases lt_or_ge z.1 (1 - c₁) with h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr ⟨⟨by linarith [hz.1.2], by linarith⟩, hz.2⟩)
  have hAB : ∀ z ∈ Ioc 0 c₀ ×ˢ Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ, w.1 ∈ Ioo c₀ (1 - c₁) →
      w.2 ∈ Icc (0 : ℝ) 1 → E₀.piece z ≠ b (lin w, w.2 * ε) := by
    rintro z hz ⟨t, θ⟩ ht h e
    obtain ⟨h1, h2⟩ := hlinI t θ h (Ioo_subset_Icc_self ht)
    have := E₀.eq_cut z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩ _ (hθ θ h) _
      ⟨h1, h2.trans (by linarith [(E₁.cut_mem _ (hθ θ h)).1])⟩ e
    have hlt := hlinm θ h c₀ t ht.1
    simp only [hlin, sub_self, zero_div, zero_mul, add_zero] at hlt this
    linarith
  have hCB : ∀ z ∈ Ioc 0 c₁ ×ˢ Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ, w.1 ∈ Ioo c₀ (1 - c₁) →
      w.2 ∈ Icc (0 : ℝ) 1 → E₁.piece z ≠ b (lin w, w.2 * ε) := by
    rintro z hz ⟨t, θ⟩ ht h e
    obtain ⟨h1, h2⟩ := hlinI t θ h (Ioo_subset_Icc_self ht)
    have := E₁.eq_cut z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩ _ (hθ θ h) (-lin (t, θ))
      ⟨le_neg_of_le_neg h2, by linarith [(E₀.cut_mem _ (hθ θ h)).1]⟩
      (by rw [neg_neg]; exact e)
    have hlt := hlinm θ h t (1 - c₁) ht.2
    simp only [hlin, div_self hlen.ne', one_mul, add_sub_cancel] at hlt this
    linarith
  have hAC : ∀ z ∈ Ioc 0 c₀ ×ˢ Icc (0 : ℝ) 1, ∀ w ∈ Ioc 0 c₁ ×ˢ Icc (0 : ℝ) 1,
      E₀.piece z ≠ E₁.piece w := fun z hz w hw e => by
    obtain ⟨hN, h1⟩ := E₀.piece_mem z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩
    obtain ⟨hN', h2⟩ := E₁.piece_mem w ⟨Ioc_subset_Icc_self hw.1, hw.2⟩
    rw [← e] at hN' h2
    exact hcross hN hN' hz.1.1 hw.1.1 h1 h2
  have hBm' : ∀ z : ℝ × ℝ, z.1 ∈ Ioo c₀ (1 - c₁) → z.2 ∈ Icc (0 : ℝ) 1 →
      Ψ z = b (lin z, z.2 * ε) := fun z h h' => hΨm z (Ioo_subset_Icc_self h) h'
  have hr' : ∀ z : ℝ × ℝ, (1 - z.1, z.2) ∈ Ioc 0 c₁ ×ˢ Icc (0 : ℝ) 1 →
      Ψ z = E₁.piece (1 - z.1, z.2) := fun z h => hΨr z (by linarith [h.1.2])
  have hΨi : InjOn Ψ (Ioo 0 1 ×ˢ Icc 0 1) := by
    intro z hz w hw e
    rcases hkind z hz with h | h | h <;> rcases hkind w hw with h' | h' | h'
    · rw [hΨl z h.1.2, hΨl w h'.1.2] at e
      exact E₀.injOn_piece h h' e
    · rw [hΨl z h.1.2, hBm' w h' hw.2] at e
      exact absurd e (hAB z h w h' hw.2)
    · rw [hΨl z h.1.2, hr' w h'] at e
      exact absurd e (hAC z h _ h')
    · rw [hBm' z h hz.2, hΨl w h'.1.2] at e
      exact absurd e.symm (hAB w h' z h hz.2)
    · rw [hBm' z h hz.2, hBm' w h' hw.2] at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hbi (hθ _ hz.2).1 (hθ _ hw.2).1 e)
      obtain ⟨t, θ⟩ := z
      obtain ⟨t', θ'⟩ := w
      obtain rfl : θ = θ' := mul_right_cancel₀ hε.ne' e₂
      rcases lt_trichotomy t t' with l | l | l
      · exact absurd e₁ (hlinm θ hz.2 t t' l).ne
      · rw [l]
      · exact absurd e₁ (hlinm θ hz.2 t' t l).ne'
    · rw [hBm' z h hz.2, hr' w h'] at e
      exact absurd e.symm (hCB _ h' z h hz.2)
    · rw [hr' z h, hΨl w h'.1.2] at e
      exact absurd e.symm (hAC w h' _ h)
    · rw [hr' z h, hBm' w h' hw.2] at e
      exact absurd e (hCB _ h w h' hw.2)
    · rw [hr' z h, hr' w h'] at e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (E₁.injOn_piece h h' e)
      exact Prod.ext (sub_right_injective e₁) e₂
  refine ⟨Ψ, hΨc, fun θ h => ⟨?_, ?_⟩, hΨi, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hΨl (0, θ) (show (0 : ℝ) ≤ c₀ by linarith), E₀.piece_zero θ h, hP]
  · rw [hΨr (1, θ) (show 1 - c₁ ≤ (1 : ℝ) by linarith), sub_self, E₁.piece_zero θ h, hQ]
  · rcases hkind z hz with h | h | h
    · obtain ⟨hN, e⟩ := E₀.piece_mem z ⟨Ioc_subset_Icc_self h.1, h.2⟩
      rw [hΨl z h.1.2]
      exact hfree P hN h.1.1 e
    · rw [hBm' z h hz.2]
      exact hmk _ (hθ _ hz.2).1
    · obtain ⟨hN, e⟩ := E₁.piece_mem (1 - z.1, z.2) ⟨Ioc_subset_Icc_self h.1, h.2⟩
      rw [hr' z h]
      exact hfree Q hN h.1.1 e
  · rcases hkind (t, 0) ⟨ht, left_mem_Icc.2 zero_le_one⟩ with h | h | h
    · obtain ⟨x, e⟩ := E₀.piece_edge t h.1
      rw [hΨl (t, 0) h.1.2, e]
      exact hsig x
    · rw [hBm' (t, 0) h (left_mem_Icc.2 zero_le_one), zero_mul]
      exact hsig _
    · obtain ⟨x, e⟩ := E₁.piece_edge (1 - t) h.1
      rw [hr' (t, 0) h, e]
      exact hsig _
  · rw [hΨl (t, 1) ht.2]
    exact E₀.piece_top t ht
  · rw [hΨr (t, 1) ht.1]
    exact E₁.piece_top (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hΨm (t, 1) ht (right_mem_Icc.2 zero_le_one)]
    simp only [hlin, one_mul]

end BoundaryEnds

/-- Along a boundary ideal arc runs a smooth arc, transversal to the boundary at the two ends,
which cuts off a lens. -/
theorem exists_boundary_lens (a : IdealArc S) (hb : S.BoundaryMarked) (ha : a.IsBoundary) :
    ∃ (γ : ℝ → S.carrier) (Ψ : ℝ × ℝ → S.carrier) (τ : ℝ → ℝ),
      ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0) ∧
      (∀ e, endVelocity S γ e 0 ≠ 0) ∧
      (γ 0 = γ 1 → ∀ r : ℝ, endVelocity S γ false ≠ r • endVelocity S γ true) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧
      (ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧ τ 0 = 0 ∧ τ 1 = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t = Ψ (τ t, 1)) ∧
      ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, Ψ (0, θ) = a 0 ∧ Ψ (1, θ) = a 1) ∧
      InjOn Ψ (Ioo 0 1 ×ˢ Icc 0 1) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ψ z ∉ S.marked) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Ψ (t, 0) ∈ a.inner := by
  obtain ⟨D⟩ := a.exists_boundaryEnds hb ha
  obtain ⟨γ, s, hγs, hv, htr, hdist, hint, hsc, hsm, hsc₀', hsc₁', hγl, hγr, hγm⟩ :=
    D.exists_arc hb
  obtain ⟨Ψ, hΨc, hΨe, hΨi, hΨm', hΨb, hΨl, hΨr, hΨt⟩ := D.exists_lens
  obtain ⟨hs0₀, hsc₀, hcd₀, hd₀⟩ := D.start.lt
  obtain ⟨hs0₁, hsc₁, hcd₁, hd₁⟩ := D.finish.lt
  set c₀ := D.start.stop with hc₀
  set c₁ := D.finish.stop with hc₁
  set g₀ := D.start.cut D.ε with hg₀
  set g₁ := D.finish.cut D.ε with hg₁
  set G := -g₁ - g₀ with hGdef
  have hG : 0 < G := by
    have h := D.ε_pos.le
    linarith [(D.start.cut_mem D.ε ⟨h, le_rfl⟩).2, (D.finish.cut_mem D.ε ⟨h, le_rfl⟩).2,
      D.β₀_neg, D.β₁_neg]
  set τ : ℝ → ℝ := fun t => if t ≤ c₀ then t
    else if t < 1 - c₁ then c₀ + (s t - g₀) / G * (1 - c₁ - c₀) else t with hτdef
  have hτm : ∀ t ∈ Icc c₀ (1 - c₁), τ t = c₀ + (s t - g₀) / G * (1 - c₁ - c₀) := by
    rintro t ⟨h, h'⟩
    rcases h.eq_or_lt with rfl | h
    · simp [hτdef, hsc₀']
    rcases h'.eq_or_lt with rfl | h'
    · rw [hsc₁', div_self hG.ne']
      simp only [hτdef, if_neg (not_le.2 h), if_neg (lt_irrefl _)]
      ring
    · simp only [hτdef, if_neg (not_le.2 h), if_pos h']
  have hτl : ∀ t ≤ c₀, τ t = t := fun t ht => if_pos ht
  have hτr : ∀ t, 1 - c₁ ≤ t → τ t = t := fun t ht => by
    simp only [hτdef, if_neg (show ¬ t ≤ c₀ by linarith), if_neg (not_lt.2 ht)]
  have hτc : ContinuousOn τ (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ c₀ by linarith) (show c₀ ≤ 1 by linarith),
      ← Icc_union_Icc_eq_Icc (show c₀ ≤ 1 - c₁ by linarith) (show 1 - c₁ ≤ 1 by linarith)]
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr fun t ht => hτl t ht.2)
      (ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun t ht => hτr t ht.1)
        isClosed_Icc isClosed_Icc) isClosed_Icc (isClosed_Icc.union isClosed_Icc)
    refine (continuousOn_const.add (((ContinuousOn.sub (fun t ht => ?_) continuousOn_const
      ).div_const _).mul continuousOn_const)).congr hτm
    exact hsc t ht
  have hτmono : StrictMonoOn τ (Icc 0 1) := by
    have hA : StrictMonoOn τ (Icc 0 c₀) := strictMonoOn_id.congr fun t ht => (hτl t ht.2).symm
    have hM : StrictMonoOn τ (Icc c₀ (1 - c₁)) := fun x hx y hy hxy => by
      rw [hτm x hx, hτm y hy]
      have := hsm hx hy hxy
      have : 0 < 1 - c₁ - c₀ := by linarith
      gcongr
    have hC : StrictMonoOn τ (Icc (1 - c₁) 1) :=
      strictMonoOn_id.congr fun t ht => (hτr t ht.1).symm
    have h1 := StrictMonoOn.union hA hM (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
    rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h1
    have h2 := StrictMonoOn.union h1 hC (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h2
  have hγΨ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = Ψ (τ t, 1) := by
    intro t ht
    rcases le_or_gt t c₀ with h | h
    · rw [hγl t h, hτl t h, hΨl t ⟨ht.1, h⟩]
    rcases le_or_gt (1 - c₁) t with h' | h'
    · rw [hγr t h', hτr t h', hΨr t ⟨h', ht.2⟩]
    · have hI : t ∈ Icc c₀ (1 - c₁) := ⟨h.le, h'.le⟩
      obtain ⟨h1, h2⟩ : g₀ ≤ s t ∧ s t ≤ -g₁ :=
        ⟨hsc₀' ▸ hsm.monotoneOn (left_mem_Icc.2 (by linarith)) hI h.le,
          hsc₁' ▸ hsm.monotoneOn hI (right_mem_Icc.2 (by linarith)) h'.le⟩
      have h3 : 0 ≤ (s t - g₀) / G := div_nonneg (by linarith) hG.le
      have h4 : (s t - g₀) / G ≤ 1 := (div_le_one hG).2 (by linarith)
      rw [hγm t hI, hΨt _ (by rw [hτm t hI]; exact ⟨by nlinarith, by nlinarith⟩), hτm t hI]
      simp only [BoundaryEnds.midTime, ← hc₀, ← hc₁, ← hg₀, ← hg₁, one_mul]
      congr 2
      have : 1 - c₁ - c₀ ≠ 0 := by linarith
      field_simp
      rw [hGdef]
      ring
  exact ⟨γ, Ψ, τ, hγs, hv, htr, hdist, hint,
    ⟨hτc, hτmono, hτl 0 (by linarith), hτr 1 (by linarith)⟩, hγΨ, hΨc, hΨe, hΨi, hΨm', hΨb⟩

end Canon.IdealArc
