/-
Logarithms on an open book.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Logarithms on an open book

A nowhere vanishing function on a manifold with an open book has a continuous logarithm if it has
one on a closed page.  Each half of the book shrinks to the page when its pages are turned back, and
the halves meet in two pages, a connected set.

## Main results

* `RefinedNotions.OpenBookClass.hasLogOn_univ`: the logarithm.
-/

open Set Function Filter Topology FurtherProofs.ContactClass ContinuousLog
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A turn by a bounded angle that is continuous off the binding is continuous. -/
theorem continuousAt_turn (h : IsTurnedBook o T ρ H) {X : Type*} [TopologicalSpace X] {y : X → M}
    {s : X → ℝ} {x₀ : X} (hy : ContinuousAt y x₀) (hs : y x₀ ∉ L.carrier → ContinuousAt s x₀)
    (hb : ∀ x, |s x| ≤ π) : ContinuousAt (fun x => H (s x) (y x)) x₀ := by
  by_cases h0 : y x₀ ∈ L.carrier
  · show Tendsto _ _ (𝓝 (H (s x₀) (y x₀)))
    rw [h.turn_of_mem _ h0]
    intro W hW
    have h1 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := y x₀) (K := Icc (-π) π)
      (P := fun x t => H t x ∈ W) fun t _ => by
        have h2 := (h.contMDiff.continuous.comp continuous_swap).tendsto (y x₀, t)
        refine h2.eventually_mem ?_
        show W ∈ 𝓝 (H t (y x₀))
        rwa [h.turn_of_mem _ h0]
    show ∀ᶠ x in 𝓝 x₀, H (s x) (y x) ∈ W
    filter_upwards [hy.eventually h1] with x hx using hx _ (abs_le.1 (hb x))
  · exact (h.contMDiff.continuous.continuousAt (x := (s x₀, y x₀))).comp
      (f := fun x => (s x, y x)) ((hs h0).prodMk hy)

/-- Half of an open book shrinks to a page. -/
theorem exists_shrinking (h : IsTurnedBook o T ρ H) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ Φ : M × ℝ → M, Continuous Φ ∧ (∀ q, Φ (q, 1) = q) ∧
      ∀ q ∈ L.carrier ∪ {q | 0 ≤ σ * (ρ q).im}, Φ (q, 0) ∈ L.carrier ∪ {q | ρ q = -1} := by
  let θ : M → ℝ := fun q => Real.arccos (-(ρ q).re)
  have hθ : ∀ q ∉ L.carrier, ContinuousAt θ q := fun q hq =>
    Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.comp (h.contMDiffAt_angle q hq).continuousAt).neg
  refine ⟨fun p => H (σ * (max 0 (min 1 (1 - p.2)) * θ p.1)) p.1, continuous_iff_continuousAt.2
    fun p => continuousAt_turn h continuousAt_fst (fun hp => continuousAt_const.mul
      ((by fun_prop : Continuous fun p : M × ℝ => max 0 (min 1 (1 - p.2))).continuousAt.mul
        ((hθ _ hp).comp continuousAt_fst))) fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · have h3 : 0 ≤ max 0 (min 1 (1 - q.2)) := le_max_left _ _
    have h4 : max 0 (min 1 (1 - q.2)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (mul_nonneg h3 (Real.arccos_nonneg _))]
    exact (mul_le_of_le_one_left (Real.arccos_nonneg _) h4).trans (Real.arccos_le_pi _)
  · simp only [sub_self, min_eq_right zero_le_one, max_self, zero_mul, mul_zero]
    exact h.turn_zero q
  · simp only [sub_zero, min_self, max_eq_right zero_le_one, one_mul]
    by_cases h0 : q ∈ L.carrier
    · rw [h.turn_of_mem _ h0]
      exact Or.inl h0
    · refine Or.inr ((h.angle_turn _ h0).trans ?_)
      have h1 : (ρ q).re ^ 2 + (ρ q).im ^ 2 = 1 := by
        rw [← one_pow 2, ← h.norm_angle q h0, Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have h2 : 0 ≤ σ * (ρ q).im := hq.resolve_left h0
      have h3 : Real.sin (θ q) = σ * (ρ q).im := by
        rw [Real.sin_arccos, ← Real.sqrt_sq h2]
        congr 1
        rw [mul_pow, ← sq_abs σ, hσ]
        linear_combination -h1
      have h4 : Real.cos (θ q) = -(ρ q).re :=
        Real.cos_arccos (by nlinarith) (by nlinarith)
      have h5 : (Circle.exp (σ * θ q) : ℂ) = -(starRingEnd ℂ) (ρ q) := by
        rw [Circle.coe_exp]
        refine Complex.ext ?_ ?_
        · rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.conj_re, ← h4]
          rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> simp
        · rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.conj_im, neg_neg]
          rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> simp [h3]
      rw [h5, neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_angle q h0]
      simp

/-- A function without zeros has a logarithm on half of an open book if it has one on a page. -/
theorem hasLogOn_half [CompactSpace M] [T2Space M] (h : IsTurnedBook o T ρ H) {f : M → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) (hlog : HasLogOn f (L.carrier ∪ {q | ρ q = -1})) {σ : ℝ}
    (hσ : |σ| = 1) (hc : IsClosed (L.carrier ∪ {q | 0 ≤ σ * (ρ q).im})) :
    HasLogOn f (L.carrier ∪ {q | 0 ≤ σ * (ρ q).im}) := by
  obtain ⟨Φ, hΦ, hΦ1, hΦ0⟩ := exists_shrinking h hσ
  have := Manifold.metrizableSpace (𝓡 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  exact (HasLogOn.of_homotopy hc.isCompact (fun p => f (Φ p)) (hf.comp hΦ).continuousOn
    (fun p _ => h0 _) (hlog.comp (g := fun q => Φ (q, 0)) (hΦ.comp (by fun_prop)).continuousOn
      hΦ0)).congr fun q _ => congrArg f (hΦ1 q).symm

/-- **Logarithms on an open book.**  A function without zeros has a continuous logarithm if it has
one on a closed page. -/
theorem hasLogOn_univ [CompactSpace M] [T2Space M] [ConnectedSpace M] (hn : 0 < n)
    (h : IsTurnedBook o T ρ H) {f : M → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hlog : HasLogOn f (L.carrier ∪ {q | ρ q = -1})) : HasLogOn f univ := by
  have hK : IsClosed L.carrier := (isCompact_iUnion fun i => (L.periodic i).compact_of_continuous
    Real.two_pi_pos.ne' (L.contMDiff i).continuous).isClosed
  have hc : ∀ σ : ℝ, IsClosed (L.carrier ∪ {q | 0 ≤ σ * (ρ q).im}) := fun σ => by
    refine ⟨isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    obtain ⟨h1, h2⟩ := not_or.1 hq
    have h3 : ContinuousAt (fun q => σ * (ρ q).im) q := continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp (h.contMDiffAt_angle q h1).continuousAt)
    filter_upwards [hK.isOpen_compl.mem_nhds h1, h3.eventually (gt_mem_nhds (not_le.1 h2))]
      with x hx hx' using not_or.2 ⟨hx, hx'.not_ge⟩
  obtain ⟨P, _, _, _, _, _, _, -, j, hj, -, -, hrange, -, -, -⟩ :=
    FarFloer.Contact.exists_pageSurface o hn (fun x hx => ⟨h.contMDiffAt_angle x hx,
      h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩) h.angle_tube
  have hS : IsPreconnected (L.carrier ∪ {q | ρ q = -1}) :=
    (congrArg IsPreconnected hrange).mp (isPreconnected_range hj.continuous)
  have hx : L ⟨0, hn⟩ 0 ∈ L.carrier := mem_iUnion.2 ⟨_, mem_range_self _⟩
  have hinter : (L.carrier ∪ {q | 0 ≤ (1 : ℝ) * (ρ q).im}) ∩
      (L.carrier ∪ {q | 0 ≤ (-1 : ℝ) * (ρ q).im}) =
        (L.carrier ∪ {q | ρ q = -1}) ∪ H π '' (L.carrier ∪ {q | ρ q = -1}) := by
    have him : ∀ q, (ρ q).im = 0 → q ∈ (L.carrier ∪ {q | 0 ≤ (1 : ℝ) * (ρ q).im}) ∩
        (L.carrier ∪ {q | 0 ≤ (-1 : ℝ) * (ρ q).im}) := fun q h1 =>
      ⟨Or.inr (by simp [h1]), Or.inr (by simp [h1])⟩
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hq : q ∈ L.carrier
      · exact Or.inl (Or.inl hq)
      have h3 : 0 ≤ (1 : ℝ) * (ρ q).im := h1.resolve_left hq
      have h4 : 0 ≤ (-1 : ℝ) * (ρ q).im := h2.resolve_left hq
      have h5 : (ρ q).im = 0 := by linarith
      have h6 := Complex.sq_norm (ρ q)
      rw [h.norm_angle q hq, Complex.normSq_apply, h5, mul_zero, add_zero, one_pow,
        eq_comm, mul_self_eq_one_iff] at h6
      rcases h6 with h6 | h6
      · refine Or.inr ⟨H (-π) q, Or.inr ((h.angle_turn _ hq).trans ?_), ?_⟩
        · rw [show ρ q = 1 from Complex.ext h6 h5, mul_one, Circle.coe_exp, Complex.ofReal_neg,
            neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        · rw [← h.map_add, add_neg_cancel, h.turn_zero]
      · exact Or.inl (Or.inr (Complex.ext h6 (by simpa using h5)))
    · rintro ((h1 | h1) | ⟨x, h1 | h1, rfl⟩)
      · exact ⟨Or.inl h1, Or.inl h1⟩
      · exact him q (by rw [show ρ q = -1 from h1]; simp)
      · rw [h.turn_of_mem π h1]
        exact ⟨Or.inl h1, Or.inl h1⟩
      · by_cases hxL : x ∈ L.carrier
        · rw [h.turn_of_mem π hxL]
          exact ⟨Or.inl hxL, Or.inl hxL⟩
        · refine him _ ?_
          rw [h.angle_turn π hxL, show ρ x = -1 from h1, Circle.coe_exp, Complex.exp_pi_mul_I]
          simp
  have h1 := HasLogOn.union (hc 1) (hc (-1)) (hinter ▸ hS.union (L ⟨0, hn⟩ 0) (Or.inl hx)
    ⟨_, Or.inl hx, h.turn_of_mem π hx⟩ (hS.image _ (H π).continuous.continuousOn))
    (hasLogOn_half h hf h0 hlog (by simp) (hc 1)) (hasLogOn_half h hf h0 hlog (by simp) (hc (-1)))
  refine h1.mono fun q _ => ?_
  rcases le_total 0 (ρ q).im with h2 | h2
  · exact Or.inl (Or.inr (by simpa using h2))
  · exact Or.inr (Or.inr (by simpa using h2))

end RefinedNotions.OpenBookClass
