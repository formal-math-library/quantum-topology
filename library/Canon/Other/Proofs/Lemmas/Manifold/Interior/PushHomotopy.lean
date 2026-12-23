import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push

/-!
# Homotopies pushed into the interior

A homotopy inside an open set whose four sides lie in the interior of the manifold is pushed
inward, by an amount that vanishes at the sides only, to one inside the interior with the same
sides.

## Main results

* `Canon.exists_homotopy_interior`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A homotopy on `[0,1] × [a,b]` with values in an open set and interior values on the sides has
an interior version in that set with the same sides. -/
theorem exists_homotopy_interior {W : Set M} (hW : IsOpen W) {a b : ℝ} (hab : a ≤ b)
    {G : ℝ × ℝ → M} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b))
    (hGW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, G p ∈ W)
    (h0 : ∀ t ∈ Icc a b, I.IsInteriorPoint (G (0, t)) ∧ I.IsInteriorPoint (G (1, t)))
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, I.IsInteriorPoint (G (u, a)) ∧ I.IsInteriorPoint (G (u, b))) :
    ∃ G' : ℝ × ℝ → M, ContinuousOn G' (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, G' p ∈ W ∧ I.IsInteriorPoint (G' p)) ∧
      (∀ t ∈ Icc a b, G' (0, t) = G (0, t) ∧ G' (1, t) = G (1, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G' (u, a) = G (u, a) ∧ G' (u, b) = G (u, b) := by
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a b
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨g, hg, hgi⟩ := exists_inward_family (I := I) (hQ.image_of_continuousOn hG)
  -- small pushes stay in the open set
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ G '' Q, g s x ∈ W := by
    refine (hQ.image_of_continuousOn hG).eventually_forall_of_forall_eventually fun x hx => ?_
    refine (hg.contMDiff.continuous.tendsto (0, x)).eventually (hW.mem_nhds ?_)
    obtain ⟨p, hp, rfl⟩ := hx
    simpa [hg.map_zero] using hGW p hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  let c : ℝ × ℝ → ℝ := fun p => δ / 2 * min 1 (p.1 * (1 - p.1) * ((p.2 - a) * (b - p.2)))
  have hc : ∀ p ∈ Q, c p ∈ Metric.ball 0 δ := fun p hp => by
    have h : 0 ≤ p.1 * (1 - p.1) * ((p.2 - a) * (b - p.2)) :=
      mul_nonneg (mul_nonneg hp.1.1 (sub_nonneg.2 hp.1.2))
        (mul_nonneg (sub_nonneg.2 hp.2.1) (sub_nonneg.2 hp.2.2))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (half_pos hδ).le (le_min zero_le_one h))]
    exact (mul_le_of_le_one_right (half_pos hδ).le (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hside : ∀ p, c p = 0 → g (c p) (G p) = G p := fun p h => by rw [h, hg.map_zero]
  refine ⟨fun p => g (c p) (G p), ?_, fun p hp => ⟨hball (hc p hp) _ (mem_image_of_mem G hp), ?_⟩,
    fun t _ => ⟨hside _ (by simp [c]), hside _ (by simp [c])⟩,
    fun u _ => ⟨hside _ (by simp [c]), hside _ (by simp [c])⟩⟩
  · exact hg.contMDiff.continuous.comp_continuousOn
      ((by fun_prop : Continuous c).continuousOn.prodMk hG)
  · rcases eq_or_ne (c p) 0 with h | h
    · show I.IsInteriorPoint (g (c p) (G p))
      rw [hside p h]
      obtain ⟨u, t⟩ := p
      have hz : u * (1 - u) * ((t - a) * (b - t)) = 0 := by
        by_contra hne
        have h' : min 1 (u * (1 - u) * ((t - a) * (b - t))) = 0 :=
          (mul_eq_zero.1 h).resolve_left (half_pos hδ).ne'
        rcases min_choice 1 (u * (1 - u) * ((t - a) * (b - t))) with e | e <;> rw [e] at h'
        exacts [one_ne_zero h', hne h']
      simp only [mul_eq_zero, sub_eq_zero] at hz
      rcases hz with (e | e) | (e | e)
      · subst e; exact (h0 t hp.2).1
      · subst e; exact (h0 t hp.2).2
      · subst e; exact (h1 u hp.1).1
      · subst e; exact (h1 u hp.1).2
    · exact hgi _ h _ (mem_image_of_mem G hp)

end Canon

end
