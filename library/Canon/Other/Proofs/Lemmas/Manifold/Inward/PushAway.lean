import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push

/-!
# Pushing inwards away from interior points

An inward family can be built from pushes supported off a given compact set of interior points, so
that it carries another compact set into the interior and is the identity near the first. For a
compact manifold it carries everything into the interior.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An inward family pushes a compact set into the interior at all non-zero times and is the
identity near a given compact set of interior points. -/
theorem exists_inward_family_fixing {K P : Set M} (hK : IsCompact K) (hP : IsCompact P)
    (hPi : ∀ p ∈ P, I.IsInteriorPoint p) :
    ∃ g : ℝ → M → M, IsInwardFamily I g ∧ (∀ᶠ x in 𝓝ˢ P, ∀ s, g s x = x) ∧
      ∀ s ≠ 0, ∀ x ∈ K, I.IsInteriorPoint (g s x) := by
  have hb : IsClosed (I.boundary M) := I.isClosed_boundary (n := ∞) (by simp)
  have hKb : IsCompact (K ∩ I.boundary M) := hK.inter_right hb
  have hdisj : Disjoint P (K ∩ I.boundary M) := disjoint_left.2 fun p hp hpb =>
    (I.isBoundaryPoint_iff_not_isInteriorPoint p).1 hpb.2 (hPi p hp)
  obtain ⟨O, W, hO, hW, hPO, hbW, hOW⟩ :=
    SeparatedNhds.of_isCompact_isCompact hP hKb hdisj
  suffices h : ∃ g : ℝ → M → M, IsInwardFamily I g ∧ (∀ s, ∀ x ∉ W, g s x = x) ∧
      ∀ s ≠ 0, ∀ x ∈ K ∩ I.boundary M, I.IsInteriorPoint (g s x) by
    obtain ⟨g, hg, hgW, hgb⟩ := h
    refine ⟨g, hg, mem_nhdsSet_iff_exists.2 ⟨O, hO, hPO, fun x hx s => ?_⟩, fun s hs x hx => ?_⟩
    · exact hgW s x (disjoint_left.1 hOW hx)
    · exact (I.isInteriorPoint_or_isBoundaryPoint x).elim (hg.isInteriorPoint s)
        fun h => hgb s hs x ⟨hx, h⟩
  refine hKb.induction_on (p := fun K : Set M => ∃ g : ℝ → M → M, IsInwardFamily I g ∧
      (∀ s, ∀ x ∉ W, g s x = x) ∧ ∀ s ≠ 0, ∀ x ∈ K, I.IsInteriorPoint (g s x))
    ⟨_, .refl, fun _ _ _ => rfl, fun _ _ _ h => absurd h (notMem_empty _)⟩ ?_ ?_ fun x hx => ?_
  · rintro s t hst ⟨g, hg, hgW, hgK⟩
    exact ⟨g, hg, hgW, fun u hu x hx => hgK u hu x (hst hx)⟩
  · rintro s t ⟨g, hg, hgW, hgs⟩ ⟨f, hf, hfW, hft⟩
    refine ⟨_, hf.comp hg, fun u x hx => ?_, fun u hu x hx => ?_⟩
    · rw [hgW u x hx, hfW u x hx]
    · rcases hx with hx | hx
      · exact hf.isInteriorPoint u (hgs u hu x hx)
      · rcases hg.eq_or_isInteriorPoint u x with h | h
        · simp only [h]; exact hft u hu x hx
        · exact hf.isInteriorPoint u h
  · obtain ⟨g, hg, hgW, U, hU, hxU, hgU⟩ :=
      exists_inward_family_nhds (I := I) x (hW.mem_nhds (hbW hx))
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), g, hg, hgW, hgU⟩

/-- An inward family pushes a compact manifold into its interior at all non-zero times and is
the identity near finitely many given interior points. -/
theorem exists_inward_family_away [CompactSpace M] {P : Set M} (hP : P.Finite)
    (hPi : ∀ p ∈ P, I.IsInteriorPoint p) :
    ∃ g : ℝ → M → M, IsInwardFamily I g ∧ (∀ p ∈ P, ∀ᶠ x in 𝓝 p, ∀ s, g s x = x) ∧
      ∀ s ≠ 0, ∀ x, I.IsInteriorPoint (g s x) := by
  obtain ⟨g, hg, hfix, hint⟩ := exists_inward_family_fixing isCompact_univ hP.isCompact hPi
  exact ⟨g, hg, fun p hp => hfix.filter_mono (nhds_le_nhdsSet hp),
    fun s hs x => hint s hs x (mem_univ x)⟩

end Canon
