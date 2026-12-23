import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Thickenings

/-!
# Thickenings traced out by the framing vectors

The framing vectors of a tangle over a surface are followed for a short time.  The bands which are
traced out depend on the framed points of the tangle only: tangles with the same framed points
outside a disc have thickenings which agree there, and vertical framings give vertical bands.

## Main definitions and results

* `Published3.Links.Tangles.strip E r γ`: the band traced out by following `r` times the vectors of
  the framed curve `γ`.
* `Published3.Links.Tangles.IsFlowOut.exists_pos_isThickening`: the bands traced out by the vectors
  of a stated tangle are a thickening of it.
* `Published3.Links.Tangles.bandSystemSet_strip`: the points of these bands.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The band traced out by following `r` times the vectors of a framed curve. -/
def strip (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) (γ : ℝ → FramedPoint F) (p : ℝ × ℝ) : F × ℝ :=
  follow E (scale (r * p.2) (γ p.1))

/-- The points of the bands traced out by the vectors of framed loops and arcs. -/
theorem bandSystemSet_strip (E : TangentBundle (𝓡∂ 2) F → F) (r : ℝ) {n m : ℕ}
    (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Skein.bandSystemSet (fun i => strip E r (loop i)) (fun j => strip E r (arc j)) =
      {y | ∃ p ∈ (⋃ i, range (loop i)) ∪ ⋃ j, arc j '' Icc 0 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        follow E (scale (r * s) p) = y} := by
  ext y
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | hy)
    · exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), s, abs_le.1 hs, rfl⟩
    · obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, hp.1, rfl⟩), s, hp.2, rfl⟩
  · rintro ⟨p, hp | hp, s, hs, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact .inl ⟨i, t, s, abs_le.2 hs, rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact .inr (mem_iUnion.2 ⟨j, (t, s), ⟨ht, hs⟩, rfl⟩)

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F}

/-- **Thickenings traced out by the framing vectors**, for framed loops and arcs. -/
theorem IsFlowOut.exists_pos_isAlong_strip (hE : IsFlowOut w E) {X : Set F} {n m : ℕ}
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (h : IsFramedTangle X loop arc) (hl : ∀ i t, w (loop i t).proj.1 = 1)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, w (arc j t).proj.1 = 1) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε →
      Skein.IsTangleParam (𝓡∂ 2) X (fun i => strip E r (loop i)) (fun j => strip E r (arc j)) ∧
        IsAlong loop arc (fun i => strip E r (loop i)) fun j => strip E r (arc j) := by
  obtain ⟨hfam, hgerm⟩ := hE.isTangleGermFamily (Φ := fun i p => loop i p.2)
    (Ψ := fun j p => arc j p.2) (X := X) (fun i => (h.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) (fun _ _ => h)
    (fun i _ _ t => hl i t) fun j _ _ t ht => ha j t ht
  obtain ⟨ε, hε, hthin⟩ := hfam.exists_pos_forall_isTangleParam_thinBand
  refine ⟨ε, hε, fun r hr hrε => ?_⟩
  have e : ∀ {k : ℕ} (γ : Fin k → ℝ → FramedPoint F),
      Skein.thinBand r (fun i p => follow E (scale p.2 (γ i p.1))) = fun i => strip E r (γ i) :=
    fun γ => funext fun i => funext fun p => Skein.thinBand_apply r _ i p.1 p.2
  rw [← e, ← e]
  exact ⟨hthin 0 (left_mem_Icc.2 zero_le_one) r hr hrε, (hgerm 0).isAlong_thinBand
    (fun i => (hfam.contMDiff i).comp (contDiff_prodMk_right 0).contMDiff)
    (fun j => (hfam.contMDiffOn j).comp (contDiff_prodMk_right 0).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq⟩) hr⟩

/-- **Thickenings traced out by the framing vectors**, for stated tangles. -/
theorem IsFlowOut.exists_pos_isThickening (hE : IsFlowOut w E) (α : Canon.Skein.StatedTangle F)
    (hα : ∀ p ∈ α.support, w p.proj.1 = 1) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun i => strip E r (α.loop i)) (fun j => strip E r (α.arc j)),
        IsThickening α (Skein.StatedTangle.ofParam h fun j b => α.state (j, b)) := by
  obtain ⟨ε, hε, h⟩ := hE.exists_pos_isAlong_strip (isFramedTangle_of_isTangleBand α.isTangleBand)
    (fun i t => hα _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
    fun j t ht => hα _ (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩))
  exact ⟨ε, hε, fun r hr hrε => ⟨(h r hr hrε).1, _, _, (h r hr hrε).1, rfl, (h r hr hrε).2⟩⟩

omit [T2Space F] in
/-- The points of a stated tangle lie over a compact part of the surface. -/
theorem exists_isCompact_support (α : Canon.Skein.StatedTangle F) :
    ∃ C : Set F, IsCompact C ∧ ∀ p ∈ α.support, p.proj.1 ∈ C := by
  obtain ⟨C, hC, h1, h2⟩ := exists_isCompact_trace (Φ := fun i p => α.loop i p.2)
    (Ψ := fun j p => α.arc j p.2) (X := (𝓡∂ 2).boundary F)
    (fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    fun _ _ => isFramedTangle_of_isTangleBand α.isTangleBand
  refine ⟨C, hC, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact h1 i 0 (left_mem_Icc.2 zero_le_one) t
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact h2 j 0 (left_mem_Icc.2 zero_le_one) t ht

end Published3.Links.Tangles
