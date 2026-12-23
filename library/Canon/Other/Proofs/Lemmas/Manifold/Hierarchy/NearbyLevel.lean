import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# The edge moved to a small height

The slab of a compact side carries the edge homeomorphically onto each level at a small height,
and each point between the edge and such a level is joined to the edge by a segment of the slab.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_nearby_levels`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- For small heights the level is a copy of the edge, the moved side is compact, and every point
between is joined to the edge below the height. -/
theorem IsCompactSide.exists_nearby_levels (hh : IsCompactSide h) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → IsCompactSide (fun x => h x - ε) ∧
      Nonempty ({x // h x = 0} ≃ₜ {x // h x - ε = 0}) ∧
      ∀ y, 0 ≤ h y → h y ≤ ε →
        ∃ C : Set N, IsPreconnected C ∧ y ∈ C ∧ (∀ z ∈ C, h z ≤ ε) ∧ ∃ z ∈ C, h z = 0 := by
  obtain ⟨a, c, ha, hc, hct, hc0⟩ := hh.exists_slab
  have hzc : {x | h x = 0} ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, _), hc0 ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, hside⟩ := hh.exists_pos_sub hc.isOpen_range hzc
  refine ⟨min δ (a / 2), lt_min hδ (half_pos ha), fun ε hε hεδ => ?_⟩
  obtain ⟨hhε, hslab⟩ := hside ε hε (hεδ.trans (min_le_left _ _))
  have hεa : ε / a < 1 := by
    rw [div_lt_one ha]
    linarith [hεδ.trans (min_le_right δ (a / 2))]
  refine ⟨hhε, ?_, fun y hy hyε => ?_⟩
  · let t : Ioo (-1 : ℝ) 1 := ⟨ε / a, by linarith [div_nonneg hε ha.le], hεa⟩
    let f : {x // h x = 0} → {x // h x - ε = 0} := fun s =>
      ⟨c (⟨s.1, s.2⟩, t), by rw [hct]; exact sub_eq_zero.2 (mul_div_cancel₀ ε ha.ne')⟩
    have hmem : ∀ y : {x // h x - ε = 0}, (y : N) ∈ range c := fun y =>
      hslab ⟨(sub_eq_zero.1 y.2).symm ▸ hε, (sub_eq_zero.1 y.2).le⟩
    let g : {x // h x - ε = 0} → {x // h x = 0} := fun y =>
      ⟨(hc.isEmbedding.toHomeomorph.symm ⟨y, hmem y⟩).1,
        (hc.isEmbedding.toHomeomorph.symm ⟨y, hmem y⟩).1.2⟩
    refine ⟨{
      toFun := f
      invFun := g
      left_inv := fun s => ?_
      right_inv := fun y => ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩
    · refine Subtype.ext ?_
      show ((hc.isEmbedding.toHomeomorph.symm ⟨c (⟨s.1, s.2⟩, t), _⟩).1 : N) = s
      rw [show (⟨c (⟨s.1, s.2⟩, t), hmem (f s)⟩ : range c) =
        hc.isEmbedding.toHomeomorph (⟨s.1, s.2⟩, t) from rfl, Homeomorph.symm_apply_apply]
    · obtain ⟨⟨s, u⟩, hsu⟩ := hmem y
      have hu : u = t := by
        refine Subtype.ext ?_
        have h2 := sub_eq_zero.1 y.2
        rw [← hsu, hct] at h2
        show (u : ℝ) = ε / a
        rw [eq_div_iff ha.ne', mul_comm]
        exact h2
      refine Subtype.ext ?_
      show c ((hc.isEmbedding.toHomeomorph.symm ⟨y, hmem y⟩).1, t) = y
      rw [show (⟨y, hmem y⟩ : range c) = hc.isEmbedding.toHomeomorph (s, u) from
        Subtype.ext hsu.symm]
      simp only [Homeomorph.symm_apply_apply]
      rw [← hu]
      exact hsu
  · obtain ⟨⟨s, u⟩, rfl⟩ := hslab ⟨hy, hyε⟩
    have hu : 0 ≤ (u : ℝ) := by
      rw [hct] at hy
      exact (mul_nonneg_iff_of_pos_left ha).1 hy
    let γ : Icc (0 : ℝ) u → N := fun v =>
      c (s, ⟨v, by linarith [v.2.1], v.2.2.trans_lt u.2.2⟩)
    have : PreconnectedSpace (Icc (0 : ℝ) u) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    refine ⟨range γ, isPreconnected_range (hc.continuous.comp (by fun_prop)),
      ⟨⟨u, hu, le_rfl⟩, rfl⟩, ?_, γ ⟨0, le_rfl, hu⟩, mem_range_self _,
      (hct _ _).trans (mul_zero a)⟩
    rintro _ ⟨v, rfl⟩
    rw [hct] at hyε ⊢
    exact (mul_le_mul_of_nonneg_left v.2.2 ha.le).trans hyε

end Canon.Chartwise
