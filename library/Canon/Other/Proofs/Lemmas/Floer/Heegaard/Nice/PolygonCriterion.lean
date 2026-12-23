import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap

/-!
# When the regions are polygons

On a closed surface the regions of a system are polygons with a positive number of corners as
soon as each is a disc and each circle is crossed: a disc has a point in its frontier, so it has
a dart, and the edge involution of one family pairs its darts.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.hasPolygonRegions_of_isDisc`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- A region which is a disc, on a surface with all circles crossed, is the region of a dart. -/
theorem exists_dartRegion_eq_of_isDisc {R : H.Region}
    (hdisc : Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hne : ∀ a i, (F.times a i).Nonempty) : ∃ d, dartRegion F.isTransverse d = R := by
  obtain ⟨φ⟩ := hdisc
  obtain ⟨y, hy, hyR⟩ : ∃ y ∈ closure (H.regionSet R), y ∉ H.regionSet R := by
    by_contra! hsub
    have hc : IsCompact (H.regionSet R) := by
      rw [← subset_antisymm hsub subset_closure]
      exact isClosed_closure.isCompact
    have := isCompact_iff_compactSpace.1 hc
    have hb : IsCompact (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.2 φ.compactSpace
    have h1 := hb.isClosed.closure_eq
    rw [closure_ball _ one_ne_zero] at h1
    have h2 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := h1 ▸ by simp
    simp at h2
  have hyc : y ∉ H.complement := fun h => hyR (F.mem_regionSet_of_mem_closure h hy)
  by_cases hyx : y ∈ H.crossings
  · set c := dartChart F.isTransverse (⟨y, hyx⟩ : H.crossings)
    obtain ⟨z, hz, hzR⟩ :=
      mem_closure_iff.1 hy c.chart.source c.chart.open_source c.mem_source
    have hzc := regionSet_subset_complement R hzR
    obtain ⟨q, hq⟩ := exists_mem_openQuadrant
      (fun h => ((mem_complement_iff false).1 hzc).1 ((c.beta_iff z hz).2 h))
      (fun h => ((mem_complement_iff true).1 hzc).1 ((c.alpha_iff z hz).2 h))
    exact ⟨(⟨y, hyx⟩, q),
      eq_of_mem_regionSet (mem_regionSet_dartRegion F.isTransverse (⟨y, hyx⟩, q) hz hq) hzR⟩
  · obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hyc
    obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
    obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure (show u ∉ F.times a i from hyx) hy
    obtain ⟨d, hd⟩ := F.exists_onEdge (show u ∉ F.times a i from hyx) (hne a i) v
    exact ⟨d, F.sideMem_unique hd.dartRegion hv⟩

/-- Discs on a closed surface with all circles crossed are polygons with a positive number of
corners. -/
theorem hasPolygonRegions_of_isDisc
    (hdisc : ∀ R : H.Region,
      Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hne : ∀ a i, (F.times a i).Nonempty) : H.HasPolygonRegions o := by
  classical
  have := F.finite_crossings.fintype
  intro R
  set X := Finset.univ.filter fun d => dartRegion F.isTransverse d = R with hX
  obtain ⟨n, hn⟩ : Even X.card := by
    refine (ZMod.natCast_eq_zero_iff_even (n := X.card)).1 ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => F.edgeStep true d) (fun d _ => ?_)
      (fun d _ _ => F.edgeStep_ne true d)
      (fun d hd => by simpa [hX, dartRegion_edgeStep] using hd)
      fun d _ => F.involutive_edgeStep true d
    rw [Nat.cast_one, CharTwo.add_self_eq_zero]
  obtain ⟨d, hd⟩ := F.exists_dartRegion_eq_of_isDisc (hdisc R) hne
  have hpos : 0 < X.card := Finset.card_pos.2 ⟨d, by simp [hX, hd]⟩
  refine ⟨n, by omega, hdisc R, isClosed_closure.isCompact, ?_⟩
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  have : (X.card : ℤ) = 2 * n := by omega
  rw [← this, hX, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cornerSum_regionChain F.isTransverse, Finset.card_filter]
  push_cast
  rfl

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
