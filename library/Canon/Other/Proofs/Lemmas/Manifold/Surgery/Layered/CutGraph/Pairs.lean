import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Connected

/-!
# Fewer curves than a maximal cut system

On a surface with a maximal cut system of `n` curves every cut system has at most `n` curves,
and one with fewer is completed to a maximal one, its curves in the first places.

## Main results

* `CutVertex.le_of_isCutSystem`: no cut system has more curves than a maximal one;
* `CutVertex.exists_curve_castLE_eq`: a cut system is completed to a maximal one.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n m : ℕ}

omit [T2Space F] in
/-- Some of the curves of a cut system form a cut system. -/
theorem IsCutSystem.comp_injective {c : Fin m → SimpleClosedCurve (𝓡 2) F} (hc : IsCutSystem c)
    {f : Fin n → Fin m} (hf : Injective f) : IsCutSystem (c ∘ f) := by
  refine ⟨fun i j hij => hc.1 (hf.ne hij), hc.2.nonempty.mono (compl_subset_compl.2
    (iUnion_subset fun i => subset_iUnion (fun k => (c k).range) (f i))), ?_⟩
  simpa only [comp_apply, biUnion_range] using hc.isPreconnected_compl (Set.range f)

namespace CutVertex

/-- No cut system has more curves than a maximal one. -/
theorem le_of_isCutSystem (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {c : Fin m → SimpleClosedCurve (𝓡 2) F} (hc : IsCutSystem c) : m ≤ n := by
  by_contra! h
  obtain ⟨z, hz⟩ := exists_curve_eq o x (hc.comp_injective (Fin.castLE_injective h.le))
  refine z.maximal (c ⟨n, h⟩) (fun i => hz ▸ hc.1 fun he => ?_) ?_
  · exact i.2.ne (by simpa [Fin.ext_iff] using he)
  · refine (congrArg IsPreconnected ?_).mpr
      (hc.isPreconnected_compl (insert ⟨n, h⟩ (Set.range (Fin.castLE h.le))))
    rw [hz, biUnion_insert, biUnion_range, compl_union, inter_comm, sdiff_eq]
    rfl

/-- A cut system is completed to a maximal one, its curves in the first places. -/
theorem exists_curve_castLE_eq (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F)
    {c : Fin m → SimpleClosedCurve (𝓡 2) F} (hc : IsCutSystem c) (hm : m ≤ n) :
    ∃ z : CutVertex n F, ∀ i, z.curve (Fin.castLE hm i) = c i := by
  classical
  obtain ⟨T, hT, him⟩ := exists_isTwistGenerated_image_eq o hc
    (x.isCutSystem.comp_injective (Fin.castLE_injective hm))
  choose y hy _ using fun i => (x.curve i).exists_map hT
  let c' : Fin n → SimpleClosedCurve (𝓡 2) F :=
    fun i => if h : (i : ℕ) < m then c ⟨i, h⟩ else y i
  have hr : ∀ i, (c' i).range = T '' (x.curve i).range := fun i => by
    by_cases h : (i : ℕ) < m
    · simp only [c', dif_pos h]
      exact (him ⟨i, h⟩).symm
    · simp only [c', dif_neg h]
      rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hy i, range_comp]
  obtain ⟨z, hz⟩ := exists_curve_eq o x (c := c') ⟨fun i j hij => by
      change Disjoint (c' i).range (c' j).range
      rw [hr, hr]
      exact (disjoint_image_iff hT.bijective.1).2 (x.isCutSystem.1 hij), by
      rw [iUnion_congr hr, ← image_iUnion, ← image_compl_eq hT.bijective]
      exact x.isCutSystem.2.image T hT.contMDiff.continuous.continuousOn⟩
  exact ⟨z, fun i => by rw [hz]; simp [c', i.2]⟩

end CutVertex

end Canon
