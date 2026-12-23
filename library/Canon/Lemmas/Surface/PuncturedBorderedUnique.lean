/-
The compact surface of a punctured bordered surface is determined by it.
-/
import Canon.Surface.PuncturedBordered
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.ConnectedFilter
import Canon.Lemmas.Surface.PuncturedFiniteType
import Mathlib.Topology.Separation.Connected

/-!
# The compact surface of a punctured bordered surface

A punctured bordered surface is a compact surface without finitely many points.  Costantino and Lê
remark in Section 2.2 of *Stated skein algebras of surfaces* that it determines the compact surface.
A homeomorphism between the complements of finitely many points in two compact surfaces carries the
ends of one to the ends of the other, so it extends to the surfaces, and in one way.

## Main results

* `Surface.existsUnique_homeomorph_comp_eq`: two compact surfaces that arise from a space by adding
  finitely many points are homeomorphic relative to this space, in one way.
* `Surface.IsPuncturedBordered.exists_forall_existsUnique_homeomorph`: a punctured bordered surface
  determines its compact surface.
-/

open Set Topology Filter
open scoped Manifold ContDiff

namespace Surface

universe u

section Extension

variable {S K K' : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  {j : S → K}

/-- A surface without finitely many points is dense. -/
theorem denseRange_of_finite_compl_range [T1Space K] (hj : (range j)ᶜ.Finite) : DenseRange j := by
  refine fun p => mem_closure_iff.2 fun W hW hp => ?_
  set Φ := chartAt (EuclideanHalfSpace 2) p
  have hW' : IsOpen (Φ.source ∩ (W \ ((range j)ᶜ \ {p}))) :=
    Φ.open_source.inter (hW.sdiff (hj.subset sdiff_subset).isClosed)
  by_contra h
  have h1 : Φ.source ∩ (W \ ((range j)ᶜ \ {p})) = {p} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨mem_chart_source _ p, hp, fun h => h.2 rfl⟩,
      fun z hz => by_contra fun hzp => hz.2.2 ⟨fun hzj => h ⟨z, hz.2.1, hzj⟩, hzp⟩⟩
  have h2 := Φ.isOpen_image_of_subset_source (h1 ▸ hW')
    (singleton_subset_iff.2 (mem_chart_source _ p))
  rw [image_singleton, isOpen_singleton_iff_punctured_nhds] at h2
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : Nontrivial (EuclideanHalfSpace 2) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 0 2, by simp⟩, fun h => by
      simpa using congrArg (fun q : EuclideanHalfSpace 2 => q.1 0) h⟩
  exact NeBot.ne inferInstance h2

variable [TopologicalSpace S] [TopologicalSpace K'] {j' : S → K'}

/-- A homeomorphism between compact surfaces without finitely many points extends. -/
theorem exists_continuous_comp_eq [T2Space K] [CompactSpace K'] [T2Space K']
    (hj : IsOpenEmbedding j) (hjf : (range j)ᶜ.Finite) (hj' : IsOpenEmbedding j')
    (hjf' : (range j')ᶜ.Finite) : ∃ F : K → K', Continuous F ∧ F ∘ j = j' := by
  have hd : IsDenseInducing j := ⟨hj.isInducing, denseRange_of_finite_compl_range hjf⟩
  refine ⟨hd.extend j', hd.continuous_extend fun b => ?_, funext (hd.extend_eq hj'.continuous)⟩
  by_cases hb : b ∈ range j
  · obtain ⟨a, rfl⟩ := hb
    rw [← hj.isInducing.nhds_eq_comap]
    exact ⟨j' a, hj'.continuous.tendsto a⟩
  let c : S → ↥((range j')ᶜᶜ) := fun s => ⟨j' s, not_not.2 (mem_range_self s)⟩
  have := hd.comap_nhds_neBot b
  have hl : ∀ s ∈ comap j (𝓝 b), ∃ t ∈ comap j (𝓝 b), t ⊆ s ∧ IsPreconnected t := by
    rintro s ⟨W, hW, hWs⟩
    obtain ⟨D, hD, hbD, hDW, hDc⟩ := exists_isOpen_diff_singleton_isPreconnected b
      (inter_mem hW ((hjf.subset (sdiff_subset (t := {b}))).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl))
    have h1 : j ⁻¹' (D \ {b}) = j ⁻¹' D := by
      ext z
      exact ⟨And.left, fun h => ⟨h, fun hz => hb ⟨z, hz⟩⟩⟩
    exact ⟨j ⁻¹' D, preimage_mem_comap (hD.mem_nhds hbD), fun z hz => hWs (hDW hz).1, h1 ▸
      hDc.preimage_of_isOpenMap hj.injective hj.isOpenMap fun z hz =>
        by_contra fun hzj => (hDW hz.1).2 ⟨hzj, hz.2⟩⟩
  have hc : Tendsto c (comap j (𝓝 b)) (cocompact _) :=
    hasBasis_cocompact.tendsto_right_iff.2 fun C hC => by
      have h1 : IsCompact (j' ⁻¹' (Subtype.val '' C)) :=
        (hj'.isInducing.isCompact_preimage_iff (by rintro _ ⟨z, -, rfl⟩; exact not_not.1 z.2)).2
          (hC.image continuous_subtype_val)
      filter_upwards [preimage_mem_comap ((h1.image hj.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ => hb ⟨z, hz⟩)] with s hs hsC
      exact hs ⟨s, ⟨_, hsC, rfl⟩, rfl⟩
  obtain ⟨p, -, hp⟩ := ComplementaryLemmas.CuspEnds.exists_tendsto_nhds hjf' hl
    (hj'.continuous.subtype_mk _) hc
  exact ⟨p, hp⟩

/-- **The ends determine the missing points.**  Two compact surfaces that arise from a space by
adding finitely many points are homeomorphic by a map that is the identity on this space, and there
is one such map. -/
theorem existsUnique_homeomorph_comp_eq [CompactSpace K] [T2Space K] [CompactSpace K'] [T2Space K']
    [ChartedSpace (EuclideanHalfSpace 2) K'] (hj : IsOpenEmbedding j) (hjf : (range j)ᶜ.Finite)
    (hj' : IsOpenEmbedding j') (hjf' : (range j')ᶜ.Finite) : ∃! F : K ≃ₜ K', F ∘ j = j' := by
  obtain ⟨F, hF, hFj⟩ := exists_continuous_comp_eq hj hjf hj' hjf'
  obtain ⟨G, hG, hGj⟩ := exists_continuous_comp_eq hj' hjf' hj hjf
  have hd := denseRange_of_finite_compl_range hjf
  have hd' := denseRange_of_finite_compl_range hjf'
  refine ⟨⟨⟨F, G, congrFun (hd.equalizer (hG.comp hF) continuous_id ?_),
    congrFun (hd'.equalizer (hF.comp hG) continuous_id ?_)⟩, hF, hG⟩, hFj, fun F' hF' =>
      Homeomorph.ext fun x => congrFun (hd.equalizer F'.continuous hF (hF'.trans hFj.symm)) x⟩
  · exact (congrArg (G ∘ ·) hFj).trans hGj
  · exact (congrArg (F ∘ ·) hGj).trans hFj

end Extension

/-- **A punctured bordered surface determines its compact surface.**  It is the complement of
finitely many points in a compact surface, and any other such surface is homeomorphic to this one by
exactly one map that is the identity on the punctured bordered surface. -/
theorem IsPuncturedBordered.exists_forall_existsUnique_homeomorph {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : IsPuncturedBordered o) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K) (j : S → K),
      CompactSpace K ∧ T2Space K ∧ IsOpenEmbedding j ∧ (range j)ᶜ.Finite ∧
        ∀ (K' : Type u) [TopologicalSpace K'] [ChartedSpace (EuclideanHalfSpace 2) K']
          [CompactSpace K'] [T2Space K'] (j' : S → K'), IsOpenEmbedding j' → (range j')ᶜ.Finite →
            ∃! F : K ≃ₜ K', F ∘ j = j' := by
  obtain ⟨K, _, cK, _, oK, P, U, e, hK, hK', hP, -, -, hU, -⟩ := hS
  have hj : IsOpenEmbedding fun x => (e x : K) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have hr : (range fun x => (e x : K))ᶜ = P := by
    have h1 : (range fun x => (e x : K)) = U := by
      rw [range_comp' Subtype.val e, EquivLike.range_eq_univ, image_univ, Subtype.range_coe]
    rw [h1, hU, compl_compl]
  exact ⟨K, _, cK, _, hK, hK', hj, hr ▸ hP, fun K' _ _ _ _ j' hj' hjf' =>
    existsUnique_homeomorph_comp_eq hj (hr ▸ hP) hj' hjf'⟩

end Surface
