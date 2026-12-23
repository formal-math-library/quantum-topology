/-
The truncated model as a complex of simplices.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedCover
import Canon.Lemmas.LowDimensionalTopology.Tower.TruncatedCarrier

/-!
# The truncated model as a polyhedron

In numbered coordinates the truncated model is the union of boundedly many simplices of at most
four vertices that form a complex, and the link of each cusp vertex is the union of those at the
level one half of its coordinate.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.exists_modelComplex`: the simplices.
-/

open Set Pointwise
open scoped Classical

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

/-- **The simplices of the truncated model.** -/
theorem IsDeveloped.exists_modelComplex (h : IsDeveloped ρ B τ future C q)
    (hV : Module.finrank ℝ V ≤ 4) [Fintype (ChainOrbit (labels B '' C))] :
    let m := Fintype.card (ChainOrbit (labels B '' C))
    ∃ (L : (ChainOrbit (labels B '' C) → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (T : Finset (Finset (Fin m → ℝ))),
      T.card ≤ 100 * (m + 1) ^ 8 ∧
      (∀ x v, L x (Fintype.equivFin _ v) = x v) ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → Fin m → ℝ) ∧
        ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (Fin m → ℝ)) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (Fin m → ℝ)) ∩ u)) ∧
      L '' truncatedModel (labels B '' C) = ⋃ s ∈ T, convexHull ℝ (s : Set (Fin m → ℝ)) ∧
      ∀ v, IsCuspVertex v →
        L '' cuspLink (chainComplex (labels B '' C)) v (1 / 2) =
          ⋃ s ∈ T.filter (fun s => ∀ y ∈ s, y (Fintype.equivFin _ v) = 1 / 2),
            convexHull ℝ (s : Set (Fin m → ℝ)) := by
  intro m
  set K := chainComplex (labels B '' C)
  set A : Finset (ChainOrbit (labels B '' C)) := Finset.univ.filter IsCuspVertex
  have hAc : ∀ {v}, v ∈ A ↔ IsCuspVertex v := by simp [A]
  have hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w :=
    fun s hs v hv w hw hv' hw' => h.family.eq_of_isCuspVertex hs hv hw (hAc.1 hv') (hAc.1 hw')
  obtain ⟨K', L, hK', hL, hmem⟩ := exists_reindex K A
  have hA' := card_inter_le_one_of_reindex hA hK'
  set e := Fintype.equivFin (ChainOrbit (labels B '' C))
  set A' := A.map e.toEmbedding
  obtain ⟨T, hTc, hT, hTi, hTu, hTl⟩ := exists_complex_truncation K' A'
    (fun s hs => by simpa using (h.card_le_finrank_of_mem_faces ((hK' s).1 hs)).trans hV) hA'
    (b := 1 / 2) (by norm_num) (by norm_num)
  have himage : L '' truncatedModel (labels B '' C) = truncation K' A' (1 / 2) := by
    have hset : truncatedModel (labels B '' C) =
        K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ 1 / 2} := by
      ext x
      simp [truncatedModel, A, K]
    ext y
    rw [L.image_eq_preimage_symm, mem_preimage, hset, ← hmem, L.apply_symm_apply]
  refine ⟨L, T, hTc, hL, hT, hTi, himage.trans hTu, fun v hv => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hxK, hxv⟩, rfl⟩
    have hpos : 0 < x v := hxv.symm ▸ (by norm_num)
    have hx : L x ∈ truncation K' A' (1 / 2) := (hmem _ x).2 ⟨hxK, fun a ha => by
      rcases eq_or_ne a v with rfl | hne
      · exact le_of_eq hxv
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxK
      by_contra hlt
      exact hne (hA s hs a (by_contra fun hn => hlt (by rw [hxs.2 a hn]; norm_num)) v
        (by_contra fun hn => hpos.ne' (hxs.2 v hn)) ha (hAc.2 hv))⟩
    have hlev : L x ∈ truncation K' A' (1 / 2) ∩ {y | ∃ a ∈ A', y a = 1 / 2} :=
      ⟨hx, e v, Finset.mem_map_of_mem _ (hAc.2 hv), (hL x v).trans hxv⟩
    rw [hTl] at hlev
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hlev
    obtain ⟨hsT, a, ha, hsa⟩ := Finset.mem_filter.1 hs
    refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hsT, ?_⟩, hxs⟩
    have hxa : L x a = 1 / 2 :=
      convexHull_min (fun y hy => hsa y hy) (convex_hyperplane (LinearMap.proj a).isLinear _) hxs
    rw [show e v = a from eq_of_weight_ne_zero hA' hx.1 (Finset.mem_map_of_mem _ (hAc.2 hv)) ha
      (by rw [hL]; exact hpos.ne') (by rw [hxa]; norm_num)]
    exact hsa
  · refine iUnion₂_subset fun s hs y hy => ?_
    obtain ⟨hsT, hsv⟩ := Finset.mem_filter.1 hs
    have hyT : y ∈ truncation K' A' (1 / 2) := hTu ▸ mem_iUnion₂.2 ⟨s, hsT, hy⟩
    have hyv : y (e v) = 1 / 2 :=
      convexHull_min (fun y hy => hsv y hy)
        (convex_hyperplane (LinearMap.proj (e v)).isLinear _) hy
    rw [← himage] at hyT
    obtain ⟨x, hx, rfl⟩ := hyT
    exact ⟨x, ⟨hx.1, (hL x v).symm.trans hyv⟩, rfl⟩

end LowDimensionalTopology.Tower
