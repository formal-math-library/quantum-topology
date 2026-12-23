import Canon.Geometry.Manifold.SmoothGraph
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Cut
import Canon.Lemmas.Topology.ManifoldGraph.Support

/-!
# Every graph in a manifold has a parametrisation

A compact subset of a Hausdorff manifold which is a smooth curve away from its internal vertices and
a star of arcs at each of them is cut by its vertices into finitely many edges and loops. With a
parametrisation of each of these it is a `ManifoldGraph`.

## Main results

* `ManifoldGraph.isRep_iff_exists_manifoldGraph`: the subsets which are graphs are the supports of
  the graphs given by parametrised pieces.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

namespace ManifoldGraph

open Manifold

/-- A set `S` cut by finitely many of its points `W` into open edges and loops is the support of a
graph with the vertices `W`, provided that all points of `S` on the boundary are in `W` and that the
star of `S` at a point of `W` has no two arcs, and just one if the point is on the boundary. -/
theorem exists_support_eq_of_isCutBy {S W : Set M} (h : IsCutBy I S W) (hb : S ∩ I.boundary M ⊆ W)
    (hst : ∀ v ∈ W, ∃ n ≠ 2, HasStarAt I S ∅ v n ∧ (v ∈ I.boundary M → n = 1)) :
    ∃ Γ : ManifoldGraph I M, Γ.support = S ∧ Γ.V = W := by
  classical
  obtain ⟨hWf, hWS, 𝒟, hfin, hdisj, hun, hD⟩ := h
  have hDS : ∀ D ∈ 𝒟, D ⊆ S \ W := fun D hD => hun ▸ subset_sUnion_of_mem hD
  let A := {D : Set M // D ∈ 𝒟 ∧ IsOpenEdge I W D}
  let B := {D : Set M // D ∈ 𝒟 ∧ ¬ IsOpenEdge I W D}
  have : Finite A := hfin.subset fun D hD => hD.1
  have : Finite B := hfin.subset fun D hD => hD.1
  let eA : Fin (Nat.card A) ≃ A := (Finite.equivFin _).symm
  let eB : Fin (Nat.card B) ≃ B := (Finite.equivFin _).symm
  choose e he hei heW heD using fun i => (eA i).2.2
  choose l hl hlr hli hlD using fun j => (hD _ (eB j).2.1).resolve_left (eB j).2.2
  have heS : ∀ i, e i '' Ioo 0 1 ⊆ S \ W := fun i => heD i ▸ hDS _ (eA i).2.1
  have hlS : ∀ j, range (l j) ⊆ S \ W := fun j => hlD j ▸ hDS _ (eB j).2.1
  have hcov : ∀ x ∈ S \ W, (∃ i, x ∈ e i '' Ioo 0 1) ∨ ∃ j, x ∈ range (l j) := by
    intro x hx
    obtain ⟨D, hD𝒟, hxD⟩ := hun.superset hx
    by_cases h : IsOpenEdge I W D
    · refine Or.inl ⟨eA.symm ⟨D, hD𝒟, h⟩, ?_⟩
      rw [heD, eA.apply_symm_apply]
      exact hxD
    · refine Or.inr ⟨eB.symm ⟨D, hD𝒟, h⟩, ?_⟩
      rw [hlD, eB.apply_symm_apply]
      exact hxD
  have hstar : ∀ v ∈ W, HasStarAt I S ∅ v (Nat.card (EndsAt e v)) := by
    intro v hv
    refine hasStarAt_of_edges (L := ⋃ j, range (l j)) he hei heW heS (fun i j hij => ?_) hWf
      (isClosed_iUnion_of_finite fun j => ?_) ?_ ?_ hv (empty_subset _)
    · rw [heD, heD]
      exact hdisj (eA i).2.1 (eA j).2.1 fun h => hij (eA.injective (Subtype.ext h))
    · exact IsRegularLoop.isClosed ⟨l j, hl j, hlr j, hli j, rfl⟩
    · exact disjoint_iUnion_left.2 fun j => disjoint_sdiff_left.mono_left (hlS j)
    · intro x hx
      by_cases hxW : x ∈ W
      · exact Or.inl (Or.inl hxW)
      rcases hcov x ⟨hx, hxW⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  let Γ : ManifoldGraph I M :=
    { V := W
      finite_V := hWf
      nE := Nat.card A
      nC := Nat.card B
      edge := e
      loop := l
      contMDiffOn_edge := fun i t ht => (he i t ht).1
      mfderivWithin_edge_ne_zero := fun i t ht => (he i t ht).2
      contMDiff_loop := fun j t => (hlr j t).1
      mfderiv_loop_ne_zero := fun j t => by simpa using (hlr j t).2
      periodic_loop := hl
      edge_end_mem := heW
      cell_notMem := by
        rintro (i | j) s hs hm
        · have := heS i (mem_image_of_mem _ hs)
          exact this.2 (hm.elim id fun h => hb ⟨this.1, h⟩)
        · have := hlS j (mem_range_self s)
          exact this.2 (hm.elim id fun h => hb ⟨this.1, h⟩)
      cell_inj := by
        have hAB : ∀ i j x, x ∈ e i '' Ioo 0 1 → x ∉ range (l j) := fun i j x hx hx' => by
          rw [heD] at hx
          rw [hlD] at hx'
          refine Set.disjoint_left.1 (hdisj (eA i).2.1 (eB j).2.1 fun h => ?_) hx hx'
          exact (eB j).2.2 (h ▸ (eA i).2.2)
        rintro (i | j) (i' | j') s s' hs hs' heq
        · have hii : i = i' := by
            by_contra hne
            refine Set.disjoint_left.1 (hdisj (eA i).2.1 (eA i').2.1 fun h =>
              hne (eA.injective (Subtype.ext h))) (?_ : e i s ∈ _) ?_
            · exact (heD i).subset (mem_image_of_mem _ hs)
            · exact (heD i').subset ⟨s', hs', heq.symm⟩
          subst hii
          exact ⟨rfl, hei i hs hs' heq⟩
        · exact absurd ⟨s', heq.symm⟩ (hAB i j' _ (mem_image_of_mem _ hs))
        · exact absurd ⟨s, heq⟩ (hAB i' j _ (mem_image_of_mem _ hs'))
        · have hjj : j = j' := by
            by_contra hne
            refine Set.disjoint_left.1 (hdisj (eB j).2.1 (eB j').2.1 fun h =>
              hne (eB.injective (Subtype.ext h))) (?_ : l j s ∈ _) ?_
            · exact (hlD j).subset (mem_range_self s)
            · exact (hlD j').subset ⟨s', heq.symm⟩
          subst hjj
          exact ⟨rfl, hli j hs hs' heq⟩
      valence_ne_two := fun v hv hcard => by
        obtain ⟨n, hn2, hn, -⟩ := hst v hv
        exact hn2 (hn.unique (hcard ▸ hstar v hv))
      valence_ext := fun v hv hvb => by
        obtain ⟨n, -, hn, hn1⟩ := hst v hv
        exact ((hstar v hv).unique hn).trans (hn1 hvb) }
  refine ⟨Γ, Subset.antisymm (union_subset hWS (iUnion_subset ?_)) fun x hx => ?_, rfl⟩
  · rintro (i | j)
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      change e i t ∈ S
      rcases eq_or_lt_of_le ht'.1 with rfl | h0
      · exact hWS (by simpa using heW i false)
      rcases eq_or_lt_of_le ht'.2 with rfl | h1
      · exact hWS (by simpa using heW i true)
      · exact (heS i ⟨t, ⟨h0, h1⟩, rfl⟩).1
    · rintro _ ⟨t, -, rfl⟩
      exact (hlS j (mem_range_self t)).1
  · by_cases hxW : x ∈ W
    · exact Or.inl hxW
    rcases hcov x ⟨hx, hxW⟩ with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨Sum.inr j, t, mem_univ _, rfl⟩)

/-- In a Hausdorff manifold a subset `S` with a set `V` of internal vertices is a graph, compact, a
smooth curve away from `V` and a star of arcs, not two, at each point of `V`, exactly when it is the
support of a graph given by parametrised pieces with the internal vertices `V`. -/
theorem isRep_iff_exists_manifoldGraph [IsManifold I ∞ M] {S V : Set M} :
    SmoothManifoldGraph.IsRep I S V ↔
      ∃ Γ : ManifoldGraph I M, Γ.support = S ∧ Γ.V \ I.boundary M = V := by
  constructor
  · rintro ⟨hS, hVS, hin, hbd, hVcl, hVd, hstar, h2⟩
    have hVS' : V ⊆ S := hVS.trans sdiff_subset
    have hVfin : V.Finite := (hS.of_isClosed_subset hVcl hVS').finite hVd
    have hstar2 : ∀ x ∈ S \ V, x ∉ I.boundary M → HasStarAt I S V x 2 := fun x hx hb =>
      (hin x hx hb).hasStarAt_two hVcl
    have hstar1 : ∀ x ∈ S, x ∈ I.boundary M → HasStarAt I S V x 1 := fun x hx hb =>
      (hbd x ⟨hx, fun hV => (hVS hV).2 hb⟩ hb).hasStarAt_one hVcl
    have hst : ∀ x ∈ S, ∃ n, HasStarAt I S V x n := fun x hx => by
      by_cases hV : x ∈ V
      · exact hstar x hV
      by_cases hb : x ∈ I.boundary M
      · exact ⟨1, hstar1 x hx hb⟩
      · exact ⟨2, hstar2 x ⟨hx, hV⟩ hb⟩
    obtain ⟨Q, hVQ, hQ, hQc⟩ := exists_isCutBy hS hst hVfin hVS'
    have hbQ : S ∩ I.boundary M ⊆ Q := fun x hx => by
      by_contra hxQ
      have h3 := (hQc x ⟨hx.1, hxQ⟩)
      rw [← sdiff_empty (s := S)] at h3
      have := (h3.hasStarAt_two isClosed_empty).unique (hasStarAt_empty (hstar1 x hx.1 hx.2))
      omega
    set P : Set M := {p | p ∈ Q ∧ p ∉ V ∧ p ∉ I.boundary M} with hP
    have hcut : IsCutBy I S (Q \ P) := by
      refine hQ.sdiff (fun p hp => hp.1) fun p hp => ?_
      obtain ⟨U, hU, γ, hγ0, hγ, hSU⟩ := hin p ⟨hQ.2.1 hp.1, hp.2.1⟩ hp.2.2
      refine ⟨U \ V, hU.sdiff hVcl, γ, hγ0, hγ, ?_⟩
      rw [← hSU]
      ext y
      simp only [mem_inter_iff, mem_sdiff]
      tauto
    obtain ⟨Γ, hΓS, hΓV⟩ := exists_support_eq_of_isCutBy hcut
      (fun x hx => ⟨hbQ hx, fun h => h.2.2 hx.2⟩) fun v hv => by
        by_cases hb : v ∈ I.boundary M
        · exact ⟨1, by norm_num, hasStarAt_empty (hstar1 v (hQ.2.1 hv.1) hb), fun _ => rfl⟩
        · have hV : v ∈ V := by
            by_contra hV
            exact hv.2 ⟨hv.1, hV, hb⟩
          obtain ⟨n, hn⟩ := hstar v hV
          exact ⟨n, fun h => h2 v hV (h ▸ hn), hasStarAt_empty hn, fun h => absurd h hb⟩
    refine ⟨Γ, hΓS, ?_⟩
    rw [hΓV]
    ext x
    constructor
    · rintro ⟨hx, hb⟩
      by_contra hV
      exact hx.2 ⟨hx.1, hV, hb⟩
    · exact fun hx => ⟨⟨hVQ hx, fun h => h.2.1 hx⟩, (hVS hx).2⟩
  · rintro ⟨Γ, rfl, rfl⟩
    exact ⟨Γ.isCompact_support, fun _ hx => ⟨Γ.mem_support_iff.2 (Or.inl hx.1), hx.2⟩,
      fun _ hx hb => Γ.isCurveAt_of_notMem hx.1 fun hV => hx.2 ⟨hV, hb⟩,
      fun _ hx hb => Γ.isCurveAt_of_mem_boundary (Γ.mem_V_of_mem_boundary hx.1 hb) hb,
      (Γ.finite_V.subset sdiff_subset).isClosed, (Γ.finite_V.subset sdiff_subset).isDiscrete,
      fun _ hv => ⟨_, Γ.hasStarAt_valence hv.1⟩,
      fun v hv h2 => Γ.valence_ne_two v hv.1 ((Γ.hasStarAt_valence hv.1).unique h2)⟩

end ManifoldGraph
