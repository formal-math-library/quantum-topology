/-
The links of the simplices of a combinatorial manifold are connected.
-/
import Canon.Lemmas.Links2.PiecewiseLinear.FiniteRealisation
import Canon.Lemmas.TuraevViro.Simplicial.Realisation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# The links of the simplices of a combinatorial manifold are connected

## Main results

* `HandleCalculus.reflTransGen_shareFacet_of_subset`: top simplices at a simplex are joined through
  facets at it.
* `PreAbstractSimplicialComplex.hasConnectedLink`: the case of an ordered complex of dimension 3.
-/

open Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **Top simplices at a simplex of a manifold are chained through facets at it.** -/
theorem reflTransGen_shareFacet_of_subset {m : ℕ} {T : SimplicialComplex ℝ E}
    (hT : T.IsCombinatorialManifoldWithBoundary (m + 1)) {s a b : Finset E}
    (hconn : s = ∅ → IsPreconnected T.space) (ha : a ∈ T.faces) (hac : a.card = m + 2)
    (hb : b ∈ T.faces) (hbc : b.card = m + 2) (hsa : s ⊆ a) (hsb : s ⊆ b) :
    Relation.ReflTransGen (fun a b => s ⊆ a ∩ b ∧ ShareFacet T (m + 1) a b) a b := by
  obtain rfl | ⟨v, hv⟩ := s.eq_empty_or_nonempty
  · exact (reflTransGen_shareFacet hT (hconn rfl) ha hac hb hbc).lift id
      fun _ _ h => ⟨Finset.empty_subset _, h⟩
  cases m with
  | zero =>
    by_cases hab : a = b
    · exact hab ▸ .refl
    refine .single ⟨Finset.subset_inter hsa hsb, ha, hb, hac, hbc, le_antisymm ?_
      (Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨hsa hv, hsb hv⟩⟩)⟩
    have := Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h : a ∩ b = a =>
      hab (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h) (hbc.trans hac.symm).le))
    omega
  | succ m =>
    have hvT : {v} ∈ T.faces := T.down_closed ha (Finset.singleton_subset_iff.2 (hsa hv))
      (Finset.singleton_nonempty v)
    have hfin := finite_link hT.1 {v}
    have hball := hT.2 v hvT
    have hlink : ∀ r ∈ T.faces, v ∈ r → r.card = m + 3 →
        r.erase v ∈ (T.link {v}).faces ∧ (r.erase v).card = m + 2 := by
      intro r hr hvr hrc
      have hc : (r.erase v).card = m + 2 := by rw [Finset.card_erase_of_mem hvr, hrc]; rfl
      exact ⟨⟨T.down_closed hr (Finset.erase_subset v r) (Finset.card_pos.1 (by omega)),
        Finset.disjoint_singleton_left.2 (Finset.notMem_erase v r),
        by rwa [← Finset.insert_eq, Finset.insert_erase hvr]⟩, hc⟩
    have h := reflTransGen_shareFacet_of_subset (s := s.erase v)
      (isCombinatorialManifoldWithBoundary_sphere_or_ball hfin hball)
      (fun _ => isPreconnected_space_sphere_or_ball hfin hball)
      (hlink a ha (hsa hv) hac).1 (hlink a ha (hsa hv) hac).2 (hlink b hb (hsb hv) hbc).1
      (hlink b hb (hsb hv) hbc).2 (Finset.erase_subset_erase v hsa)
      (Finset.erase_subset_erase v hsb)
    rw [← Finset.insert_erase (hsa hv), ← Finset.insert_erase (hsb hv)]
    refine h.lift (insert v) fun p q ⟨hs, ⟨hp, hvp, hpu⟩, ⟨hq, hvq, hqu⟩, hpc, hqc, hc⟩ => ?_
    rw [Finset.disjoint_singleton_left] at hvp hvq
    refine ⟨?_, by rwa [Finset.insert_eq], by rwa [Finset.insert_eq], ?_, ?_, ?_⟩
    · rw [← Finset.insert_inter_distrib, ← Finset.insert_erase hv]
      exact Finset.insert_subset_insert v hs
    · rw [Finset.card_insert_of_notMem hvp, hpc]
    · rw [Finset.card_insert_of_notMem hvq, hqc]
    · rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem
        (fun hv => hvp (Finset.mem_inter.1 hv).1), hc]

end HandleCalculus

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

open Classical in
/-- **The links of the simplices of a combinatorial 3-manifold are connected.** -/
theorem hasConnectedLink (hfin : K.faces.Finite)
    (hK : (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifoldWithBoundary 3) {s : Finset V}
    (hs : s ∈ K.faces) : K.HasConnectedLink s := by
  obtain ⟨n, φ, L, hφ, hL⟩ := exists_realisation hfin
  have hLm : L.IsCombinatorialManifoldWithBoundary 3 :=
    (isCombinatorialManifoldWithBoundary_iff_of_image hfin hφ hL).2 hK
  have hinj : ∀ {u : Finset V}, u ∈ K.faces → Set.InjOn φ u := fun hu =>
    hφ.mono fun _ hx => subset_vertices_of_mem hu hx
  have hmem : ∀ {u : Finset V}, u ∈ K.faces → u.image φ ∈ L.faces := fun hu => hL ▸ ⟨_, hu, rfl⟩
  have hsub : ∀ σ : K.OrdTetrahedron, s.image φ ⊆ σ.verts.image φ ↔ s ⊆ σ.verts := fun σ =>
    image_subset_image_iff_of_mem hφ hs σ.verts_mem
  constructor
  · obtain ⟨t, ht, hst, hc⟩ := HandleCalculus.exists_topFace hLm (hmem hs)
    obtain ⟨σ, rfl⟩ := exists_image_verts_eq hφ hL ht hc
    exact ⟨σ, (hsub σ).1 hst⟩
  · intro σ τ hσ hτ
    have hc : ∀ σ : K.OrdTetrahedron, (σ.verts.image φ).card = 4 := fun σ =>
      (Finset.card_image_of_injOn (hinj σ.verts_mem)).trans σ.card_verts
    have h := HandleCalculus.reflTransGen_shareFacet_of_subset hLm (s := s.image φ)
      (fun h => absurd h ((K.isRelLowerSet_faces hs).1.image φ).ne_empty) (hmem σ.verts_mem) (hc σ)
      (hmem τ.verts_mem) (hc τ) ((hsub σ).2 hσ) ((hsub τ).2 hτ)
    generalize ht : τ.verts.image φ = t at h
    induction h generalizing τ with
    | refl =>
      rw [OrdTetrahedron.verts_injective
        (((image_subset_image_iff_of_mem hφ τ.verts_mem σ.verts_mem).1 ht.le).antisymm
          ((image_subset_image_iff_of_mem hφ σ.verts_mem τ.verts_mem).1 ht.ge))]
    | @tail t' t _ htt ih =>
      obtain ⟨σ', rfl⟩ := exists_image_verts_eq hφ hL htt.2.1 htt.2.2.2.1
      subst ht
      have hσ' := (hsub σ').1 (htt.1.trans Finset.inter_subset_left)
      refine (ih σ' hσ' rfl).tail ⟨Finset.subset_inter hσ' hτ, ?_⟩
      rw [← Finset.card_image_of_injOn ((hinj σ'.verts_mem).mono (Finset.inter_subset_left)),
        Finset.image_inter_of_injOn]
      · exact htt.2.2.2.2.2
      · exact hφ.mono (Set.union_subset (subset_vertices_of_mem σ'.verts_mem)
          (subset_vertices_of_mem τ.verts_mem))

end PreAbstractSimplicialComplex
