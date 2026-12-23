import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.WeightShells
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformedBoundaries
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedRegion
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SpanningChains

/-!
# Seifert chains outside a shell of the weight of some vertices

An open part of space is embedded in a triangulated manifold off a subcomplex, the weight of the
other vertices being small near the rest of space. If cycles generate the first homology of a thin
shell about the subcomplex, and ribbons join them to outer cycles, each component of a link in the
rest bounds a chain made of ribbons, a chain at which the weight exceeds a given value, off given
parts of regions there, and a completion where the weight is small.

## Main results

* `Canon.FieldDegree.exists_spanning_of_shells`.
-/

noncomputable section

open Set Function Module

namespace Canon.FieldDegree

variable {M : Type} [TopologicalSpace M] (T : Triangulation M) (D : Finset (Fin T.numVertices))
  (L : Link) {Z : Set (EuclideanSpace ℝ (Fin 3))} {g : C(↥Z, M)} {κ : Type*} [Fintype κ]
      {ι : Type*} {I : Finset ι}
  {R K : ι → Set (EuclideanSpace ℝ (Fin 3))} {ε a b : ℝ}

/-- A chain with boundary over the higher weights is replaced by one over the higher weights with
the same boundary. -/
theorem exists_boundary_eq_above_weight (hg : Topology.IsEmbedding g)
    (hpos : ∀ x, 0 < ∑ v ∈ D, T.weights (g x) v) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hrange : T.weightShell D a b ⊆ range g) {n : ℕ} {S : singularChains ↥Z (n + 2)}
    (hS : singularBoundary ↥Z (n + 1) S ∈
      chainsWithin {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} (n + 1)) :
    ∃ S' ∈ chainsWithin {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} (n + 2),
      singularBoundary ↥Z (n + 1) S' = singularBoundary ↥Z (n + 1) S := by
  have hc : Continuous fun x : ↥Z => ∑ v ∈ D, T.weights (g x) v :=
    (T.continuous_sum_weights D).comp g.continuous
  set P := {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v}
  set Q := {x : ↥Z | ∑ v ∈ D, T.weights (g x) v < b}
  have hPQ : P ∪ Q = univ := eq_univ_of_forall fun x =>
    (lt_or_ge a (∑ v ∈ D, T.weights (g x) v)).imp id (fun h => h.trans_lt hab)
  refine exists_boundary_eq_left (Q := Q) (isOpen_lt continuous_const hc)
    (isOpen_lt hc continuous_const)
    (fun y hy q hq hqy => ?_) hS
    (hPQ ▸ chainsWithin_univ (X := ↥Z) (n := n + 2) ▸ AddSubgroup.mem_top S) rfl
  have hV : MapsTo g Q (T.weightShell D 0 b) := fun x hx => ⟨hpos x, hx⟩
  have hV' : MapsTo g (P ∩ Q) (T.weightShell D a b) := fun x hx => hx
  obtain ⟨r, hr, hrq⟩ := exists_boundary_eq_of_deformation
    (T.exists_deformation_weightShell D ha hab le_rfl hb)
    (pushChain_mem_chainsWithin g hV hq)
    (by rw [← pushChain_singularBoundary, hqy]; exact pushChain_mem_chainsWithin g hV' hy)
  obtain ⟨w, hw, hwy⟩ := exists_boundary_eq_preimage hg hrange (y := y) hr
    (by rw [hrq, ← pushChain_singularBoundary, hqy])
  exact ⟨w, chainsWithin_mono (fun x hx => hx.1) hw, hwy⟩

/-- Generators of the thin shell and ribbons from them to outer cycles give the spanning chains:
the outer part where the weight exceeds the bound and off given parts of regions there, the
completion where the weight is small. -/
theorem exists_spanning_of_shells (hZ : IsOpen Z) (hg : Topology.IsEmbedding g)
    (hpos : ∀ x, 0 < ∑ v ∈ D, T.weights (g x) v)
    (hclosed : IsClosed (Subtype.val '' {x : ↥Z | ε ≤ ∑ v ∈ D, T.weights (g x) v}))
    (hLU : ∀ j t, ∀ h : L.curve j t ∈ Z, ∑ v ∈ D, T.weights (g ⟨L.curve j t, h⟩) v < ε)
    (hεrange : T.weightShell D 0 ε ⊆ range g)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (habrange : T.weightShell D a b ⊆ range g)
    {z' z : κ → singularChains ↥Z 1} {ribbon : κ → singularChains ↥Z 2}
    (hbd : ∀ k, singularBoundary ↥Z 1 (ribbon k) = z k - z' k)
    (hgen : ∀ c ∈ chainsWithin (T.weightShell D 0 ε) 1, singularBoundary M 0 c = 0 →
      ∃ m : κ → ℤ, ∃ d ∈ chainsWithin (T.weightShell D 0 ε) 2,
        singularBoundary M 1 d = c - ∑ k, m k • pushChain g 1 (z' k))
    (hR : ∀ s ∈ I, IsOpen (R s) ∧ ContractibleSpace (R s) ∧
      R s ⊆ Subtype.val '' {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} ∧ IsCompact (K s) ∧
      K s ⊆ R s ∧ ∃ p ∈ R s, Nonempty (↥(R s \ K s) ≃ₜ ↥(R s \ {p})))
    (hRdis : (I : Set ι).PairwiseDisjoint R)
    (hz : ∀ k, pushChain (subtypeInclusion Z) 1 (z k) ∈
      chainsWithin (Subtype.val '' {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} \ ⋃ s ∈ I, K s) 1)
    (i : Fin L.numComponents) :
    ∃ n : κ → ℤ,
      ∃ S ∈ chainsWithin
        (Subtype.val '' {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} \ ⋃ s ∈ I, K s) 2,
      ∃ C ∈ chainsWithin (Subtype.val '' {x : ↥Z | ε ≤ ∑ v ∈ D, T.weights (g x) v})ᶜ 2,
        singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = -∑ k, n k • pushChain
            (subtypeInclusion Z) 1 (z k) ∧
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
              ((∑ k, n k • pushChain (subtypeInclusion Z) 2 (ribbon k)) + S) =
            -∑ k, n k • pushChain (subtypeInclusion Z) 1 (z' k) ∧
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
              ((∑ k, n k • pushChain (subtypeInclusion Z) 2 (ribbon k)) + S + C) =
            (curveEdge (L.curve i) (L.smooth i).continuous).toChain := by
  have hc : Continuous fun x : ↥Z => ∑ v ∈ D, T.weights (g x) v :=
    (T.continuous_sum_weights D).comp g.continuous
  set γ := (curveEdge (L.curve i) (L.smooth i).continuous).toChain
  set U : Set (EuclideanSpace ℝ (Fin 3)) := (Subtype.val ''
      {x : ↥Z | ε ≤ ∑ v ∈ D, T.weights (g x) v})ᶜ
  have hUZ : U ∩ Z = Subtype.val '' (g ⁻¹' T.weightShell D 0 ε) := by
    ext x
    refine ⟨fun ⟨hU, hx⟩ => ⟨⟨x, hx⟩, ⟨hpos _, not_le.1 fun h => hU ⟨⟨x, hx⟩, h, rfl⟩⟩, rfl⟩,
      ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨fun ⟨p', hp', e⟩ => (not_lt.2 hp') (Subtype.val_injective e ▸ hp.2), p.2⟩
  obtain ⟨c, hc'⟩ := exists_boundary_eq_of_cycle
    (singularBoundary_curveEdge (L.smooth i).continuous (L.periodic i))
  have hγ : γ ∈ chainsWithin U 1 := chainsWithin_mono (range_subset_iff.2 fun t => by
    rintro ⟨⟨_, hx⟩, hp, rfl⟩
    exact (not_lt.2 hp) (hLU i t hx)) (curveEdge_mem _)
  have hcu : c ∈ chainsWithin (U ∪ Z) 2 := by
    have hUZ' : U ∪ Z = univ := eq_univ_of_forall fun x => by
      by_cases hx : x ∈ Z
      exacts [Or.inr hx, Or.inl fun ⟨p, _, e⟩ => hx (e ▸ p.2)]
    rw [hUZ', chainsWithin_univ]
    exact AddSubgroup.mem_top c
  have hgen' : ∀ y ∈ chainsWithin (U ∩ Z) 1, singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 y = 0 →
      ∃ m : κ → ℤ, ∃ d ∈ chainsWithin (U ∩ Z) 2, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 d =
        y - ∑ k, m k • pushChain (subtypeInclusion Z) 1 (z' k) := fun y hy hy0 => by
    obtain ⟨y', rfl⟩ := exists_pushChain_eq (chainsWithin_mono inter_subset_right hy)
    rw [hUZ] at hy ⊢
    have hy'' : y' ∈ chainsWithin (g ⁻¹' T.weightShell D 0 ε) 1 := by
      have := chainRestriction_mem_preimage (U := Z) hy
      rwa [chainRestriction_pushChain, preimage_image_eq _ Subtype.val_injective] at this
    obtain ⟨m, r, hr, hrb⟩ := exists_boundary_eq_sub_sum_preimage hg hεrange hgen hy''
      (pushChain_subtypeInclusion_injective _ (by
        rw [pushChain_singularBoundary, hy0, map_zero]))
    refine ⟨m, pushChain (subtypeInclusion Z) 2 r,
      pushChain_mem_chainsWithin (subtypeInclusion Z) (mapsTo_image Subtype.val _) hr, ?_⟩
    rw [← pushChain_singularBoundary, hrb, map_sub, map_sum]
    simp only [map_zsmul]
  obtain ⟨n, S₀, hS₀, C, hC, hS₀b, hCb⟩ := exists_spanning_of_generators hclosed.isOpen_compl hZ
    (z := fun k => pushChain (subtypeInclusion Z) 1 (z' k))
    hgen' hγ hcu hc'
  set ρ := ∑ k, n k • pushChain (subtypeInclusion Z) 2 (ribbon k)
  have hρb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 ρ =
      (∑ k, n k • pushChain (subtypeInclusion Z) 1 (z k)) -
      ∑ k, n k • pushChain (subtypeInclusion Z) 1 (z' k) := by
    simp only [ρ, map_sum, map_zsmul, ← pushChain_singularBoundary, hbd, map_sub, zsmul_sub,
      Finset.sum_sub_distrib]
  have hρ : ρ ∈ chainsWithin Z 2 := sum_mem fun k _ => zsmul_mem
    (pushChain_mem (subtypeInclusion Z) (fun p => p.2) _) _
  have hb' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S₀ - ρ) =
      -∑ k, n k • pushChain (subtypeInclusion Z) 1 (z k) := by
    rw [map_sub, hS₀b, hρb]
    abel
  have hbmem := neg_mem (sum_mem fun k (_ : k ∈ Finset.univ) => zsmul_mem (hz k) (n k))
  obtain ⟨S₂, hS₂⟩ := exists_pushChain_eq (sub_mem hS₀ hρ)
  have hS₂b : singularBoundary ↥Z 1 S₂ ∈
      chainsWithin {x : ↥Z | a < ∑ v ∈ D, T.weights (g x) v} 1 := by
    have := chainRestriction_mem_preimage (U := Z) (chainsWithin_mono sdiff_subset hbmem)
    rwa [← hb', ← hS₂, ← pushChain_singularBoundary, chainRestriction_pushChain,
      preimage_image_eq _ Subtype.val_injective] at this
  obtain ⟨S₁, hS₁, hS₁b⟩ :=
    exists_boundary_eq_above_weight T D hg hpos ha hab hb habrange (n := 0) hS₂b
  have hS₁b' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (pushChain (subtypeInclusion Z) 2 S₁) =
      -∑ k, n k • pushChain (subtypeInclusion Z) 1 (z k) := by
    rw [← pushChain_singularBoundary, hS₁b, pushChain_singularBoundary, hS₂, hb']
  obtain ⟨S, hS, hSb⟩ := exists_boundary_eq_off_regions (n := 0) I
    (hZ.isOpenMap_subtype_val _ (isOpen_lt continuous_const hc)) hR hRdis
    (by rw [finrank_euclideanSpace_fin]; omega) hbmem
    (pushChain_mem_chainsWithin (subtypeInclusion Z) (mapsTo_image Subtype.val _) hS₁) hS₁b'
  refine ⟨n, S, hS, C, hC, hSb, ?_, ?_⟩
  · rw [map_add, hρb, hSb]
    abel
  · rw [map_add, map_add, hρb, hSb, hCb]
    abel

end Canon.FieldDegree

end
