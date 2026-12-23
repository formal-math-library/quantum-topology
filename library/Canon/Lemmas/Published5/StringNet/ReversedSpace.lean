import Canon.Lemmas.BordismPresentation.StringNet.ReversedTwice
import Canon.Lemmas.BordismPresentation.StringNet.ReversedValue
import Canon.Lemmas.Published5.StringNet.LegClass
import Canon.Lemmas.Published5.StringNet.LegEdges
import Canon.Lemmas.Published5.StringNet.ReversedLegs

/-!
# String-net spaces with legs in the other direction

The string-net space of a boundary value does not change when all legs run in the other direction
with dual colours: all edges of the graphs are reversed.

## Main results

* `Published5.StringNet.exists_reverseMap`: the linear map.
* `Published5.StringNet.exists_reverseEquiv`: it is an isomorphism.
-/

namespace Published5.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C] {D D' : C → C}
  (θ : ∀ X : C, (Xᘁ : C) ≅ D X) (θ' : ∀ X : C, (Xᘁ : C) ≅ D' X)
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V W : LegFamily C U}

/-- The graph with legs with all edges reversed. -/
theorem exists_reverseGraph (hW : W.1 = V.1.map (reverseStrand D)) (Γ : GraphWithLegs σ U V) :
    ∃ Γ' : GraphWithLegs σ U W, Γ'.toGraphData = reverseData θ Γ.toGraphData := by
  obtain ⟨K, hKU, hK, h⟩ := Γ.agree
  exact ⟨⟨reverseGraph θ Γ.toColouredGraph, K, hKU, hK,
    AgreeOutside.trans (AgreeOutside.reverse θ h) (hW ▸ agreeOutside_reverse_strands θ V.1 K)⟩, rfl⟩

/-- **The linear map** that reverses all edges. -/
theorem exists_reverseMap (hW : W.1 = V.1.map (reverseStrand D)) :
    ∃ T : SpaceWithLegs k σ U V →ₗ[k] SpaceWithLegs k σ U W, ∀ Γ Γ',
      Γ'.toGraphData = reverseData θ Γ.toGraphData →
        T (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  choose R hR using exists_reverseGraph θ (σ := σ) hW
  have hT : nullWithLegs k σ U V ≤
      LinearMap.ker (Finsupp.linearCombination k fun Γ => SpaceWithLegs.mk k (R Γ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, x, Γ, M, h, y, hd, hy, ha, h0, rfl⟩
    have hs := SpaceWithLegs.sum_smul_mk k (x := x) (G := fun i => R (Γ i)) hd
      (fun i => (hR (Γ i)).symm ▸ hasValue_reverse (hy i)
        (relabelled_self (map_colour_dualLeg D M) (y i)))
      (fun i j => by
        rw [hR, hR]
        exact AgreeOutside.reverse θ (ha i j)) (by
          simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp])
    simpa [map_sum] using hs
  refine ⟨Submodule.liftQ _ _ hT, fun Γ Γ' h => (Submodule.liftQ_apply ..).trans ?_⟩
  rw [Finsupp.linearCombination_single, one_smul,
    GraphWithLegs.ext_toGraphData (h.trans (hR Γ).symm)]

/-- A graph with all edges reversed twice has the class of the graph, when the colours of the legs
are given back. -/
theorem SpaceWithLegs.mk_reverse_reverse
    (hV : ∀ p ∈ V.1, ∃ h : p.2 = D' (D p.2), doubleDualIso θ θ' p.2 = eqToIso h)
    {Γ Γ' : GraphWithLegs σ U V}
    (h : Γ'.toGraphData = reverseData θ' (reverseData θ Γ.toGraphData)) :
    SpaceWithLegs.mk k Γ' = SpaceWithLegs.mk k Γ := by
  have := σ.t2Space
  have hF := isLocalIn_legClass (k := k) (σ := σ) V
  have hmk : ∀ Γ : GraphWithLegs σ U V, legClass k V Γ.toColouredGraph = SpaceWithLegs.mk k Γ :=
    fun Γ => dif_pos Γ.agree
  rw [← hmk, ← hmk]
  refine ((hF.recolourAll_eq (subset_univ U) Γ.toColouredGraph
    (fun e => doubleDualIso θ θ' (Γ.colour e)) Γ.vertexColour fun e => ?_).trans
      (hF.congr (h ▸ agreeOutside_reverse_reverse θ θ' Γ.toGraphData ∅))).symm
  rcases Γ.isInner_or_colour_mem e with he | ⟨p, hp, hpe⟩
  · exact .inr he
  · exact .inl (hpe ▸ hV p hp)

/-- The linear map that reverses all edges has a left inverse of the same kind. -/
theorem exists_reverseMap_comp_eq_id (hW : W.1 = V.1.map (reverseStrand D))
    (hD : ∀ p ∈ V.1, ∀ q ∈ V.1, D p.2 = D q.2 → p.2 = q.2)
    {T : SpaceWithLegs k σ U V →ₗ[k] SpaceWithLegs k σ U W}
    (hT : ∀ Γ Γ', Γ'.toGraphData = reverseData θ Γ.toGraphData →
      T (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ') :
    ∃ (D' : C → C) (θ' : ∀ X : C, (Xᘁ : C) ≅ D' X), V.1 = W.1.map (reverseStrand D') ∧
      (∀ p ∈ W.1, ∀ q ∈ W.1, D' p.2 = D' q.2 → p.2 = q.2) ∧
      ∀ T' : SpaceWithLegs k σ U W →ₗ[k] SpaceWithLegs k σ U V,
        (∀ Γ Γ', Γ'.toGraphData = reverseData θ' Γ.toGraphData →
          T' (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ') → T' ∘ₗ T = LinearMap.id := by
  obtain ⟨D', θ', h⟩ := exists_dual_inverse θ (P := {X | ∃ p ∈ V.1, p.2 = X})
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact hD p hp q hq)
  have h := fun p hp => h p.2 ⟨p, hp, rfl⟩
  have hV : V.1 = W.1.map (reverseStrand D') := by
    rw [hW, List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun p hp => Prod.ext ?_ (h p hp).1)
    funext t
    exact congrArg p.1 (by ring)
  refine ⟨D', θ', hV, ?_, fun T' hT' => SpaceWithLegs.hom_ext fun Γ => ?_⟩
  · rw [hW]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro p hp q hq e
    exact congrArg D ((h p hp).1.trans (e.trans (h q hq).1.symm))
  · obtain ⟨Γ', h1⟩ := exists_reverseGraph θ hW Γ
    obtain ⟨Γ'', h2⟩ := exists_reverseGraph θ' hV Γ'
    rw [LinearMap.comp_apply, hT Γ Γ' h1, hT' Γ' Γ'' h2]
    exact SpaceWithLegs.mk_reverse_reverse k θ θ' h (h2.trans (congrArg _ h1))

/-- **The legs may run in the other direction.** The string-net space of a boundary value is
isomorphic to that of the legs in the other direction with dual colours, when different colours of
legs have different duals. -/
theorem exists_reverseEquiv (hW : W.1 = V.1.map (reverseStrand D))
    (hD : ∀ p ∈ V.1, ∀ q ∈ V.1, D p.2 = D q.2 → p.2 = q.2) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k] SpaceWithLegs k σ U W, ∀ Γ Γ',
      Γ'.toGraphData = reverseData θ Γ.toGraphData →
        e (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  obtain ⟨T, hT⟩ := exists_reverseMap k θ (σ := σ) hW
  obtain ⟨D', θ', hV, hD', h⟩ := exists_reverseMap_comp_eq_id k θ hW hD hT
  obtain ⟨T', hT'⟩ := exists_reverseMap k θ' (σ := σ) hV
  obtain ⟨D'', θ'', hW', -, h'⟩ := exists_reverseMap_comp_eq_id k θ' hV hD' hT'
  obtain ⟨T'', hT''⟩ := exists_reverseMap k θ'' (σ := σ) hW'
  have h1 := h T' hT'
  have h2 := h' T'' hT''
  refine ⟨.ofLinearMap T T' (LinearMap.ext fun x => ?_) h1, hT⟩
  have := congrArg T'' (LinearMap.congr_fun h1 (T' x))
  exact (LinearMap.congr_fun h2 _).symm.trans (this.trans (LinearMap.congr_fun h2 x))

end Published5.StringNet
