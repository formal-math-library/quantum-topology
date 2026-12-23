import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.Published5.StringNet.CollarChange

/-!
# The class of a graph with legs as a local function

The class in the string-net space of a boundary value is extended by zero to all graphs on the whole
surface.  It depends on the values in discs inside the boundary only.

## Main definitions and results

* `Published5.StringNet.legClass`: the class of a graph with given legs, and zero for other graphs.
* `Published5.StringNet.isLocalIn_legClass`: it is a local function.
-/

namespace Published5.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

open scoped Classical in
variable (k) in
/-- The class of a graph with the legs `V`, and zero for the other graphs. -/
noncomputable def legClass (V : LegFamily C U) (Γ : ColouredGraph C σ univ) :
    SpaceWithLegs k σ U V :=
  if h : ∃ K ⊆ U, IsCompact K ∧ Γ.AgreeOutside (strands V.1) K then SpaceWithLegs.mk k ⟨Γ, h⟩ else 0

/-- **The class of a graph with legs is a local function.** -/
theorem isLocalIn_legClass (V : LegFamily C U) :
    IsLocalIn k U (legClass k V : ColouredGraph C σ univ → SpaceWithLegs k σ U V) := by
  have key : ∀ {G G' : ColouredGraph C σ univ} {K : Set S}, K ⊆ U → IsCompact K →
      G.AgreeOutside G'.toGraphData K →
      (∃ K ⊆ U, IsCompact K ∧ G'.AgreeOutside (strands V.1) K) →
        ∃ K ⊆ U, IsCompact K ∧ G.AgreeOutside (strands V.1) K :=
    fun {G G' K} hKU hK h ⟨K', hKU', hK', h'⟩ => ⟨K ∪ K', union_subset hKU hKU', hK.union hK',
      AgreeOutside.trans (agreeOutside_mono subset_union_left h)
        (agreeOutside_mono subset_union_right h')⟩
  refine ⟨fun h hd n x G L y ha hv h0 => ?_, fun G G' h => ?_⟩
  · by_cases hG : ∀ i, ∃ K ⊆ U, IsCompact K ∧ (G i).AgreeOutside (strands V.1) K
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (SpaceWithLegs.sum_smul_mk k
        (G := fun i => ⟨G i, hG i⟩) hd hv ha h0)
      rw [legClass, dif_pos (hG i)]
    · obtain ⟨i, hi⟩ := not_forall.1 hG
      exact Finset.sum_eq_zero fun j _ => by
        rw [legClass, dif_neg fun hj => hi (key hd.mapsTo.image_subset
          (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)) (ha i j) hj),
          smul_zero]
  · by_cases hG : ∃ K ⊆ U, IsCompact K ∧ G.AgreeOutside (strands V.1) K
    · have hG' := key (empty_subset U) isCompact_empty ⟨h.2, h.1⟩ hG
      rw [legClass, legClass, dif_pos hG, dif_pos hG']
      rcases U.eq_empty_or_nonempty with rfl | hU
      · have hV : V.1 = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
          rcases (V.2.2.2 p hp).2.2 with ⟨t, -, ht, -⟩ | ⟨t, -, ht, -⟩ <;>
            exact (frontier_empty (X := S)).subset ht
        have h0 : ∀ G : ColouredGraph C σ univ,
            (∃ K ⊆ (∅ : Set S), IsCompact K ∧ G.AgreeOutside (strands V.1) K) →
              G.numVertices = 0 := fun G ⟨K, hK, _, h⟩ => Nat.eq_zero_of_not_pos fun hG => by
          obtain ⟨v, -⟩ := h.1.2 ⟨0, hG⟩ fun h => hK h
          rw [hV] at v
          exact v.elim0
        exact congrArg _ (GraphWithLegs.ext_toGraphData
          (graphData_eq_of_numVertices_eq_zero (h0 G hG) (h0 G' hG')))
      · exact SpaceWithLegs.mk_eq_of_agreeOutside (V.2.1.interior_eq.symm ▸ hU) h
    · rw [legClass, legClass, dif_neg hG,
        dif_neg fun h' => hG (key (empty_subset U) isCompact_empty h h')]

end Published5.StringNet
