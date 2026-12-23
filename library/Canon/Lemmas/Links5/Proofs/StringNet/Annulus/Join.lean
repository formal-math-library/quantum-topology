/-
Graphs joined along legs, their legs and their classes.
-/
import Canon.Lemmas.FurtherTheorems.AnnularNets.StackExists
import Canon.Lemmas.Published5.StringNet.Class
import Canon.Lemmas.Published5.StringNet.JoinLegs
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Graphs with legs that are joined of two parts

## Main results

* `Links5.StringNet.join_agreeOutside_strands`: the legs of a joined graph.
* `Links5.StringNet.sum_join_left`, `Links5.StringNet.sum_join_right`: a null combination stays null
  when a fixed graph is joined to its members.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

namespace Links5.StringNet

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- **The legs of a joined graph**: where one of the two graphs is missing, the other one has
them. -/
theorem join_agreeOutside_strands {G₁ G₂ : ColouredGraph C σ univ} (m : MeetAtLegs G₁ G₂)
    {L : List ((ℝ → S) × C)} (hL : ∀ p ∈ L, Continuous p.1) {K₁ K₂ : Set S} (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) (hd : Disjoint K₁ᶜ K₂ᶜ) (h₁ : G₂.support ⊆ K₁) (h₂ : G₁.support ⊆ K₂)
    (a₁ : G₁.AgreeOutside (strands L) K₁) (a₂ : G₂.AgreeOutside (strands L) K₂) :
    m.join.AgreeOutside (strands L) (K₁ ∩ K₂) := by
  have b₁ : m.join.AgreeOutside (strands L) K₁ :=
    AgreeOutside.trans (agreeOutside_mono h₁ m.join_agreeOutside_left) a₁
  have b₂ : m.join.AgreeOutside (strands L) K₂ :=
    AgreeOutside.trans (agreeOutside_mono h₂ m.join_agreeOutside_right) a₂
  exact ⟨occursOutside_of_disjoint (continuousOn_graph_edge _) hK₁ hK₂ hd b₁.1 b₂.1,
    occursOutside_of_disjoint (fun e => (hL _ (List.getElem_mem e.2)).continuousOn) hK₁ hK₂ hd
      b₁.2 b₂.2⟩

variable [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C] {U : Set S} {V : LegFamily C U}
  {n : ℕ} {x : Fin n → k} {M : List (Leg C)} {h : ℂ → S} {y : Fin n → (𝟙_ C ⟶ legsObj M)}
  {G : Fin n → ColouredGraph C σ univ} {G' : ColouredGraph C σ univ}
  {J : Fin n → GraphWithLegs σ U V}

/-- **A fixed graph joined to a null combination**, at the ends of its legs. -/
theorem sum_join_left (m : ∀ i, MeetAtLegs (G i) G') (hJ : ∀ i, (J i).toColouredGraph = (m i).join)
    (hd : IsEmbeddedDisc σ U h) (hG' : Disjoint (h '' unitSquare) G'.support)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (J i) = 0 := by
  have := σ.t2Space
  refine SpaceWithLegs.sum_smul_mk k hd (fun i => ?_) (fun i j => ?_) h0
  · rw [hJ]
    exact (m i).hasValue_left isPiece_unitSquare hG' (hy i)
  · have := (m i).join_congr (m j) (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hd)).isClosed isClosed_empty (ha i j) (agreeOutside_self _ _)
        (by rwa [union_self]) (empty_disjoint _)
    rwa [union_empty, ← hJ, ← hJ] at this

/-- **A null combination joined to a fixed graph**, at the ends of its legs. -/
theorem sum_join_right (m : ∀ i, MeetAtLegs G' (G i)) (hJ : ∀ i, (J i).toColouredGraph = (m i).join)
    (hd : IsEmbeddedDisc σ U h) (hG' : Disjoint (h '' unitSquare) G'.support)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (J i) = 0 := by
  have := σ.t2Space
  refine SpaceWithLegs.sum_smul_mk k hd (fun i => ?_) (fun i j => ?_) h0
  · rw [hJ]
    exact (m i).hasValue_right isPiece_unitSquare hG' (hy i)
  · have := (m i).join_congr (m j) isClosed_empty (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hd)).isClosed (agreeOutside_self _ _) (ha i j) (empty_disjoint _)
        (by rwa [union_self])
    rwa [empty_union, ← hJ, ← hJ] at this

end Links5.StringNet
