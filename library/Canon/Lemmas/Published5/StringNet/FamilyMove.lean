import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.Published5.StringNet.SmallMoves
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# Moves of disjoint discs

A move of the plane is carried out in all discs of a family of disjoint discs at once. It keeps the
classes of graphs if it does so in every one of the discs.

## Main definitions

* `Published5.StringNet.KeepsClass`: a map of the surface keeps the classes of graphs.

## Main results

* `Published5.StringNet.mapData_agreeOutside_of_eqOn`: moves that differ only on strands.
* `Published5.StringNet.exists_familyMove`: one move of the plane in all discs of a family.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u a

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type a}
  {h : A → ℂ → S}

/-- Two moves of the surface that differ only where a graph consists of strands which both keep
carry the graph to graphs that agree. -/
theorem mapData_agreeOutside_of_eqOn {φ ψ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ)
    (hψ : IsSurfaceAut σ ψ) (G : ColouredGraph C σ univ) {N : GraphData C S} {K B : Set S}
    (hK : IsCompact K) (hB : IsClosed B) (hKB : Disjoint K B) (heq : ∀ x ∉ B, φ x = ψ x)
    (ha : G.AgreeOutside N K) (hφN : (mapData φ N).AgreeOutside N ∅)
    (hψN : (mapData ψ N).AgreeOutside N ∅) :
    (mapData φ G.toGraphData).AgreeOutside (mapData ψ G.toGraphData) ∅ := by
  have := σ.t2Space
  have himg : ψ '' K = φ '' K := image_congr fun x hx => (heq x (disjoint_left.1 hKB hx)).symm
  have h₁ : (mapData φ G.toGraphData).AgreeOutside (mapData ψ G.toGraphData) (φ '' K) :=
    AgreeOutside.trans (AgreeOutside.mapData ha)
      (AgreeOutside.trans (agreeOutside_mono (empty_subset _) hφN)
        (AgreeOutside.trans (agreeOutside_mono (empty_subset _) ⟨hψN.2, hψN.1⟩)
          (himg ▸ AgreeOutside.mapData ⟨ha.2, ha.1⟩)))
  have h₂ : (mapData φ G.toGraphData).AgreeOutside (mapData ψ G.toGraphData) (φ '' B ∪ ψ '' B) :=
    agreeOutside_mapData G φ.continuous ψ.continuous
      ((φ.isClosedMap _ hB).union (ψ.isClosedMap _ hB))
      (fun x hx => heq x fun h => hx (.inl (mem_image_of_mem φ h)))
      fun x hx => heq x fun h => hx (.inr (mem_image_of_mem ψ h))
  refine agreeOutside_mono ?_ (agreeOutside_inter (mapGraph hφ (mapsTo_univ _ _) G)
    (mapGraph hψ (mapsTo_univ _ _) G) (hK.image φ.continuous).isClosed
      ((φ.isClosedMap _ hB).union (ψ.isClosedMap _ hB)) h₁ h₂)
  rintro x ⟨hx, hx' | hx'⟩
  · exact ((disjoint_image_iff φ.injective).2 hKB).le_bot ⟨hx, hx'⟩
  · exact ((disjoint_image_iff ψ.injective).2 hKB).le_bot ⟨himg.symm ▸ hx, hx'⟩

variable (k : Type*) [Field k] [PivotalCategoryB C] [Preadditive C] [Linear k C]

variable (σ) in
/-- A map of the surface keeps the classes of the graphs with a boundary value. -/
def KeepsClass (φ : S → S) {U : Set S} (L : LegFamily C U) : Prop :=
  ∀ G : GraphWithLegs σ U L, ∃ G' : GraphWithLegs σ U L,
    G'.toGraphData = mapData φ G.toGraphData ∧ SpaceWithLegs.mk k G = SpaceWithLegs.mk k G'

/-- **One move of the plane in all discs of a family.** -/
theorem exists_familyMove [Finite A] (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
    (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare)) {F : ℂ ≃ₜ ℂ}
    (hF : IsPlaneAut F) : ∃ Φ : S ≃ₜ S, IsSurfaceAut σ Φ ∧
      (∀ a, ∀ z ∈ unitSquare, Φ (h a z) = h a (F z)) ∧
      (∀ x, (∀ a, x ∉ h a '' unitSquare) → Φ x = x) ∧
      ∀ {U : Set S} {L : LegFamily C U}, (∀ a, KeepsClass σ k (discMap (h a) F) L) →
        KeepsClass σ k Φ L := by
  classical
  have := Fintype.ofFinite A
  have := σ.t2Space
  suffices H : ∀ s : Finset A, ∃ Φ : S ≃ₜ S, IsSurfaceAut σ Φ ∧
      (∀ a ∈ s, ∀ z ∈ unitSquare, Φ (h a z) = h a (F z)) ∧
      (∀ x, (∀ a ∈ s, x ∉ h a '' unitSquare) → Φ x = x) ∧
      ∀ {U : Set S} {L : LegFamily C U}, (∀ a, KeepsClass σ k (discMap (h a) F) L) →
        KeepsClass σ k Φ L by
    obtain ⟨Φ, h1, h2, h3, h4⟩ := H Finset.univ
    exact ⟨Φ, h1, fun a => h2 a (Finset.mem_univ a), fun x hx => h3 x fun a _ => hx a, h4⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨.refl S, .refl, fun a ha => (Finset.notMem_empty a ha).elim, fun _ _ => rfl,
      fun _ G => ⟨G, rfl, rfl⟩⟩
  | insert a s has ih =>
    obtain ⟨Φ, h1, h2, h3, h4⟩ := ih
    obtain ⟨φ, hφ, e⟩ := exists_surfaceAut_discMap (hd a) hF
    refine ⟨Φ.trans φ, h1.trans hφ, fun b hb z hz => ?_, fun x hx => ?_, fun {U L} hL G => ?_⟩
    · change φ (Φ (h b z)) = _
      rw [e]
      rcases eq_or_ne b a with rfl | hne
      · rw [h3 _ fun b' hb' hx => disjoint_left.1 (hdis (ne_of_mem_of_not_mem hb' has).symm)
          (mem_image_of_mem _ hz) hx, discMap_apply (hd b) _ hz]
      · rw [h2 b (Finset.mem_of_mem_insert_of_ne hb hne) z hz, discMap_of_notMem fun hx =>
          disjoint_left.1 (hdis hne) (mem_image_of_mem _ (hF.mapsTo_unitSquare hz)) hx]
    · change φ (Φ x) = x
      rw [h3 x fun b hb => hx b (Finset.mem_insert_of_mem hb), e,
        discMap_of_notMem (hx a (Finset.mem_insert_self a s))]
    · obtain ⟨G₁, e₁, k₁⟩ := h4 hL G
      obtain ⟨G₂, e₂, k₂⟩ := hL a G₁
      exact ⟨G₂, by rw [e₂, e₁, ← e]; rfl, k₁.trans k₂⟩

end Published5.StringNet
