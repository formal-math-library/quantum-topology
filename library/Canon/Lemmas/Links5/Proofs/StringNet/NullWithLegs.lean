/-
Null combinations of graphs with legs are relations of the topological string nets.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Closing
import Canon.Lemmas.Links5.Proofs.StringNet.Opening
import Canon.Lemmas.Links5.Proofs.StringNet.PictureOutside
import Canon.Lemmas.Links5.Proofs.StringNet.SamePictures
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Null
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.ChainStep

/-!
# Null combinations of graphs with legs

The vertices at the ends of the legs are taken out of a graph with legs, and its class in the space
of topological string nets with boundary points is formed. Pictures of the graph away from the ends
remain pictures, so the class depends on the values of the graph in the discs of the surface only.

## Main results

* `Links5.StringNet.toSpace_eq_of_close`: the class depends on the graph with vertices at the ends.
* `Links5.StringNet.sum_toSpace_close_eq_zero`: null combinations are relations.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc ColouredGraph HasValue Leg
  legsObj)
open BordismPresentation.StringNets (agreeOutside_mono AgreeOutside.trans continuousOn_disc
  openUnitSquare_subset)
open Canon.StringNet (GraphData SlicedNet IsEmbeddedSquare toSpace unitSquare openUnitSquare
  occursOutside_refl)
open Published5.StringNet (LegFamily GraphWithLegs strands)

universe w s v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}
  {o : Canon.SurfaceOrientation S} {B : Canon.StringNet.BoundaryValue S C}
  {G G' : Canon.StringNet.ColouredGraph o R B} {K : Set S}

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- What occurs in a graph with vertices at the ends of the legs occurs in the graph with legs. -/
theorem occursOutside_of_close
    (h : (closeData G.toGraphData).OccursOutside (closeData G'.toGraphData) K) :
    G.OccursOutside G'.toGraphData K := by
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨he, hc⟩ := closeData_vertexColour_left G.toGraphData v
  obtain ⟨v', hv', he', hc', hg⟩ := (occursOutside_topData h).2 (Fin.castAdd _ v)
    (by rwa [show (topData (closeData G.toGraphData)).vertex (Fin.castAdd _ v) = G.vertex v from
      Fin.append_left _ _ v])
  have hvv := hv'.trans (Fin.append_left _ _ v)
  induction v' using Fin.addCases with
  | right b => exact ((vertex_mem G v).2 ⟨b, (Fin.append_right _ _ b).symm.trans hvv⟩).elim
  | left v' =>
    obtain ⟨he₁, hc₁⟩ := closeData_vertexColour_left G'.toGraphData v'
    refine ⟨v', (Fin.append_left _ _ v').symm.trans hvv, he.trans (he'.trans he₁.symm), ?_,
      fun i a ha => ?_⟩
    · rw [← hc, ← hc₁, Category.assoc, eqToHom_trans] at hc'
      exact (cancel_mono (eqToHom (congrArg (Canon.endsObject id) he₁))).1
        (by rwa [Category.assoc, eqToHom_trans])
    · obtain ⟨a', ha', h'⟩ := hg i a
        ((congrArg (·[i]?) (closeData_halfEdges_left G.toGraphData v)).trans ha)
      exact ⟨a', (congrArg (·[i]?) (closeData_halfEdges_left G'.toGraphData v')).symm.trans ha', h'⟩

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Graphs with legs agree where the graphs with vertices at the ends of the legs do. -/
theorem agreeOutside_of_close
    (h : (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) K) :
    G.AgreeOutside G'.toGraphData K :=
  ⟨occursOutside_of_close h.1, occursOutside_of_close h.2⟩

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A graph with legs has the pictures of each graph that is, up to the numbering and the
parameters, the graph with vertices at the ends of the legs. -/
theorem presents_of_agreeOutside_close {D : BordismPresentation.StringNet.GraphData C S}
    (ha : D.AgreeOutside (closeData G.toGraphData) ∅) {g : ℂ → S}
    (hg : IsEmbeddedSquare o (R \ range B.point) g)
    {L : List (C × Bool)} {N : SlicedNet C L} (hN : (topData D).Presents g N) : G.Presents g N :=
  presents_of_close (presents_of_agreeOutside (eq_of_inner_edge_eq G) ha hN) fun b w hw hb => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := isStarVertex N hw
    exact (hg.mapsTo (openUnitSquare_subset h)).2 ⟨b, hb⟩

variable [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]

attribute [local instance] PivotalCategoryB.toOther

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **The class of a graph with legs depends only on the graph with vertices at their ends**, up to
the numbering and the parameters. -/
theorem toSpace_eq_of_close
    (ha : (closeData G.toGraphData).AgreeOutside (closeData G'.toGraphData) ∅) :
    toSpace k o R B G = toSpace k o R B G' := by
  rcases isEmpty_or_nonempty (Fin G.numVertices) with h | ⟨⟨v⟩⟩
  · have h' : IsEmpty (Fin G'.numVertices) := ⟨fun v =>
      h.elim ((agreeOutside_of_close ha).2.2 v (notMem_empty _)).choose⟩
    have := Function.isEmpty G.source
    have := Function.isEmpty G'.source
    exact Canon.StringNet.toSpace_eq_of_reindexing k G G' ⟨.equivOfIsEmpty _ _, .equivOfIsEmpty _ _,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨g, hg, -, hp⟩ := G.star v
  have hp' := presents_of_agreeOutside_close ha hg ((partMapCloseData G).presents
    Function.injective_id (fun v a ha h => by simpa [h] using (G.mem_halfEdges v a).1 ha)
      hg.mapsTo hp)
  have hK := agreeOutside_mono (empty_subset (g '' unitSquare)) ha
  have hr : ∀ D : GraphData B, D.AgreeOutside D (g '' unitSquare) := fun D =>
    ⟨occursOutside_refl D _, occursOutside_refl D _⟩
  have := sum_toSpace_eq_zero (k := k) (x := ![1, -1]) (Γ := ![G, G']) (g := fun _ => g)
    (N := fun _ => _) (Fin.forall_fin_two.2 ⟨⟨hg, hp⟩, hg, hp'⟩) (fun i j => ⟨eqOn_refl _ _, rfl,
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨hr _, agreeOutside_of_close hK⟩,
        Fin.forall_fin_two.2 ⟨agreeOutside_of_close ⟨hK.2, hK.1⟩, hr _⟩⟩ : ∀ i j,
          (![G, G'] i).AgreeOutside (![G, G'] j).toGraphData (g '' unitSquare)) i j⟩) (by simp)
  simpa [sub_eq_zero, ← sub_eq_add_neg] using this

/-- A function of graphs that is the class of the topological graph on the graphs with legs, and
zero on the other graphs, respects pictures in the surface. -/
theorem isPictureLocal_of_close (h : IsSqueeze σ V R F F' O φ) {d : ℂ → S}
    (hd : IsEmbeddedDisc σ U d)
    {f : ColouredGraph C σ univ → Canon.StringNet.Space k (topOrientation σ) R (endValue V)}
    (hf : ∀ (Γ : GraphWithLegs σ U V) (G : Canon.StringNet.ColouredGraph (topOrientation σ) R
      (endValue V)), Γ.AgreeOutside (closeData G.toGraphData) ∅ →
        f Γ.toColouredGraph = toSpace k (topOrientation σ) R (endValue V) G)
    (hf' : ∀ Γ : ColouredGraph C σ univ, (¬ ∃ K ⊆ U, IsCompact K ∧
      Γ.AgreeOutside (strands V.1) K) → f Γ = 0) : IsPictureLocal k d f := by
  have := σ.t2Space
  intro Q L n x Γ E N hQ hE hEE hN ha h0
  by_cases hleg : ∃ i₀, ∃ K ⊆ U, IsCompact K ∧ (Γ i₀).AgreeOutside (strands V.1) K
  · obtain ⟨i₀, K, hKU, hK, hK'⟩ := hleg
    have hall : ∀ i, ∃ K ⊆ U, IsCompact K ∧ (Γ i).AgreeOutside (strands V.1) K := fun i =>
      ⟨K ∪ d '' Q, union_subset hKU (image_subset_iff.2 fun z hz => hd.mapsTo (hQ.subset hz)),
        hK.union (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)),
        AgreeOutside.trans (agreeOutside_mono subset_union_right (ha i i₀))
          (agreeOutside_mono subset_union_left hK')⟩
    choose G Γ' hΓ' ha' using fun i => exists_open h ⟨Γ i, hall i⟩
    have hc : ∀ i, (Γ i).AgreeOutside (closeData (G i).toGraphData) ∅ := fun i =>
      hΓ' i ▸ ⟨(ha' i).2, (ha' i).1⟩
    have hg : ∀ i, IsEmbeddedSquare (topOrientation σ) (R \ range (endValue V).point) (d ∘ E i) :=
      fun i =>
        have hi := (hE i).isEmbeddedSquare (isEmbeddedSquare hd) hQ.subset
        ⟨hi.isEmbedding, fun z hz => ⟨h.subset (hi.mapsTo hz), fun ⟨b, hb⟩ =>
          h.end_notMem _ (List.getElem_mem b.2) (mem_of_eq_of_mem hb (h.subset (hi.mapsTo hz)))⟩,
          hi.positive⟩
    have himg : ∀ i, (d ∘ E i) '' unitSquare = d '' Q := fun i => by
      rw [image_comp, (hE i).image_eq]
    rw [Finset.sum_congr rfl fun i _ => congrArg (x i • ·) (hf ⟨Γ i, hall i⟩ (G i) (hc i))]
    refine sum_toSpace_eq_zero (fun i =>
      ⟨hg i, presents_of_agreeOutside_close (hc i) (hg i) (hN i)⟩)
      (fun i j => ⟨(hEE i j).comp_left, (himg i).trans (himg j).symm, ?_⟩) h0
    rw [himg]
    have hm := fun i => agreeOutside_mono (empty_subset (d '' Q)) (hc i)
    exact agreeOutside_of_close (AgreeOutside.trans ⟨(hm i).2, (hm i).1⟩
      (AgreeOutside.trans (ha i j) (hm j)))
  · exact Finset.sum_eq_zero fun i _ => by rw [hf' _ fun h => hleg ⟨i, h⟩, smul_zero]

/-- **Null combinations of graphs with legs** are relations of the topological graphs with these
legs. -/
theorem sum_toSpace_close_eq_zero (h : IsSqueeze σ V R F F' O φ) {n : ℕ} {x : Fin n → k}
    {Γ : Fin n → GraphWithLegs σ U V}
    {G : Fin n → Canon.StringNet.ColouredGraph (topOrientation σ) R (endValue V)}
    (hG : ∀ i, (Γ i).AgreeOutside (closeData (G i).toGraphData) ∅) {d : ℂ → S} {L : List (Leg C)}
    {y : Fin n → (𝟙_ C ⟶ legsObj L)} (hd : IsEmbeddedDisc σ U d)
    (hv : ∀ i, HasValue (Γ i).toGraphData d BordismPresentation.StringNet.unitSquare L (y i))
    (ha : ∀ i j, (Γ i).AgreeOutside (Γ j).toGraphData
      (d '' BordismPresentation.StringNet.unitSquare))
    (h0 : ∑ i, x i • y i = 0) :
    ∑ i, x i • toSpace k (topOrientation σ) R (endValue V) (G i) = 0 := by
  classical
  have := σ.t2Space
  let f (Γ : ColouredGraph C σ univ) :
      Canon.StringNet.Space k (topOrientation σ) R (endValue V) :=
    if hΓ : ∃ K ⊆ U, IsCompact K ∧ Γ.AgreeOutside (strands V.1) K then
      toSpace k (topOrientation σ) R (endValue V) (exists_open h ⟨Γ, hΓ⟩).choose else 0
  have hf : ∀ (Γ : GraphWithLegs σ U V) (G : Canon.StringNet.ColouredGraph (topOrientation σ) R
      (endValue V)), Γ.AgreeOutside (closeData G.toGraphData) ∅ →
        f Γ.toColouredGraph = toSpace k (topOrientation σ) R (endValue V) G := fun Γ G hG => by
    obtain ⟨Γ', h1, h2⟩ := (exists_open h ⟨Γ.toColouredGraph, Γ.agree⟩).choose_spec
    exact (dif_pos Γ.agree).trans (toSpace_eq_of_close (AgreeOutside.trans (h1 ▸ h2) hG))
  have := (isPictureLocal_of_close h hd hf fun Γ hΓ => dif_neg hΓ).sum_eq_zero
    (hd.mono (subset_univ U)) hv ha h0
  rwa [Finset.sum_congr rfl fun i _ => congrArg (x i • ·) (hf (Γ i) (G i) (hG i))] at this

end Links5.StringNet

end
