/-
Representatives of mapping classes on graphs without marked vertices.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Relabel
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.SpaceMap

/-!
# Representatives on graphs without marked vertices

For a graph without marked vertices the blow-up changes nothing, so a fat map represents a mapping
class as soon as its map of spaces is homotopic to a homeomorphism of the class in the thickening
of the graph itself.

* `Surface.FatGraph.FatMap.blowUpWord_inl`: the blown up image of a dart.
* `Surface.FatGraph.Represents.of_homotopic`: the criterion.
-/

noncomputable section

open scoped Manifold
open unitInterval

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- A point of an edge path goes to the point of the image of the path. -/
theorem relabelSpace_pathPoint (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d))
    (hτ : ∀ d, e (G.τ d) = H.τ (e d)) (u : G.Dart) {v : H.Dart} {l : List G.Dart} (hl : l ≠ [])
    (s : ℝ) :
    relabelSpace e hσ hτ (G.pathPoint u l s) = H.pathPoint v (l.map e) s := by
  have hlt : min ⌊s⌋₊ (l.length - 1) < l.length :=
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos)
  rw [pathPoint, pathPoint, if_neg hl, if_neg (by simpa using hl)]
  simp only [List.length_map, relabelSpace_mk]
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by simpa using hlt),
    List.getElem_map]

namespace FatMap

/-- Without marked vertices in the target there are no arcs round punctures. -/
theorem junction_eq_nil (g : FatMap G H) (hH : H.marked = ∅) (x y : g.Strands) :
    g.junction x y = [] := by
  have h : ∀ x y : g.Strands, g.forwardArc x y = [] := fun x y =>
    dif_neg (by simp [hH])
  unfold junction
  split_ifs <;> simp [h]

/-- Without marked vertices in the target the blown up image of a dart is its image. -/
theorem blowUpWord_inl (g : FatMap G H) (hH : H.marked = ∅) (d : G.Dart) :
    g.blowUpWord (.inl d) = (g.word d).map Sum.inl := by
  change g.edgeWord d = _
  simp only [edgeWord, g.junction_eq_nil hH, List.nil_append, List.append_nil, dite_eq_ite,
    ite_self]
  conv_rhs => rw [← List.map_getElem_finRange (g.word d)]
  rw [List.map_map]
  induction List.finRange (g.word d).length with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

end FatMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- **The criterion.**  A fat map of a graph without marked vertices to itself represents a
mapping class when, in the thickening of the graph, its map of spaces is homotopic to a
homeomorphism of the class. -/
theorem Represents.of_homotopic {g : FatMap G G} (hG : G.marked = ∅) (θ : G.Thickening ≃ₜ S)
    (φ : homeoGroup o (∅ : Set S)) {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F)
    (hh : (((θ : C(G.Thickening, S)).comp G.toThickening).comp F).Homotopic
      (((φ.1 : C(S, S)).comp (θ : C(G.Thickening, S))).comp G.toThickening)) :
    Represents g (QuotientGroup.mk φ) := by
  obtain ⟨gb, hw, hb⟩ := g.exists_blowUpMap
  let r := relabelSpace (blowUpEquiv hG) (blowUpEquiv_σ hG) (blowUpEquiv_τ hG)
  let Fb : C(G.blowUp.Space, G.blowUp.Space) :=
      (r : C(G.Space, G.blowUp.Space)).comp (F.comp (r.symm : C(G.blowUp.Space, G.Space)))
  have hinl : ∀ x : G.blowUp.Dart, ∃ d, Sum.inl d = x := fun x =>
    ⟨(blowUpEquiv hG).symm x, (blowUpEquiv hG).apply_symm_apply x⟩
  have hFb : gb.IsSpaceMap Fb := fun x t => by
    obtain ⟨d, rfl⟩ := hinl x
    have hr : r.symm (Space.mk (G := G.blowUp) (Sum.inl d) t) = Space.mk d t :=
      r.symm_apply_eq.2 rfl
    have hlen : (gb.word (Sum.inl d)).length = (g.word d).length := by
      rw [hw, g.blowUpWord_inl hG]; exact List.length_map _
    change r (F (r.symm (Space.mk (G := G.blowUp) (Sum.inl d) t))) = _
    rw [hr, hF d t]
    change r (G.pathPoint (g.base d) (g.word d) _) =
      G.blowUp.pathPoint (gb.base (Sum.inl d)) (gb.word (Sum.inl d))
        ((gb.word (Sum.inl d)).length * (t : ℝ))
    rw [hlen, hw, g.blowUpWord_inl hG,
      relabelSpace_pathPoint _ _ _ (v := gb.base (Sum.inl d)) _ (g.word_ne_nil d)]
    rfl
  let θb : G.blowUp.Thickening ≃ₜ S := (blowUpHomeomorph hG).trans θ
  have hθb : (θb : C(G.blowUp.Thickening, S)).comp G.blowUp.toThickening =
      (((θ : C(G.Thickening, S)).comp G.toThickening).comp (r.symm : C(G.blowUp.Space, G.Space))) :=
    ContinuousMap.ext fun x => by
      obtain ⟨y, rfl⟩ := r.surjective x
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, r.symm_apply_apply]
      show θ (blowUpHomeomorph hG (G.blowUp.toThickening (r y))) = θ (G.toThickening y)
      rw [← relabelThickening_toThickening]
      exact congrArg θ ((relabelThickening _ _ _).symm_apply_apply _)
  refine ⟨θb, φ, gb, Fb, rfl, hw, hb, hFb, ?_⟩
  have h₁ : ((θb : C(G.blowUp.Thickening, S)).comp G.blowUp.toThickening).comp Fb =
      (((θ : C(G.Thickening, S)).comp G.toThickening).comp F).comp
          (r.symm : C(G.blowUp.Space, G.Space)) := by
    rw [hθb]
    ext x
    simp [Fb]
  have h₂ : ((φ.1 : C(S, S)).comp (θb : C(G.blowUp.Thickening, S))).comp G.blowUp.toThickening =
      (((φ.1 : C(S, S)).comp (θ : C(G.Thickening, S))).comp G.toThickening).comp
          (r.symm : C(G.blowUp.Space, G.Space)) := by
    rw [ContinuousMap.comp_assoc, hθb]
    rfl
  rw [h₁, h₂]
  exact hh.comp (ContinuousMap.Homotopic.refl _)

end FatGraph

end Surface

end
