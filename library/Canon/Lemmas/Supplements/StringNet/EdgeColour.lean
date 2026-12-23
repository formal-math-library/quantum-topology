import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Slides
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation

/-!
# The value of a graph in a disc and the colours of its edges

Morphisms slide along the edges inside a disc without a change of the value in the disc.  So the
value does not see an isomorphism in the colour of such an edge, and it is additive in the colour.

## Main definitions

* `Supplements.StringNet.discValue`: the value of a graph in a disc.
* `Supplements.StringNet.recolourEdge`: a graph with another colour of one edge.

## Main results

* `Supplements.StringNet.hasValue_slide`: morphisms slide along the edges inside a disc.
* `Supplements.StringNet.hasValue_recolourEdge_iff`: isomorphic colours of an edge.
* `Supplements.StringNet.exists_sum_hasValue_recolourEdge`: sums of colours of an edge.
-/

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory Autonomous Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism that `p : X ⟶ Y` and `j : Y ⟶ X` give on an edge seen from one of its ends: `p`
where the edge starts and the dual of `j` where it ends. -/
def endMap {X Y : C} (p : X ⟶ Y) (j : Y ⟶ X) :
    ∀ b : Bool, _root_.StringNet.signed b X ⟶ _root_.StringNet.signed b Y
  | true => p
  | false => jᘁ

/-- On half-edges, a morphism at the start of one edge. -/
theorem endMap_update {n : ℕ} {X : Fin n → C} (e : Fin n) (a : X e ⟶ X e) :
    (fun x : Fin n × Bool => endMap (Function.update (fun f => 𝟙 (X f)) e a x.1) (𝟙 (X x.1)) x.2) =
      Function.update (fun x : Fin n × Bool => 𝟙 (_root_.StringNet.signed x.2 (X x.1))) (e, true)
        (show _root_.StringNet.signed true (X e) ⟶ _ from a) := by
  funext ⟨f, b⟩
  rcases eq_or_ne f e with rfl | hf
  · cases b
    · rw [Function.update_of_ne fun h => Bool.noConfusion (congrArg Prod.snd h)]
      exact rightAdjointMate_id
    · rw [Function.update_self, Function.update_self]
      rfl
  · rw [Function.update_of_ne fun h => hf (congrArg Prod.fst h), Function.update_of_ne hf]
    cases b
    · exact rightAdjointMate_id
    · rfl

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- The graph with the colours `Y` of the edges, the morphisms `p` composed into the colours of the
vertices where the edges start and the duals of `j` into those where they end. -/
noncomputable abbrev recolourEdges (G : ColouredGraph C σ U) {Y : Fin G.numEdges → C}
    (p : ∀ e, G.colour e ⟶ Y e) (j : ∀ e, Y e ⟶ G.colour e) : ColouredGraph C σ U :=
  recolourAll G Y fun v => G.vertexColour v ≫ eqToHom (halfEdges_lineObj G.colour _).symm ≫
    listMap (fun a : Fin G.numEdges × Bool => endMap (p a.1) (j a.1) a.2) (G.halfEdges v) ≫
      eqToHom (halfEdges_lineObj Y _)

/-- The graph with the edge `e`, coloured `X`, coloured `Y` instead: `p : X ⟶ Y` is composed into
the colour of the vertex where `e` starts and the dual of `j : Y ⟶ X` into that where it ends. -/
noncomputable abbrev recolourEdge (G : ColouredGraph C σ U) (e : Fin G.numEdges) {Y : C}
    (p : G.colour e ⟶ Y) (j : Y ⟶ G.colour e) : ColouredGraph C σ U :=
  let t : ∀ f, Σ Y : C, (G.colour f ⟶ Y) × (Y ⟶ G.colour f) :=
    Function.update (fun f => ⟨G.colour f, 𝟙 _, 𝟙 _⟩) e ⟨Y, p, j⟩
  recolourEdges G (fun f => (t f).2.1) fun f => (t f).2.2

/-- The colours of the vertices, with `a` at the start of the edge `e`. -/
noncomputable abbrev startColour (G : ColouredGraph C σ U) (e : Fin G.numEdges)
    (a : G.colour e ⟶ G.colour e) : ∀ v, 𝟙_ C ⟶ lineObj (G.ends v) :=
  (recolourEdges G (Function.update (fun f => 𝟙 (G.colour f)) e a) fun _ => 𝟙 _).vertexColour

/-- The identity at the start of an edge changes no colour. -/
theorem startColour_id (G : ColouredGraph C σ U) (e : Fin G.numEdges) :
    startColour G e (𝟙 _) = G.vertexColour := by
  funext v
  have h : (fun x : Fin G.numEdges × Bool => endMap (Function.update (fun f => 𝟙 (G.colour f)) e
      (𝟙 _) x.1) (𝟙 (G.colour x.1)) x.2) = fun _ => 𝟙 _ :=
    (endMap_update e _).trans (Function.update_eq_self _ _)
  change G.vertexColour v ≫ _ ≫ listMap _ _ ≫ _ = _
  rw [h, listMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A morphism at the start of an edge does not change the colours of the other vertices. -/
theorem startColour_of_ne (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (a : G.colour e ⟶ G.colour e) {v} (hv : G.source e ≠ v) :
    startColour G e a v = G.vertexColour v := by
  have h : (e, true) ∉ G.halfEdges v := fun h => hv ((G.mem_halfEdges v _).1 h)
  refine Eq.trans ?_ (congrFun (startColour_id G e) v)
  change G.vertexColour v ≫ _ ≫ listMap _ _ ≫ _ = G.vertexColour v ≫ _ ≫ listMap _ _ ≫ _
  rw [endMap_update, endMap_update, listMap_update_of_notMem _ _ h, listMap_update_of_notMem _ _ h]

/-- The colour of a vertex is additive in the morphism at the start of an edge there. -/
theorem startColour_add [Preadditive C] [MonoidalPreadditive C] (G : ColouredGraph C σ U)
    (e : Fin G.numEdges) (a b : G.colour e ⟶ G.colour e) : startColour G e (a + b) (G.source e) =
      startColour G e a (G.source e) + startColour G e b (G.source e) := by
  change G.vertexColour _ ≫ _ ≫ listMap _ _ ≫ _ =
    G.vertexColour _ ≫ _ ≫ listMap _ _ ≫ _ + G.vertexColour _ ≫ _ ≫ listMap _ _ ≫ _
  rw [endMap_update, endMap_update, endMap_update, ← Preadditive.comp_add, ← Preadditive.comp_add,
    ← Preadditive.add_comp]
  congr 3
  exact listMap_update_add _ _ _ _ (G.nodup_halfEdges _) ((G.mem_halfEdges _ _).2 rfl)

variable [PivotalCategoryB C] [T2Space S] {h : ℂ → S} {L : List (Leg C)}

omit [T2Space S] in
open Classical in
/-- The value of a graph in the disc `h` on the legs `L`, zero when it has none. -/
noncomputable def discValue [Preadditive C] (h : ℂ → S) (L : List (Leg C))
    (G : ColouredGraph C σ U) : 𝟙_ C ⟶ legsObj L :=
  if H : ∃ c, HasValue G.toGraphData h unitSquare L c then H.choose else 0

variable [Preadditive C]

/-- The value is what its name says. -/
theorem discValue_eq (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) {G : ColouredGraph C σ U}
    {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c) :
    discValue h L G = c := by
  have H : ∃ c, HasValue G.toGraphData h unitSquare L c := ⟨c, hc⟩
  rw [discValue, dif_pos H]
  exact HasValue.eq hC G hd isPiece_unitSquare H.choose_spec hc

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [PivotalCategoryB C] [T2Space S] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [Category.{v} C] in
/-- The rim of a disc does not meet its open part. -/
theorem disjoint_rim (hd : IsEmbeddedDisc σ univ h) :
    Disjoint (h '' frontier unitSquare) (h '' openUnitSquare) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
  obtain rfl := hd.injOn (openUnitSquare_subset hw) (isPiece_unitSquare.frontier_subset hz) he
  exact hz.2 (interior_unitSquare.symm ▸ hw)

/-- **The value in a disc is local** inside it. -/
theorem isLocalIn_discValue (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) :
    IsLocalIn k (h '' openUnitSquare) (discValue h L : ColouredGraph C σ univ → _) where
  kills g hg n a G L' y ha hy h0 := by
    have hgu : g '' unitSquare ⊆ h '' openUnitSquare := hg.mapsTo.image_subset
    by_cases H : ∃ i c, HasValue (G i).toGraphData h unitSquare L c
    · obtain ⟨i, c, hc⟩ := H
      have hall : ∀ j, ∃ c, HasValue (G j).toGraphData h unitSquare L c := fun j => by
        exact exists_value (G j) hd (HasLegs.of_agreeOutside (G j)
          (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed (ha i j)
          ((disjoint_rim hd).mono_right hgu) (hasLegs_of_hasValue (G i) hd hc isPiece_unitSquare))
      choose c hc using hall
      obtain ⟨f, hf⟩ := exists_linear_value_of_agreeOutside (k := k) hC hd (hg.mono (subset_univ _))
        (hgu.trans (image_mono openUnitSquare_subset))
        ((image_mono openUnitSquare_subset).trans hgu) G hy ha hc
      simp only [discValue_eq hC hd (hc _), hf, ← map_smul, ← map_sum, h0, map_zero]
    · simp only [not_exists] at H
      simp [discValue, H]
  congr G G' ha := by
    by_cases H : ∃ c, HasValue G.toGraphData h unitSquare L c
    · obtain ⟨c, hc⟩ := H
      rw [discValue_eq hC hd hc, discValue_eq hC hd (hasValue_of_agreeOutside (G' := G')
        isClosed_empty ha hc isPiece_unitSquare (disjoint_empty _))]
    · rw [discValue, discValue, dif_neg H, dif_neg fun ⟨c, hc⟩ => H ⟨c, hasValue_of_agreeOutside
        (G := G') (G' := G) isClosed_empty ⟨ha.2, ha.1⟩ hc isPiece_unitSquare (disjoint_empty _)⟩]

/-- Morphisms slide along the edges inside the disc. -/
theorem slides_discValue (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ univ) {X Y : Fin G.numEdges → C}
    (g : ∀ e, X e ⟶ Y e) (hg : ∀ e, MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare) ∨
      ∃ h : X e = Y e, g e = eqToHom h) : Slides (discValue h L) G g := by
  classical
  have hopen := isOpen_image_disc hd isOpen_openUnitSquare subset_rfl
  refine (isLocalIn_discValue (k := k) (isUnitCentral_of_surjective k hk) hd).slides (subset_univ _)
    (Finset.univ.filter fun e => MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare))
    (fun e he => ?_) g fun e he => (hg e).resolve_left (by simpa using he)
  replace he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare) := by simpa using he
  refine ⟨?_, ?_, fun τ hτ => ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (G.edge_zero e ▸ he ⟨le_rfl, zero_le_one⟩))
  · exact mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (G.edge_one e ▸ he ⟨zero_le_one, le_rfl⟩))
  · obtain ⟨g, hg, hK⟩ := exists_disc_inside hd (isCompact_Icc.image_of_continuousOn
      (continuousOn_graph_edge G e)) he.image_subset
    exact exists_isStraightStretch_of_mem G hg hτ (hK ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩)

omit [PivotalCategoryB C] [T2Space S] [Preadditive C] in
/-- The legs in a disc do not see the colours of the vertices and of the edges inside. -/
theorem hasLegs_recolourAll (hd : IsEmbeddedDisc σ univ h) {G : ColouredGraph C σ U}
    {X Y : Fin G.numEdges → C} {a : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (X a.1, a.2))}
    (b : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (Y a.1, a.2)))
    (hXY : ∀ e, MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare) ∨ X e = Y e)
    (H : HasLegs (recolourAll G X a).toGraphData h unitSquare L) :
    HasLegs (recolourAll G Y b).toGraphData h unitSquare L where
  mem_frontier := H.mem_frontier
  isLegAt x hx := by
    obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt x hx
    refine ⟨e, τ, hτ, he, ((hXY e).resolve_left fun hin => ?_).symm.trans hc, hev⟩
    exact disjoint_left.1 (disjoint_rim hd) (mem_image_of_mem h (H.mem_frontier x hx))
      (he ▸ hin (Ioo_subset_Icc_self hτ))
  nodup := H.nodup
  isCcw := H.isCcw
  exists_leg := H.exists_leg
  vertex_ne := H.vertex_ne

omit [MonoidalPreadditive C] in
/-- Graphs with the same legs in a disc have the same values when they have one value. -/
theorem hasValue_iff_of_discValue_eq (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    {G G' : ColouredGraph C σ U} (he : discValue h L G = discValue h L G')
    (hl : HasLegs G.toGraphData h unitSquare L ↔ HasLegs G'.toGraphData h unitSquare L)
    (c : 𝟙_ C ⟶ legsObj L) :
    HasValue G.toGraphData h unitSquare L c ↔ HasValue G'.toGraphData h unitSquare L c := by
  have key : ∀ {H H' : ColouredGraph C σ U}, discValue h L H = discValue h L H' →
      (HasLegs H.toGraphData h unitSquare L → HasLegs H'.toGraphData h unitSquare L) →
      HasValue H.toGraphData h unitSquare L c → HasValue H'.toGraphData h unitSquare L c := by
    intro H H' he hl hv
    obtain ⟨c', hc'⟩ := exists_value H' hd (hl (hasLegs_of_hasValue H hd hv isPiece_unitSquare))
    rwa [← discValue_eq hC hd hv, he, discValue_eq hC hd hc']
  exact ⟨key he hl.1, key he.symm hl.2⟩

/-- **Morphisms slide along the edges inside a disc** without a change of the value. -/
theorem hasValue_slide (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {X Y : Fin G.numEdges → C}
    (g : ∀ e, X e ⟶ Y e) (hg : ∀ e, MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare) ∨
      ∃ h : X e = Y e, g e = eqToHom h)
    (w : ∀ v, 𝟙_ C ⟶ listObj (fun a => _root_.StringNet.mixed a.2 (X a.1) (Y a.1)) (G.halfEdges v))
    (c : 𝟙_ C ⟶ legsObj L) :
    HasValue (recolourAll G X fun v => w v ≫ listMap (fun a : Fin G.numEdges × Bool =>
      _root_.StringNet.toSource a.2 (g a.1)) _ ≫ eqToHom (halfEdges_lineObj X _)).toGraphData
      h unitSquare L c ↔
    HasValue (recolourAll G Y fun v => w v ≫ listMap (fun a : Fin G.numEdges × Bool =>
      _root_.StringNet.toTarget a.2 (g a.1)) _ ≫ eqToHom (halfEdges_lineObj Y _)).toGraphData
      h unitSquare L c :=
  hasValue_iff_of_discValue_eq (isUnitCentral_of_surjective k hk) hd
    (slides_discValue hk hd (G.ofSubset (subset_univ U)) g hg w)
    ⟨hasLegs_recolourAll hd _ fun e => (hg e).imp_right fun ⟨h, _⟩ => h,
      hasLegs_recolourAll hd _ fun e => (hg e).imp_right fun ⟨h, _⟩ => h.symm⟩ c

/-- The value does not see where on an edge inside the disc the morphisms are. -/
theorem hasValue_recolourEdges (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {Y : Fin G.numEdges → C}
    (p : ∀ e, G.colour e ⟶ Y e) (j : ∀ e, Y e ⟶ G.colour e)
    (hj : ∀ e, MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare) ∨
      ∃ h : Y e = G.colour e, j e = eqToHom h) (c : 𝟙_ C ⟶ legsObj L) :
    HasValue (recolourEdges G p j).toGraphData h unitSquare L c ↔ HasValue
      (recolourEdges G (fun e => p e ≫ j e) fun _ => 𝟙 _).toGraphData h unitSquare L c := by
  let κ : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.signed a.2 (G.colour a.1) ⟶
      _root_.StringNet.mixed a.2 (Y a.1) (G.colour a.1)
    | (e, true) => p e
    | (_, false) => 𝟙 _
  have key := hasValue_slide (L := L) hk hd G j hj (fun v => (G.vertexColour v ≫
    eqToHom (halfEdges_lineObj G.colour _).symm) ≫ listMap κ _) c
  have h1 : ∀ a, κ a ≫ _root_.StringNet.toSource a.2 (j a.1) = endMap (p a.1) (j a.1) a.2
    | (_, true) => Category.comp_id _
    | (_, false) => Category.id_comp _
  have h2 : ∀ a, κ a ≫ _root_.StringNet.toTarget a.2 (j a.1) =
      endMap (p a.1 ≫ j a.1) (𝟙 (G.colour a.1)) a.2
    | (_, true) => rfl
    | (_, false) => (Category.id_comp _).trans rightAdjointMate_id.symm
  simp only [comp_listMap_comp h1, comp_listMap_comp h2, Category.assoc] at key
  exact key

/-- The value of a graph with the edge `e` recoloured, with both morphisms at its start. -/
theorem hasValue_recolourEdge (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare)) {Y : C} (p : G.colour e ⟶ Y)
    (j : Y ⟶ G.colour e) (c : 𝟙_ C ⟶ legsObj L) :
    HasValue (recolourEdge G e p j).toGraphData h unitSquare L c ↔
      HasValue (recolourEdges G (Function.update (fun f => 𝟙 (G.colour f)) e (p ≫ j))
        fun _ => 𝟙 _).toGraphData h unitSquare L c := by
  let t : ∀ f, Σ Y : C, (G.colour f ⟶ Y) × (Y ⟶ G.colour f) :=
    Function.update (fun f => ⟨G.colour f, 𝟙 _, 𝟙 _⟩) e ⟨Y, p, j⟩
  have h0 : t e = ⟨Y, p, j⟩ := Function.update_self ..
  have ht : ∀ f, f ≠ e → t f = ⟨G.colour f, 𝟙 _, 𝟙 _⟩ := fun f hf => Function.update_of_ne hf _ _
  have hcomp : (fun f => (t f).2.1 ≫ (t f).2.2) =
      Function.update (fun f => 𝟙 (G.colour f)) e (p ≫ j) := by
    funext f
    rcases eq_or_ne f e with rfl | hf
    · rw [h0, Function.update_self]
    · rw [ht f hf, Function.update_of_ne hf]
      exact Category.comp_id _
  rw [← hcomp]
  refine hasValue_recolourEdges hk hd G (fun f => (t f).2.1) (fun f => (t f).2.2) (fun f => ?_) c
  rcases eq_or_ne f e with rfl | hf
  · exact .inl he
  · rw [ht f hf]
    exact .inr ⟨rfl, rfl⟩

/-- **An isomorphism in the colour of an edge keeps the value**: the edge `e` inside the disc may be
recoloured along `p` and `j` with `p ≫ j = 𝟙`. -/
theorem hasValue_recolourEdge_iff (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare)) {Y : C} {p : G.colour e ⟶ Y}
    {j : Y ⟶ G.colour e} (hpj : p ≫ j = 𝟙 _) (c : 𝟙_ C ⟶ legsObj L) :
    HasValue (recolourEdge G e p j).toGraphData h unitSquare L c ↔
      HasValue G.toGraphData h unitSquare L c := by
  have hG : (recolourEdges G (Function.update (fun f => 𝟙 (G.colour f)) e (𝟙 _))
      fun _ => 𝟙 _).toGraphData = G.toGraphData :=
    congrArg (fun a => { G.toGraphData with vertexColour := a }) (startColour_id G e)
  rw [hasValue_recolourEdge hk hd G he, hpj, hG]

/-- **The value is additive in the colour of an edge** inside the disc. -/
theorem exists_sum_hasValue_recolourEdge (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare)) {ι : Type*} [Fintype ι] {Y : ι → C}
    (p : ∀ i, G.colour e ⟶ Y i) (j : ∀ i, Y i ⟶ G.colour e) (hpj : ∑ i, p i ≫ j i = 𝟙 _)
    {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c) :
    ∃ d : ι → (𝟙_ C ⟶ legsObj L), ∑ i, d i = c ∧
      ∀ i, HasValue (recolourEdge G e (p i) (j i)).toGraphData h unitSquare L (d i) := by
  obtain ⟨f, hf, hv⟩ : ∃ f : (𝟙_ C ⟶ lineObj (G.ends (G.source e))) →ₗ[k] (𝟙_ C ⟶ legsObj L),
      f (G.vertexColour (G.source e)) = c ∧
        ∀ a, HasValue (recolour G.toGraphData (G.source e) a) h unitSquare L (f a) :=
    exists_linear_value (k := k) (G.ofSubset (subset_univ U)) hd hc (G.source e) isPiece_unitSquare
      (G.edge_zero e ▸ image_mono openUnitSquare_subset (he ⟨le_rfl, zero_le_one⟩))
  refine ⟨fun i => f (startColour G e (p i ≫ j i) (G.source e)), ?_, fun i => ?_⟩
  · have hsum := map_sum (AddMonoidHom.mk' (fun a => startColour G e a (G.source e))
      (startColour_add G e)) (fun i => p i ≫ j i) Finset.univ
    rw [← map_sum, ← hf, ← startColour_id G e, ← hpj]
    exact congrArg f hsum.symm
  · rw [hasValue_recolourEdge hk hd G he]
    refine (congrArg (HasValue · h unitSquare L _) ?_).mpr (hv _)
    refine congrArg (fun a => { G.toGraphData with vertexColour := a }) ?_
    funext v
    rcases eq_or_ne v (G.source e) with rfl | hne
    · rw [Function.update_self]
    · exact (startColour_of_ne G _ hne.symm).trans (Function.update_of_ne hne ..).symm

end Supplements.StringNet
