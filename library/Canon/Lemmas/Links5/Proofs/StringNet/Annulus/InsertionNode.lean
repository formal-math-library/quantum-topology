/-
The nodes between the parts of a graph with inserted annulus graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertionParts
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Node
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Plane

/-!
# The nodes of a graph with inserted annulus graphs

Between a graph and the annulus graphs inserted in its collars there are vertical strands, each with
a vertex at which the legs of the two graphs end.

## Main results

* `Links5.StringNet.insertion_agreeOutside_node`: these strands.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (turnOn)
open BordismPresentation.StringNets (mapData)
open FurtherNotions.StringNetUnion Published5.StringNet
open Canon.StringNet

universe s v u

/-- The colour of a numbered vertex of a drawing. -/
theorem exists_toData_vertexColour {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {P E : Type} [Fintype P] [Fintype E]
    (D : Drawing C S P E) (p : P) :
    ∃ he : (D.halfEdges p).map (fun a => (D.colour a.1, a.2)) =
        (topData D.toData).ends (Fintype.equivFin P p),
      (D.vertexColour p ≫ toEnds _) ≫ eqToHom (congrArg (Canon.endsObject id) he) =
        (topData D.toData).vertexColour (Fintype.equivFin P p) := by
  have key : ∀ q, q = p → ∀ L, ∀ h : (D.halfEdges q).map (fun a => (D.colour a.1, a.2)) = L,
      ∃ he : (D.halfEdges p).map (fun a => (D.colour a.1, a.2)) = L,
        (D.vertexColour p ≫ toEnds _) ≫ eqToHom (congrArg (Canon.endsObject id) he) =
          (D.vertexColour q ≫ eqToHom (congrArg BordismPresentation.StringNet.lineObj h)) ≫
            toEnds L := by
    rintro q rfl L rfl
    exact ⟨rfl, by simp⟩
  exact key _ ((Fintype.equivFin P).symm_apply_apply p) _
    (by simp [topData, GraphData.ends, Function.comp_def])

variable {S : Type s} [TopologicalSpace S] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {δ : Type} [Fintype δ]
  {o : Canon.SurfaceOrientation S} {U : Set S} {c : δ → ℂ → S} {α : Type} {B B' : BoundaryValue S C}
  {V W : δ → BoundaryValue Circle C} {pos : Fin B.size ≃ α ⊕ Σ a, Fin (V a).size}
  {hpos : ∀ x : Σ a, Fin (V a).size, B.colour (pos.symm (.inr x)) = (V x.1).colour x.2}
  {pos' : Fin B'.size ≃ α ⊕ Σ a, Fin (W a).size} {G : ColouredGraph o U B}
  {F : ∀ a, ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue (V a) (W a))}

attribute [local instance] PivotalCategoryB.toOther

/-- **The nodes** in a graph with inserted annulus graphs. -/
theorem insertion_agreeOutside_node
    (hc : InjOn (fun x : δ × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus)) (a : δ) {P : CircleValue C}
    (hP : IsListed (V a) P)
    (hB : ∀ i, B.point (pos.symm (.inr ⟨a, i⟩)) = c a (annulusPoint ((V a).point i) 0))
    (hB' : ∀ b, B'.point b ∉ c a '' {z | ‖z‖ ∈ Ioo (3 / 2 : ℝ) (7 / 4)}) :
    (mapData (c a ∘ planeMap)
      (nodeDrawing false P.points (-1 / 4) (1 / 8) (1 / 2)).toData).AgreeOutside
        (closeData (collarInsertion c pos hpos pos' G F))
        (c a '' {z | ‖z‖ ∈ Ioo (3 / 2 : ℝ) (7 / 4)})ᶜ := by
  obtain ⟨l, hl⟩ := hP
  let T := (nodeDrawing false P.points (-1 / 4) (1 / 8) (1 / 2)).toData
  let m : Fin (V a).size × Bool ≃ Fin T.numEdges :=
    (l.prodCongr (Equiv.refl Bool)).trans (Fintype.equivFin (Fin P.points.length × Bool))
  let g : Fin (V a).size × Bool → Fin (collarInsertion c pos hpos pos' G F).numEdges := fun x =>
    cond x.2 (insertedArc c pos hpos pos' G F (.inl (G.leg (pos.symm (.inr ⟨a, x.1⟩)))))
      (insertedArc c pos hpos pos' G F (.inr ⟨a, (F a).leg
        ((annulusEnd (V a) (W a)).symm (.inl x.1))⟩))
  have hg : Function.Injective g := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> have h := (insertedArc c pos hpos pos' G F).injective h
    · have h := (annulusEnd (V a) (W a)).symm.injective
        (leg_injective _ (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2))
      exact congrArg (·, false) (Sum.inl_injective h)
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inl_ne_inr h).elim
    · have h := pos.symm.injective (leg_injective _ (Sum.inl_injective h))
      exact congrArg (·, true) (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  have hT : ∀ x t, planeMap (T.edge (m x) t) = annulusPoint ((V a).point x.1)
      (cond x.2 (1 / 2 - t / 8) (1 / 4 + t / 8)) := by
    rintro ⟨i, d⟩ t
    have h : T.edge (m (i, d)) t = FurtherTheorems.AnnularNets.proj ⟨P.points[l i].1,
        AffineMap.lineMap (cond d (1 / 2) (-1 / 4) : ℝ) (1 / 8) t⟩ := by
      simp [T, m, nodeDrawing]
    rw [h, (hl i).1]
    refine congrArg (annulusPoint _) (show (1 + AffineMap.lineMap _ _ t) / 3 = _ from ?_)
    cases d <;> simp [AffineMap.lineMap_apply] <;> ring
  have hI : Ioo (3 / 2 : ℝ) (7 / 4) ⊆ Ioc (3 / 2) 2 := fun r hr =>
    ⟨hr.1, hr.2.le.trans (by norm_num)⟩
  have hI' : Ioo (3 / 2 : ℝ) (7 / 4) ⊆ Icc 1 2 := fun r hr =>
    ⟨le_trans (by norm_num) hr.1.le, hr.2.le.trans (by norm_num)⟩
  have key : ∀ i, IsPartVertex (mapData (c a ∘ planeMap) T)
    (closeData (collarInsertion c pos hpos pos' G F)) (fun e => g (m.symm e))
      (fun _ => 1 / 2) (fun _ => 1 / 2)
      (Fintype.equivFin (Fin P.points.length ⊕ Fin P.points.length × Bool) (.inl (l i)))
      (Fin.castAdd _ (insertedPlace c pos hpos pos' G F (.inr ⟨a, i⟩))) := fun i =>
    { vertex_eq := by
        refine (Fin.append_left _ _ _).trans
          ((insertion_vertex_junction _).trans (congrArg (c a) ?_))
        have h : T.vertex (Fintype.equivFin (Fin P.points.length ⊕ Fin P.points.length × Bool)
            (.inl (l i))) = FurtherTheorems.AnnularNets.proj ⟨P.points[l i].1, 1 / 8⟩ := by
          simp [T, nodeDrawing]
        refine Eq.trans ?_ (congrArg planeMap h).symm
        rw [(hl i).1]
        exact congrArg (annulusPoint _) (show (3 / 8 : ℝ) = (1 + 1 / 8) / 3 by norm_num)
      halfEdges_eq := by
        refine (closeData_halfEdges_left _ _).trans ((insertion_halfEdges_junction _).trans ?_)
        simp [T, nodeDrawing, g, m]
      vertexColour_eq := by
        refine exists_eqToHom_trans (exists_eqToHom_trans (exists_eqToHom_symm
          (exists_toData_vertexColour (nodeDrawing false P.points (-1 / 4) (1 / 8) (1 / 2))
            (.inl (l i)))) ?_) (exists_eqToHom_trans (insertion_vertexColour_junction ⟨a, i⟩)
              (closeData_vertexColour_left (collarInsertion c pos hpos pos' G F) _))
        have h : ∀ X Y : C, X = Y → ∃ he : [(X, false), (Xᘁ, false)] = [(Y, false), (Yᘁ, false)],
            junctionColour X ≫ eqToHom (congrArg (Canon.endsObject id) he) = junctionColour Y := by
          rintro X _ rfl
          exact ⟨rfl, Category.comp_id _⟩
        obtain ⟨he, h⟩ := h _ _ (hl i).2.symm
        exact ⟨he, (congrArg (· ≫ eqToHom _)
          (turnOn_toEnds ((P.points[l i].2ᘁ : C), true))).trans h⟩
      time_eq := fun x hx => by
        simp only [T, nodeDrawing, Equiv.symm_apply_apply, Sum.elim_inl, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> norm_num }
  refine agreeOutside_of_parts (f := fun e => g (m.symm e)) (a := fun _ => 1 / 2)
    (b := fun _ => 1 / 2) (hg.comp m.symm.injective) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun e => ?_) (fun e t ht => ?_) (fun e' t ht h => ?_) (fun v hv => ?_)
    fun v' hv' => ?_
  · obtain ⟨⟨i, _ | _⟩, rfl⟩ := m.surjective e
    · rw [m.symm_apply_apply]
      refine (insertion_colour_outer _).trans (((F a).colour_leg _).trans
        ((annulusValue_colour _ _ _).trans
          (Eq.trans (congrArg (fun X : C => (Xᘁ : C)) (hl i).2) ?_)))
      simp [T, m, nodeDrawing]
    · rw [m.symm_apply_apply]
      refine (insertion_colour_inner _).trans ((G.colour_leg _).trans
        ((hpos ⟨a, i⟩).trans ((hl i).2.trans ?_)))
      simp [T, m, nodeDrawing]
  · obtain ⟨x, rfl⟩ := m.surjective e
    refine Eq.trans ?_ (congrArg (c a) (hT x t)).symm
    obtain ⟨i, _ | _⟩ := x
    · rw [m.symm_apply_apply]
      exact insertion_edge_outerLeg_end a i ht.1
    · rw [m.symm_apply_apply]
      exact insertion_edge_leg_end hc a (hB i) ht.1
  · obtain ⟨e | ⟨a', e⟩, rfl⟩ := (insertedArc c pos hpos pos' G F).surjective e'
    · rcases insertion_edge_inner_mem (c := c) (pos := pos) (hpos := hpos) (pos' := pos') (G := G)
        (F := F) e (Ioo_subset_Icc_self ht) with ⟨y, he⟩ | ⟨⟨a', i⟩, rfl, h2, he⟩
      · exact (collarShrink_notMem hc hI a y (mem_of_eq_of_mem he h)).elim
      · have hn := norm_annulusPoint ((V a').point i) (show 5 / 8 - t / 4 ≤ 2 by linarith)
        obtain ⟨rfl, -⟩ := radius_mem_of_mem hc hI' (a := a)
          (hn ▸ ⟨by linarith, by linarith [ht.2]⟩) (mem_of_eq_of_mem he.symm h)
        exact ⟨m (i, true), congrArg g (m.symm_apply_apply _), h2.le, by linarith [ht.2]⟩
    · rcases insertion_edge_outer_mem (c := c) (pos := pos) (hpos := hpos) (pos' := pos') (G := G)
        (F := F) a' e (Ioo_subset_Icc_self ht) with ⟨z, hz, he⟩ | ⟨i, rfl, h2, he⟩
      · exact ((radius_mem_of_mem hc hI' (a := a) ⟨le_trans (by norm_num) hz.1, hz.2⟩
          (mem_of_eq_of_mem he.symm h)).2.2.not_ge hz.1).elim
      · have hn := norm_annulusPoint ((V a').point i) (show 1 / 8 + t / 4 ≤ 2 by linarith [ht.2])
        obtain ⟨rfl, -⟩ := radius_mem_of_mem hc hI' (a := a)
          (hn ▸ ⟨by linarith [ht.2], by linarith⟩) (mem_of_eq_of_mem he.symm h)
        exact ⟨m (i, false), congrArg g (m.symm_apply_apply _), h2.le, by linarith [ht.2]⟩
  · obtain ⟨i | e, rfl⟩ := (Fintype.equivFin _).surjective v
    · obtain ⟨i, rfl⟩ := l.surjective i
      exact ⟨_, key i⟩
    · have h : T.vertex (Fintype.equivFin (Fin P.points.length ⊕ Fin P.points.length × Bool)
          (.inr e)) = FurtherTheorems.AnnularNets.proj
            ⟨P.points[e.1].1, cond e.2 (1 / 2) (-1 / 4)⟩ := by
        simp [T, nodeDrawing]
      have hn : ‖planeMap (T.vertex (Fintype.equivFin (Fin P.points.length ⊕
          Fin P.points.length × Bool) (.inr e)))‖ = cond e.2 (3 / 2) (7 / 4) := by
        rw [h]
        refine (norm_annulusPoint _
          (show (1 + cond e.2 (1 / 2) (-1 / 4)) / 3 ≤ (2 : ℝ) from ?_)).trans
          (show 2 - (1 + cond e.2 (1 / 2) (-1 / 4)) / 3 = (_ : ℝ) from ?_) <;>
          cases e.2 <;> norm_num
      have := (radius_mem_of_mem hc hI' (a := a) (a' := a)
        (hn ▸ by cases e.2 <;> norm_num) hv).2
      rw [hn] at this
      obtain ⟨e, _ | _⟩ := e
      · exact (this.2.ne rfl).elim
      · exact (this.1.ne rfl).elim
  · induction v' using Fin.addCases with
    | left v' =>
      have hv' : (collarInsertion c pos hpos pos' G F).vertex v' ∈
          c a '' {z | ‖z‖ ∈ Ioo (3 / 2 : ℝ) (7 / 4)} :=
        mem_of_eq_of_mem (Fin.append_left _ B'.point v').symm hv'
      obtain ⟨(v | v) | ⟨a', i⟩, rfl⟩ := (insertedPlace c pos hpos pos' G F).surjective v'
      · exact (collarShrink_notMem hc hI a _
          (mem_of_eq_of_mem (insertion_vertex_inner v).symm hv')).elim
      · have hn := norm_insertion_vertex_outer (F := F) v
        exact ((radius_mem_of_mem hc hI' (a := a) ⟨le_trans (by norm_num) hn.1.le, hn.2.le⟩
          (mem_of_eq_of_mem (insertion_vertex_outer v).symm hv')).2.2.not_gt hn.1).elim
      · have hn := norm_annulusPoint ((V a').point i) (show (3 / 8 : ℝ) ≤ 2 by norm_num)
        obtain ⟨rfl, -⟩ := radius_mem_of_mem hc hI' (a := a) (a' := a') (hn ▸ by norm_num)
          (mem_of_eq_of_mem (insertion_vertex_junction ⟨a', i⟩).symm hv')
        exact ⟨_, key i⟩
    | right b => exact (hB' b (mem_of_eq_of_mem (Fin.append_right _ B'.point b).symm hv')).elim

end Links5.StringNet

end
