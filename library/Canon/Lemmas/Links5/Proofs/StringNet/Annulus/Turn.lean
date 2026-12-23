/-
The upper legs of graphs on the annulus turned inwards.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Join
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Node
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OutLegs

/-!
# Outward legs turned inwards

The legs that run out of the annulus across the upper circle are joined, at vertices coloured by
coevaluations, to legs that run into it.

## Main definitions

* `Links5.StringNet.turnedGraph`: the graph with its upper legs turned.

## Main results

* `Links5.StringNet.turnedGraph_near_upper`, `Links5.StringNet.turnedGraph_near_lower`: its two
  halves.
* `Links5.StringNet.sum_turnedGraph`: null combinations.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet hiding strands
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CircleValue C}

/-- Vertical strands that turn legs: the legs at the points of `V` come from above, and meet at
vertices those that come from below. -/
def turnGraph (V : CircleValue C) : ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (nodeDrawing false V.points (1 / 2) (3 / 4) 2).toData
    (exists_nodeGraph false V (by norm_num) (by norm_num))

omit [PivotalCategoryB C] in
/-- A graph with outward legs squeezed, with the loose ends above, into the lower half. -/
def lowerOut (G : OutGraph V W) : ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (mapData (heightMap squeezeDown) G.toGraphData)
    ⟨mapGraph isSurfaceAut_squeezeDown (mapsTo_univ _ _) G.toColouredGraph, rfl⟩

omit [PivotalCategoryB C] in
/-- The lower graph lies below the middle height and meets it in the loose ends above. -/
theorem height_of_mem_lowerOut (G : OutGraph V W) {x : Cylinder} (hx : x ∈ (lowerOut G).support) :
    x.2 ≤ 1 / 2 ∧ (x.2 = 1 / 2 → ∃ p ∈ V.points, x = proj ⟨p.1, 1 / 2⟩) := by
  rw [lowerOut, support_mapData] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨⟨-, h0⟩, -, h1⟩ := height_of_mem_out G hx
  have e : squeezeDown 2 = 1 / 2 := by
    rw [squeezeDown_apply]
    norm_num
  change squeezeDown x.2 ≤ 1 / 2 ∧ (squeezeDown x.2 = 1 / 2 → _)
  rw [← e, squeezeDown.le_iff_le, squeezeDown.injective.eq_iff]
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h1 h
  exact ⟨p, hp, Prod.ext rfl rfl⟩

/-- The strands that turn legs lie above the middle height, at the points of `V`. -/
theorem exists_of_mem_turnGraph {x : Cylinder} (hx : x ∈ (turnGraph V).support) :
    ∃ p ∈ V.points, ∃ y : ℝ, 1 / 2 ≤ y ∧ x = proj ⟨p.1, y⟩ := by
  have h : ∀ b : Bool, (1 / 2 : ℝ) ≤ cond b 2 (1 / 2) := fun b => by cases b <;> norm_num
  obtain ⟨i, hi⟩ | hx := hx
  · change (nodeDrawing false V.points (1 / 2) (3 / 4) 2).vertex ((Fintype.equivFin _).symm i) = _
      at hi
    generalize (Fintype.equivFin _).symm i = j at hi
    obtain j | j := j
    · exact ⟨_, V.points.getElem_mem j.2, _, by norm_num, hi.symm⟩
    · exact ⟨_, V.points.getElem_mem j.1.2, _, h j.2, hi.symm⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, V.points.getElem_mem _, _, (convex_Ici (1 / 2 : ℝ)).lineMap_mem (h _)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) ht, rfl⟩

/-- The strands that turn legs lie above the middle height. -/
theorem height_of_mem_turnGraph {x : Cylinder} (hx : x ∈ (turnGraph V).support) : 1 / 2 ≤ x.2 := by
  obtain ⟨-, -, y, hy, rfl⟩ := exists_of_mem_turnGraph hx
  exact hy

/-- The loose ends below of the strands that turn legs. -/
theorem exists_bottom_turnGraph {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, (turnGraph V).colour e = (p.2ᘁ : C) ∧
      (turnGraph V).halfEdges ((turnGraph V).source e) = [(e, true)] ∧
        (turnGraph V).edge e 0 = proj ⟨p.1, 1 / 2⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  refine ⟨Fintype.equivFin (Fin V.points.length × Bool) (⟨i, hi⟩, false), ?_, ?_, ?_⟩
  · change (nodeDrawing false V.points (1 / 2) (3 / 4) 2).colour ((Fintype.equivFin _).symm _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change ((nodeDrawing false V.points (1 / 2) (3 / 4) 2).halfEdges ((Fintype.equivFin _).symm
      (Fintype.equivFin _ ((nodeDrawing false V.points (1 / 2) (3 / 4) 2).source
        ((Fintype.equivFin _).symm _))))).map _ = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  · change (nodeDrawing false V.points (1 / 2) (3 / 4) 2).edge ((Fintype.equivFin _).symm _) 0 = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun y : ℝ => proj ⟨V.points[i].1, y⟩) (AffineMap.lineMap_apply_zero _ _)

/-- The legs are turned at the middle height. -/
theorem meetAtLegs_turn (G : OutGraph V W) : MeetAtLegs (lowerOut G) (turnGraph V) := by
  intro x h₁ h₂
  obtain ⟨hx, h₁'⟩ := height_of_mem_lowerOut G h₁
  obtain ⟨p, hp, rfl⟩ := h₁' (le_antisymm hx (height_of_mem_turnGraph h₂))
  obtain ⟨e₁, c₁, a₁, b₁⟩ := exists_top_out G hp
  obtain ⟨e₂, c₂, a₂, b₂⟩ := exists_bottom_turnGraph hp
  refine ⟨e₁, e₂, (congrArg (heightMap squeezeDown) b₁).trans (Prod.ext rfl ?_), b₂, a₁, a₂,
    c₁.trans c₂.symm⟩
  change min (2 : ℝ) (2 / 4) = 1 / 2
  norm_num

omit [PivotalCategoryB C] in
/-- Near the lower circle the lower graph consists of the legs. -/
theorem lowerOut_agreeOutside (G : OutGraph V W) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    (lowerOut G).AgreeOutside (Published5.StringNet.strands (annulusLegs V W)) {x | ε ≤ x.2} := by
  obtain ⟨ε, h0, h1, ha⟩ := exists_agreeOutside_out G
  refine ⟨ε / 4, by linarith, by linarith, AgreeOutside.trans (agreeOutside_mono ?_
    (AgreeOutside.mapData (φ := heightMap squeezeDown) ha)) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx := hx.1
    change ε / 4 ≤ min x.2 (x.2 / 4)
    exact le_min (by linarith) (by linarith)
  · have h2 : squeezeDown 2 = 1 / 2 := by rw [squeezeDown_apply]; norm_num
    have h3 : squeezeDown (3 / 4) = 3 / 16 := by rw [squeezeDown_apply]; norm_num
    have h4 : squeezeDown (1 / 4) = 1 / 16 := by rw [squeezeDown_apply]; norm_num
    have h5 : squeezeDown (-1) = -1 := by rw [squeezeDown_apply]; norm_num
    rw [outLegs_eq]
    refine AgreeOutside.trans (mapData_pillars squeezeDown (by norm_num) (by norm_num) _) ?_
    rw [h2, h3, h4, h5]
    exact pillars_below (by norm_num) (.inr ⟨rfl, by linarith, by linarith⟩) (by linarith)
      (by linarith) (by linarith) (by linarith)

/-- Near the upper circle the strands that turn legs are the inward legs. -/
theorem turnGraph_agreeOutside : (turnGraph V).AgreeOutside
    (Published5.StringNet.strands (annulusLegs V W)) {x | x.2 ≤ 3 / 4} := by
  refine AgreeOutside.trans (nodeDrawing_agree_upper false V.points (by norm_num) (by norm_num)) ?_
  have key := pillars_above (P := V.points) (Q := []) (Q' := W.points) (a := 2) (b := 3 / 4)
    (c := 1 / 4) (d := 1 / 4) (a' := 2) (b' := 3 / 4) (c' := 1 / 4) (d' := -1) (m := 3 / 4)
    (by norm_num) (.inl ⟨rfl, le_rfl, le_rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [pillars, List.map_nil, List.append_nil] at key
  exact key

/-- **The legs of the turned graph.** -/
theorem turn_agree (G : OutGraph V W) : ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
    (meetAtLegs_turn G).join.AgreeOutside (Published5.StringNet.strands (annulusLegs V W)) K := by
  obtain ⟨ε, h1, h1', a₁⟩ := lowerOut_agreeOutside G
  refine ⟨{x | ε ≤ x.2} ∩ {x | x.2 ≤ 3 / 4}, fun x hx => ⟨h1.trans_le hx.1,
    lt_of_le_of_lt hx.2 (by norm_num)⟩, ?_, join_agreeOutside_strands _ (fun p hp => ?_)
      (isClosed_le continuous_const continuous_snd) (isClosed_le continuous_snd continuous_const)
        (disjoint_left.2 fun x hx hx' => ?_) (fun x hx => ?_) (fun x hx => ?_) a₁
          turnGraph_agreeOutside⟩
  · exact (isCompact_annulus ε (3 / 4)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)) fun x hx => hx
  · exact continuous_of_mem_annulusLegs hp
  · have hx : x.2 < ε := not_le.1 hx
    have hx' : 3 / 4 < x.2 := not_le.1 hx'
    linarith
  · exact (height_of_mem_turnGraph hx).trans' (by linarith)
  · exact (height_of_mem_lowerOut G hx).1.trans (by norm_num)

/-- The legs at `V` turned: the graph with its outward legs at `V` joined to inward legs. -/
def turnedGraph (G : OutGraph V W) : AnnulusGraph V W where
  toColouredGraph := (meetAtLegs_turn G).join
  agree := turn_agree G

section Near

variable (G : OutGraph V W) {x : Cylinder}

/-- **The lower half of a turned graph** is the graph. -/
theorem turnedGraph_near_lower (hx : x.2 < 1 / 2) :
    AgreeNear x (turnedGraph G).toGraphData (lowerOut G).toGraphData :=
  .of_agreeOutside (isClosed_support (turnGraph V)) (meetAtLegs_turn G).join_agreeOutside_left
    fun h => (height_of_mem_turnGraph h).not_gt hx

/-- **The upper half of a turned graph** consists of the strands that turn legs. -/
theorem turnedGraph_near_upper (hx : 1 / 2 < x.2) :
    AgreeNear x (turnedGraph G).toGraphData (turnGraph V).toGraphData :=
  .of_agreeOutside (isClosed_support (lowerOut G)) (meetAtLegs_turn G).join_agreeOutside_right
    fun h => (height_of_mem_lowerOut G h).1.not_gt hx

/-- At the middle height a turned graph has only points of the legs that are turned. -/
theorem exists_of_mem_turnedGraph (hx : x ∈ (turnedGraph G).support) (h : x.2 = 1 / 2) :
    ∃ p ∈ V.points, x = proj ⟨p.1, 1 / 2⟩ :=
  ((meetAtLegs_turn G).support_join_subset hx).elim (fun hx => (height_of_mem_lowerOut G hx).2 h)
    fun hx => by
      obtain ⟨p, hp, y, -, rfl⟩ := exists_of_mem_turnGraph hx
      exact ⟨p, hp, h ▸ rfl⟩

/-- A turned graph has no vertex at the middle height. -/
theorem turnedGraph_vertex_ne (v : Fin (turnedGraph G).numVertices) :
    ((turnedGraph G).vertex v).2 ≠ 1 / 2 := fun h => by
  obtain ⟨p, hp, e⟩ := exists_of_mem_turnedGraph G (.inl ⟨v, rfl⟩) h
  obtain ⟨e₁, -, -, h₁⟩ := exists_top_out G hp
  obtain ⟨e₂, -, -, h₂⟩ := exists_bottom_turnGraph hp
  refine (meetAtLegs_turn G).vertex_join_notMem v (e ▸ ?_)
    (e ▸ h₂ ▸ edge_mem_support (turnGraph V).toGraphData e₂ ⟨le_rfl, zero_le_one⟩)
  rw [lowerOut, support_mapData]
  refine ⟨_, edge_mem_support G.toGraphData e₁ ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [h₁]
  exact Prod.ext rfl (show min (2 : ℝ) (2 / 4) = 1 / 2 by norm_num)

end Near

variable (k : Type w) [Field k] [Linear k C] {n : ℕ} {x : Fin n → k} {M : List (Leg C)}
  {h : ℂ → Cylinder} {y : Fin n → (𝟙_ C ⟶ legsObj M)}

/-- A null combination with its upper legs turned. -/
theorem sum_turnedGraph {G : Fin n → OutGraph V W}
    (hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • SpaceWithLegs.mk k (turnedGraph (G i)) = 0 := by
  have hd' := isSurfaceAut_squeezeDown.disc hd
  have hI := image_squeezeDown
  refine sum_join_left k (fun i => meetAtLegs_turn (G i)) (fun i => rfl) (hd'.mono fun z hz =>
    ⟨(hI hz).1, (hI hz).2.trans (by norm_num)⟩) (disjoint_left.2 fun z hz hz' =>
      absurd (height_of_mem_turnGraph hz')
        (not_le.2 ((hI (hd'.mapsTo.image_subset hz)).2.trans (by norm_num))))
    (fun i => HasValue.mapData (heightMap squeezeDown).injective (hy i)) (fun i j => ?_) h0
  rw [image_comp]
  exact AgreeOutside.mapData (ha i j)

end Links5.StringNet

end
