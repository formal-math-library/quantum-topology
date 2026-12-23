import Canon.Lemmas.Published5.StringNet.Near
import Canon.Published5.StringNet.Stack

/-!
# A stack of graphs near a point

Above the middle height a stack is the first graph squeezed upwards, below it the second one
squeezed downwards. At the middle height it has only points of the legs that are joined, and no
vertex.

## Main results

* `Published5.StringNet.stackGraph_near_upper`, `stackGraph_near_lower`: the two halves.
* `Published5.StringNet.stackGraph_vertex_ne`: no vertices at the middle height.
* `Published5.StringNet.exists_of_mem_stackGraph`: the points at the middle height.
* `Published5.StringNet.stackGraph_agreeOutside_vertical`: the strands around the middle height.
-/

open CategoryTheory MonoidalCategory Set OrderDual
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C} (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X)

/-- The loose ends below of the upper graph. -/
theorem mem_upperGraph {p : ℝ × C} (hp : p ∈ W.points) :
    proj ⟨p.1, 1 / 2⟩ ∈ (upperGraph G₁).support := by
  obtain ⟨e, -, -, he⟩ := exists_bottom G₁ hp
  rw [upperGraph, support_mapData]
  refine ⟨_, edge_mem_support G₁.toGraphData e ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [he]
  exact Prod.ext rfl (show max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2 by norm_num)

/-- The loose ends above of the lower graph. -/
theorem mem_lowerGraph {p : ℝ × C} (hp : p ∈ V.points) :
    proj ⟨p.1, 1 / 2⟩ ∈ (lowerGraph G₁).support := by
  obtain ⟨e, -, -, he⟩ := exists_top G₁ hp
  rw [lowerGraph, support_mapData]
  refine ⟨_, edge_mem_support G₁.toGraphData e ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [he]
  exact Prod.ext rfl (show min (2 : ℝ) (2 / 4) = 1 / 2 by norm_num)

/-- **The upper half of a stack** is the first graph. -/
theorem stackGraph_near_upper {x : Cylinder} (hx : 1 / 2 < x.2) :
    AgreeNear x (stackGraph G₁ G₂).toGraphData (upperGraph G₁).toGraphData :=
  .of_agreeOutside (isClosed_support (lowerGraph G₂)) (meetAtLegs G₁ G₂).join_agreeOutside_left
    fun h => (height_of_mem_lowerGraph G₂ h).1.not_gt hx

/-- **The lower half of a stack** is the second graph. -/
theorem stackGraph_near_lower {x : Cylinder} (hx : x.2 < 1 / 2) :
    AgreeNear x (stackGraph G₁ G₂).toGraphData (lowerGraph G₂).toGraphData :=
  .of_agreeOutside (isClosed_support (upperGraph G₁)) (meetAtLegs G₁ G₂).join_agreeOutside_right
    fun h => (height_of_mem_upperGraph G₁ h).1.not_gt hx

/-- At the middle height a stack has only points of the legs that are joined. -/
theorem exists_of_mem_stackGraph {x : Cylinder} (hx : x ∈ (stackGraph G₁ G₂).support)
    (h : x.2 = 1 / 2) : ∃ p ∈ W.points, x = proj ⟨p.1, 1 / 2⟩ :=
  ((meetAtLegs G₁ G₂).support_join_subset hx).elim (fun hx => (height_of_mem_upperGraph G₁ hx).2 h)
    fun hx => (height_of_mem_lowerGraph G₂ hx).2 h

/-- A stack has no vertex at the middle height. -/
theorem stackGraph_vertex_ne (v : Fin (stackGraph G₁ G₂).numVertices) :
    ((stackGraph G₁ G₂).vertex v).2 ≠ 1 / 2 := fun h => by
  obtain ⟨p, hp, e⟩ := exists_of_mem_stackGraph G₁ G₂ (.inl ⟨v, rfl⟩) h
  exact (meetAtLegs G₁ G₂).vertex_join_notMem v (e ▸ mem_upperGraph G₁ hp)
    (e ▸ mem_lowerGraph G₂ hp)

/-- Off the annulus a graph consists of the legs. -/
theorem near_annulusLegs {x : Cylinder} (hx : x.2 ∉ Ioo (0 : ℝ) 1) :
    AgreeNear x G₁.toGraphData (strands (annulusLegs V W)) := by
  obtain ⟨K, hK, hc, ha⟩ := G₁.agree
  exact .of_agreeOutside hc.isClosed ha fun h => hx (hK h)

/-- **Around the middle height a stack consists of vertical strands**, in which the legs are
joined. -/
theorem stackGraph_agreeOutside_vertical : (stackGraph G₁ G₂).AgreeOutside
    (strands (W.points.map (vertical 2 (-1)))) {x | x.2 ∉ Ioo (1 / 4 : ℝ) (3 / 4)} := by
  obtain ⟨R, hR⟩ := exists_verticalGraph W
  have h2 : (-1 : ℝ) < 2 := by norm_num
  have hR' : R.toGraphData = strands (W.points.map (fallingStrand (straightFall h2))) :=
    hR.trans (congrArg strands (List.map_congr_left fun x _ =>
      (fallingStrand_straightFall _ x).symm))
  rw [← hR]
  refine agreeOutside_of_finite (stackGraph G₁ G₂).toColouredGraph R
    (F := (fun p : ℝ × C => proj ⟨p.1, 1 / 2⟩) '' {p | p ∈ W.points})
    ((List.finite_toSet _).image _) (disjoint_left.2 ?_) (disjoint_left.2 ?_)
    (agreeOutside_of_local _ _ fun x hx => ?_)
  · rintro _ ⟨p, -, rfl⟩ ⟨v, hv⟩
    exact stackGraph_vertex_ne G₁ G₂ v (congrArg Prod.snd hv)
  · rintro _ ⟨p, -, rfl⟩ ⟨v, hv⟩
    obtain ⟨w, hw, -⟩ := (hR ▸ (agreeOutside_self R ∅).1 :
      R.OccursOutside (strands (W.points.map (vertical 2 (-1)))) ∅).2 v (notMem_empty _)
    obtain ⟨i, b, rfl⟩ := exists_strandEnd _ w
    rw [vertex_strandEnd, hv] at hw
    obtain ⟨q, -, hq⟩ := List.mem_map.1 (List.getElem_mem i.2)
    have h : ((vertical 2 (-1) q).1 (cond b 0 1)).2 = 1 / 2 :=
      congrArg Prod.snd ((congrFun (congrArg Prod.fst hq) _).trans hw)
    have h := (lineMap_im _ _ _).symm.trans h
    cases b <;> norm_num at h
  obtain ⟨h1, h3⟩ := not_not.1 fun h => hx (.inl h)
  have k1 : squeezeDown 2 = 1 / 2 := by rw [squeezeDown_apply]; norm_num
  have k2 : squeezeDown (3 / 4) = 3 / 16 := by rw [squeezeDown_apply]; norm_num
  have k3 : squeezeDown (1 / 4) = 1 / 16 := by rw [squeezeDown_apply]; norm_num
  have k4 : squeezeUp (3 / 4) = 15 / 16 := by rw [squeezeUp_apply]; norm_num
  have k5 : squeezeUp (1 / 4) = 13 / 16 := by rw [squeezeUp_apply]; norm_num
  have k6 : squeezeUp (-1) = 1 / 2 := by rw [squeezeUp_apply]; norm_num
  rcases lt_trichotomy x.2 (1 / 2) with h | h | h
  · have e : heightMap squeezeDown (x.1, 4 * x.2) = x :=
      Prod.ext rfl ((min_eq_right (by linarith)).trans (by ring))
    have n := (near_annulusLegs G₂ (x := (x.1, 4 * x.2)) fun h => by linarith [h.2]).image
      (heightMap squeezeDown).isOpenMap (heightMap squeezeDown).injective
    rw [e, mapData_annulusLegs] at n
    refine (stackGraph_near_lower G₁ G₂ h).trans (n.trans (AgreeNear.trans (.of_agreeOutside
      (isClosed_le continuous_snd continuous_const) (fallingStrand_agreeOutside_top (m := 1 / 4)
        (η' := straightFall (show (-1 : ℝ) < 1 / 2 by norm_num)) ?_ ?_ ?_ ?_) h1.not_ge) ?_))
    rotate_right
    · rw [hR']
      refine .of_agreeOutside (isClosed_le continuous_const continuous_snd)
        (fallingStrand_agreeOutside_bottom (P := []) (η := straightFall one_lt_two)
          (m := 1 / 2) ?_ ?_ ?_ ?_) h.not_ge
      all_goals norm_num [straightFall_zero, straightFall_one]
    all_goals simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one,
      OrderIso.dual_apply, ofDual_toDual, k1, k2, k3]
    all_goals norm_num
  · refine agreeNear_of_notMem _ _ (fun hm => ?_) fun hm => ?_
    · obtain ⟨p, hp, rfl⟩ := exists_of_mem_stackGraph G₁ G₂ hm h
      exact hx (.inr ⟨p, hp, rfl⟩)
    · rw [hR] at hm
      obtain ⟨q, hq, t, -, rfl⟩ := exists_of_mem_support_strands hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      refine hx (.inr ⟨p, hp, Prod.ext ?_ h.symm⟩)
      refine congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) ((lineMap_re _ _ _).trans ?_).symm
      simp
  · have e : heightMap squeezeUp (x.1, 4 * x.2 - 3) = x :=
      Prod.ext rfl ((max_eq_right (by linarith)).trans (by ring))
    have n := (near_annulusLegs G₁ (x := (x.1, 4 * x.2 - 3)) fun h => by linarith [h.1]).image
      (heightMap squeezeUp).isOpenMap (heightMap squeezeUp).injective
    rw [e, mapData_annulusLegs] at n
    refine (stackGraph_near_upper G₁ G₂ h).trans (n.trans (AgreeNear.trans (.of_agreeOutside
      (isClosed_le continuous_const continuous_snd) (fallingStrand_agreeOutside_bottom (m := 3 / 4)
        (ζ' := straightFall (show (1 / 2 : ℝ) < 2 by norm_num)) ?_ ?_ ?_ ?_) h3.not_ge) ?_))
    rotate_right
    · rw [hR', ← List.append_nil
        (W.points.map (fallingStrand (straightFall (show (1 / 2 : ℝ) < 2 by norm_num))))]
      refine .of_agreeOutside (isClosed_le continuous_snd continuous_const)
        (fallingStrand_agreeOutside_top (Q := [])
          (ζ := straightFall (show (0 : ℝ) < 1 / 2 by norm_num))
          (m := 1 / 2) ?_ ?_ ?_ ?_) h.not_ge
      all_goals norm_num [straightFall_zero, straightFall_one]
    all_goals simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one,
      OrderIso.dual_apply, ofDual_toDual, k4, k5, k6]
    all_goals norm_num

end Published5.StringNet
