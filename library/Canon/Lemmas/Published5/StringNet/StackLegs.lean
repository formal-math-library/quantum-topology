import Canon.Lemmas.FurtherTheorems.AnnularNets.StackExists
import Canon.Lemmas.Published5.StringNet.AnnulusLegs
import Canon.Lemmas.Published5.StringNet.JoinLegs
import Canon.Lemmas.Published5.StringNet.Squeeze

/-!
# The legs of a stack of two graphs on the annulus

The first of two graphs on the annulus is squeezed into the upper half, the second one into the
lower half. The lower legs of the first then end at the middle height where the upper legs of the
second start, and the graph with these legs joined has the legs of a graph on the annulus.

## Main definitions

* `Published5.StringNet.upperGraph`, `lowerGraph`: the squeezed graphs.

## Main results

* `Published5.StringNet.meetAtLegs`: the squeezed graphs meet in ends of legs.
* `Published5.StringNet.join_agree`: the legs of the joined graph.
-/

open CategoryTheory MonoidalCategory Set OrderDual
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : CircleValue C}

/-- A graph on the annulus squeezed, with the loose ends below, into the upper half. -/
noncomputable def upperGraph (G : AnnulusGraph V W) :
    ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (mapData (heightMap squeezeUp) G.toGraphData)
    ⟨mapGraph isSurfaceAut_squeezeUp (mapsTo_univ _ _) G.toColouredGraph, rfl⟩

/-- A graph on the annulus squeezed, with the loose ends above, into the lower half. -/
noncomputable def lowerGraph (G : AnnulusGraph V W) :
    ColouredGraph C orientation (univ : Set Cylinder) :=
  graphOf (mapData (heightMap squeezeDown) G.toGraphData)
    ⟨mapGraph isSurfaceAut_squeezeDown (mapsTo_univ _ _) G.toColouredGraph, rfl⟩

/-- The upper graph lies above the middle height and meets it in the loose ends below. -/
theorem height_of_mem_upperGraph (G : AnnulusGraph V W) {x : Cylinder}
    (hx : x ∈ (upperGraph G).support) :
    1 / 2 ≤ x.2 ∧ (x.2 = 1 / 2 → ∃ p ∈ W.points, x = proj ⟨p.1, 1 / 2⟩) := by
  rw [upperGraph, support_mapData] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨⟨h0, -⟩, h1, -⟩ := height_of_mem_support G hx
  have e : squeezeUp (-1) = 1 / 2 := by
    rw [squeezeUp_apply]
    norm_num
  change 1 / 2 ≤ squeezeUp x.2 ∧ (squeezeUp x.2 = 1 / 2 → _)
  rw [← e, squeezeUp.le_iff_le, squeezeUp.injective.eq_iff]
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h1 h
  exact ⟨p, hp, Prod.ext rfl rfl⟩

/-- The lower graph lies below the middle height and meets it in the loose ends above. -/
theorem height_of_mem_lowerGraph (G : AnnulusGraph V W) {x : Cylinder}
    (hx : x ∈ (lowerGraph G).support) :
    x.2 ≤ 1 / 2 ∧ (x.2 = 1 / 2 → ∃ p ∈ V.points, x = proj ⟨p.1, 1 / 2⟩) := by
  rw [lowerGraph, support_mapData] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨⟨-, h0⟩, -, h1⟩ := height_of_mem_support G hx
  have e : squeezeDown 2 = 1 / 2 := by
    rw [squeezeDown_apply]
    norm_num
  change squeezeDown x.2 ≤ 1 / 2 ∧ (squeezeDown x.2 = 1 / 2 → _)
  rw [← e, squeezeDown.le_iff_le, squeezeDown.injective.eq_iff]
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨p, hp, rfl⟩ := h1 h
  exact ⟨p, hp, Prod.ext rfl rfl⟩

/-- **The squeezed graphs meet in ends of legs.** -/
theorem meetAtLegs (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    MeetAtLegs (upperGraph G₁) (lowerGraph G₂) := by
  intro x h₁ h₂
  obtain ⟨hx, h₁'⟩ := height_of_mem_upperGraph G₁ h₁
  obtain ⟨p, hp, rfl⟩ := h₁' (le_antisymm (height_of_mem_lowerGraph G₂ h₂).1 hx)
  obtain ⟨e₁, c₁, a₁, b₁⟩ := exists_bottom G₁ hp
  obtain ⟨e₂, c₂, a₂, b₂⟩ := exists_top G₂ hp
  refine ⟨e₁, e₂, (congrArg (heightMap squeezeUp) b₁).trans (Prod.ext rfl ?_),
    (congrArg (heightMap squeezeDown) b₂).trans (Prod.ext rfl ?_), a₁, a₂, c₁.trans c₂.symm⟩
  · change max (-1 : ℝ) ((-1 + 3) / 4) = 1 / 2
    norm_num
  · change min (2 : ℝ) (2 / 4) = 1 / 2
    norm_num

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a graph on the annulus as strands that fall straight. -/
theorem annulusLegs_eq (V W : CircleValue C) : annulusLegs V W =
    V.points.map (fallingStrand (straightFall (show (3 / 4 : ℝ) < 2 by norm_num))) ++
      W.points.map (fallingStrand (straightFall (show (-1 : ℝ) < 1 / 4 by norm_num))) := by
  rw [annulusLegs]
  congr 1 <;> refine List.map_congr_left fun x _ => (fallingStrand_straightFall _ x).symm

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem continuous_of_mem_annulusLegs {p : (ℝ → Cylinder) × C} (hp : p ∈ annulusLegs V W) :
    Continuous p.1 := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 h <;>
    exact continuous_proj.comp AffineMap.lineMap_continuous

/-- The legs of a graph on the annulus after a change of the height. -/
theorem mapData_annulusLegs (f : ℝ ≃o ℝ) (V W : CircleValue C) :
    mapData (heightMap f) (strands (annulusLegs V W)) = strands
      (V.points.map
          (fallingStrand ((straightFall (show (3 / 4 : ℝ) < 2 by norm_num)).trans f.dual)) ++
        W.points.map
          (fallingStrand ((straightFall (show (-1 : ℝ) < 1 / 4 by norm_num)).trans f.dual))) := by
  rw [mapData_strands, annulusLegs_eq, List.map_append, List.map_map, List.map_map]
  rfl

/-- Near the upper circle the legs squeezed upwards are the legs. -/
theorem legs_squeezeUp : (mapData (heightMap squeezeUp) (strands (annulusLegs V W))).AgreeOutside
    (strands (annulusLegs V X)) {x | x.2 ≤ 15 / 16} := by
  have h2 : squeezeUp 2 = 2 := by rw [squeezeUp_apply]; norm_num
  have h3 : squeezeUp (3 / 4) = 15 / 16 := by rw [squeezeUp_apply]; norm_num
  have h1 : squeezeUp (1 / 4) = 13 / 16 := by rw [squeezeUp_apply]; norm_num
  rw [mapData_annulusLegs, annulusLegs_eq]
  constructor <;> refine fallingStrand_occursOutside_top ?_ ?_ ?_ ?_ <;>
    simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
      ofDual_toDual, h1, h2, h3] <;> norm_num

/-- Near the lower circle the legs squeezed downwards are the legs. -/
theorem legs_squeezeDown :
    (mapData (heightMap squeezeDown) (strands (annulusLegs W X))).AgreeOutside
      (strands (annulusLegs V X)) {x | 1 / 16 ≤ x.2} := by
  have h1 : squeezeDown (-1) = -1 := by rw [squeezeDown_apply]; norm_num
  have h2 : squeezeDown (1 / 4) = 1 / 16 := by rw [squeezeDown_apply]; norm_num
  have h3 : squeezeDown (3 / 4) = 3 / 16 := by rw [squeezeDown_apply]; norm_num
  rw [mapData_annulusLegs, annulusLegs_eq]
  constructor <;> refine fallingStrand_occursOutside_bottom ?_ ?_ ?_ ?_ <;>
    simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
      ofDual_toDual, h1, h2, h3] <;> norm_num

/-- Near the upper circle the upper graph consists of the legs. -/
theorem upperGraph_agreeOutside (G : AnnulusGraph V W) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    (upperGraph G).AgreeOutside (strands (annulusLegs V X)) {x | x.2 ≤ 1 - ε} := by
  obtain ⟨ε, h0, h1, ha⟩ := exists_agreeOutside G
  refine ⟨ε / 4, by linarith, by linarith, AgreeOutside.trans (agreeOutside_mono ?_
    (AgreeOutside.mapData (φ := heightMap squeezeUp) ha)) (agreeOutside_mono (fun x hx => ?_)
      legs_squeezeUp)⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx := hx.2
    change max x.2 ((x.2 + 3) / 4) ≤ 1 - ε / 4
    exact max_le (by linarith) (by linarith)
  · change x.2 ≤ 15 / 16 at hx
    change x.2 ≤ 1 - ε / 4
    linarith

/-- Near the lower circle the lower graph consists of the legs. -/
theorem lowerGraph_agreeOutside (G : AnnulusGraph W X) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧
    (lowerGraph G).AgreeOutside (strands (annulusLegs V X)) {x | ε ≤ x.2} := by
  obtain ⟨ε, h0, h1, ha⟩ := exists_agreeOutside G
  refine ⟨ε / 4, by linarith, by linarith, AgreeOutside.trans (agreeOutside_mono ?_
    (AgreeOutside.mapData (φ := heightMap squeezeDown) ha)) (agreeOutside_mono (fun x hx => ?_)
      legs_squeezeDown)⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx := hx.1
    change ε / 4 ≤ min x.2 (x.2 / 4)
    exact le_min (by linarith) (by linarith)
  · change 1 / 16 ≤ x.2 at hx
    change ε / 4 ≤ x.2
    linarith

/-- **The legs of the joined graph.** -/
theorem join_agree (G₁ : AnnulusGraph V W) (G₂ : AnnulusGraph W X) :
    ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
      (meetAtLegs G₁ G₂).join.AgreeOutside (strands (annulusLegs V X)) K := by
  obtain ⟨ε₁, h1, h1', a₁⟩ := upperGraph_agreeOutside (X := X) G₁
  obtain ⟨ε₂, h2, h2', a₂⟩ := lowerGraph_agreeOutside (V := V) G₂
  refine ⟨{x | x.2 ∈ Icc ε₂ (1 - ε₁)}, fun x hx => ⟨h2.trans_le hx.1, hx.2.trans_lt (by linarith)⟩,
    isCompact_annulus _ _, ?_⟩
  have b₁ : (meetAtLegs G₁ G₂).join.AgreeOutside (strands (annulusLegs V X)) {x | x.2 ≤ 1 - ε₁} :=
    AgreeOutside.trans (agreeOutside_mono (fun x hx =>
      (height_of_mem_lowerGraph G₂ hx).1.trans (by linarith))
        (meetAtLegs G₁ G₂).join_agreeOutside_left) a₁
  have b₂ : (meetAtLegs G₁ G₂).join.AgreeOutside (strands (annulusLegs V X)) {x | ε₂ ≤ x.2} :=
    AgreeOutside.trans (agreeOutside_mono (fun x hx =>
      (height_of_mem_upperGraph G₁ hx).1.trans' (by linarith))
        (meetAtLegs G₁ G₂).join_agreeOutside_right) a₂
  have hK : {x : Cylinder | x.2 ∈ Icc ε₂ (1 - ε₁)} = {x | x.2 ≤ 1 - ε₁} ∩ {x | ε₂ ≤ x.2} :=
    ext fun x => and_comm
  have hc₁ : IsClosed {x : Cylinder | x.2 ≤ 1 - ε₁} := isClosed_le continuous_snd continuous_const
  have hc₂ : IsClosed {x : Cylinder | ε₂ ≤ x.2} := isClosed_le continuous_const continuous_snd
  have hd : Disjoint {x : Cylinder | x.2 ≤ 1 - ε₁}ᶜ {x : Cylinder | ε₂ ≤ x.2}ᶜ :=
    disjoint_left.2 fun x hx hx' => by
      have hx : 1 - ε₁ < x.2 := not_le.1 hx
      have hx' : x.2 < ε₂ := not_le.1 hx'
      linarith
  rw [hK]
  exact ⟨occursOutside_of_disjoint (continuousOn_graph_edge _) hc₁ hc₂ hd b₁.1 b₂.1,
    occursOutside_of_disjoint (fun e => (continuous_of_mem_annulusLegs (List.getElem_mem
      e.2)).continuousOn) hc₁ hc₂ hd b₁.2 b₂.2⟩

end Published5.StringNet
