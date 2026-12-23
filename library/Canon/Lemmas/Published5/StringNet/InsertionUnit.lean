import Canon.Lemmas.Published5.StringNet.CollarChange
import Canon.Lemmas.Published5.StringNet.InsertionNear
import Canon.Published5.StringNet.Identity

/-!
# Identity graphs in the collars of a surface

When the identity graphs of the boundary values are inserted into the collars of a surface, the legs
of the graph on the surface are only prolonged. So the class stays the same.

## Main results

* `Published5.StringNet.Collars.agreeOutside_insertion_identity`: the legs are prolonged.
* `Published5.StringNet.Collars.mk_insertion_identity`: the class.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- The change of the height that squeezes the surface upwards and prolongs the legs. -/
noncomputable def prolong : ℝ ≃o ℝ :=
  maxIso (OrderIso.refl ℝ) (minIso (affineIso two_pos 1)
    (affineIso (show (0 : ℝ) < 1 / 4 by norm_num) (3 / 4)))

theorem prolong_apply (y : ℝ) : prolong y = max y (min (2 * y + 1) (1 / 4 * y + 3 / 4)) :=
  rfl

theorem isCollarChange_prolong : IsCollarChange prolong where
  hasPieces := .max hasPieces_refl (.min (hasPieces_affineIso _ _) (hasPieces_affineIso _ _))
  apply_of_le y hy := max_eq_left ((min_le_right _ _).trans
    (show 1 / 4 * y + 3 / 4 ≤ y by linarith))

/-- The identity graph squeezed downwards. -/
theorem lowerGraph_identityGraph {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [RightRigidCategory C] (V : CircleValue C) : (lowerGraph (identityGraph V)).toGraphData =
      strands (V.points.map (fallingStrand
        ((straightFall (show (-1 : ℝ) < 2 by norm_num)).trans squeezeDown.dual))) := by
  refine (mapData_strands _ _).trans (congrArg strands ?_)
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply, ← fallingStrand_straightFall (by norm_num)]
  rfl

namespace Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A) {V : A → CircleValue C}
  (Γ : GraphWithLegs σ c.interior (c.value V))

/-- Below the circles a graph consists of the legs. -/
theorem near_legs (a : A) {y : Cylinder} (hy : y.2 ≤ 0) :
    AgreeNear (c.map a y) Γ.toGraphData (strands (c.legs V)) := by
  have := σ.t2Space
  obtain ⟨K, hK, hKc, ha⟩ := Γ.agree
  exact .of_agreeOutside hKc.isClosed ha fun h => ((c.map_mem_interior a y).1 (hK h)).not_ge hy

/-- Below the circles a graph has no vertices but the loose ends. -/
theorem height_of_vertex {a : A} {y : Cylinder} (hv : c.map a y ∈ range Γ.vertex) (hy : y.2 ≤ 0) :
    y.2 = -1 := by
  obtain ⟨v, hv⟩ := (c.near_legs Γ a hy).mem_range hv
  obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
  rw [vertex_strandEnd] at hv
  obtain ⟨b', -, hp⟩ := List.mem_flatMap.1 (List.getElem_mem i.2)
  obtain ⟨p, -, hp⟩ := List.mem_map.1 hp
  have hv : c.map b' ((vertical (1 / 4) (-1) p).1 (cond b 0 1)) = c.map a y :=
    (congrFun (congrArg Prod.fst hp) _).trans hv
  obtain ⟨-, rfl⟩ := c.eq_of_map_eq hv
  cases b
  · exact (lineMap_im _ _ _).trans (by norm_num)
  · exact absurd hy (not_le.2 ((lineMap_im _ _ _).trans_gt (by norm_num)))

/-- **Identity graphs in the collars prolong the legs of a graph.** -/
theorem agreeOutside_insertion_identity : (mapData (c.shift prolong) Γ.toGraphData).AgreeOutside
    (collarInsertion Γ fun a => identityGraph (V a)).toGraphData ∅ := by
  have := σ.t2Space
  have h4 : prolong (-(1 / 4)) = 1 / 2 := by
    rw [prolong_apply]
    norm_num
  have h4' : ∀ x : ℝ, (heightMap prolong.symm (proj ⟨x, 1 / 2⟩)).2 = -(1 / 4) := fun x =>
    prolong.symm_apply_eq.2 h4.symm
  have h1 : prolong (-1) = -1 := by
    rw [prolong_apply]
    norm_num
  have h0 : ∀ y, 0 ≤ y → prolong y = squeezeUp y := fun y hy => by
    rw [prolong_apply, squeezeUp_apply, min_eq_right (by linarith)]
    ring_nf
  have hP := c.isSurfaceEmbedding_shift isCollarChange_prolong
  refine agreeOutside_of_near (imageGraph hP (mapsTo_univ _ _) Γ.toColouredGraph)
    (collarInsertion Γ fun a => identityGraph (V a)).toColouredGraph
    (F := ⋃ a, (fun p : ℝ × C => c.map a (proj ⟨p.1, 1 / 2⟩)) '' {p | p ∈ (V a).points})
    (finite_iUnion fun a => (List.finite_toSet _).image _) (fun x hx => ?_) (fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 hx
    rintro ⟨v, hv⟩
    have h := c.height_of_vertex Γ ⟨v, c.shift_eq_map_iff.1 hv⟩
    rw [h4'] at h
    norm_num at h
  · obtain ⟨a, p, -, rfl⟩ := mem_iUnion.1 hx
    exact c.insertion_vertex_ne _ _ rfl
  by_cases hx' : ∃ a y, c.map a y = x ∧ y.2 ≤ 1 / 2
  · obtain ⟨a, y, rfl, hy⟩ := hx'
    have hz : (heightMap prolong.symm y).2 ≤ 0 :=
      ((prolong.symm.monotone hy).trans_eq (h4' 0)).trans (by norm_num)
    rcases hy.lt_or_eq with hlt | heq
    · have n₁ := (c.near_legs Γ a hz).image hP.isOpenMap hP.injective
      have e₁ : mapData (c.shift prolong) (strands (c.legs V)) = strands (c.fallingStrands V
          ((straightFall (show (-1 : ℝ) < 1 / 4 by norm_num)).trans prolong.dual)) := by
        rw [c.legs_eq, c.mapData_fallingStrands]
      rw [c.shift_eq_map_iff.2 rfl, e₁] at n₁
      refine n₁.trans ((AgreeNear.of_agreeOutside
        (c.isSurfaceEmbedding a).isOpenMap.isOpen_range.isClosed_compl
        (c.fallingStrands_agreeOutside V _ a) fun h => h ⟨y, rfl⟩).trans (AgreeNear.trans ?_
          (c.insertion_near_collar Γ _ hlt).symm))
      refine AgreeNear.image (c.isSurfaceEmbedding a).isOpenMap
        (c.isSurfaceEmbedding a).injective ?_
      rw [lowerGraph_identityGraph]
      refine .of_agreeOutside (K := {x | 1 / 2 ≤ x.2}) (isClosed_le continuous_const continuous_snd)
        ?_ (not_le.2 hlt)
      have h2 : squeezeDown 2 = 1 / 2 := by rw [squeezeDown_apply]; norm_num
      have h3 : squeezeDown (-1) = -1 := by rw [squeezeDown_apply]; norm_num
      have h5 : 1 / 2 ≤ prolong (1 / 4) := h4 ▸ prolong.monotone (by norm_num)
      have hη : (1 / 2 : ℝ) ≤ OrderDual.ofDual (straightFall one_lt_two 1) := by
        rw [straightFall_one]
        norm_num
      constructor <;> refine fallingStrand_occursOutside_bottom (P := []) (P' := [])
        (η' := straightFall one_lt_two)
        ?_ ?_ ?_ hη <;> simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one,
          OrderIso.dual_apply, OrderDual.ofDual_toDual, h1, h2, h3, h5, le_rfl]
    · refine agreeNear_of_notMem _ _ (fun hm => ?_) fun hm => ?_
      · obtain ⟨x, hm, h⟩ := (support_mapData (c.shift prolong) Γ.toGraphData).subset hm
        rw [c.shift_eq_map_iff.1 h] at hm
        obtain ⟨p, hp, h⟩ := (c.height_of_map_mem Γ hm).2 hz
        exact hx (mem_iUnion.2 ⟨a, p, hp, congrArg (c.map a)
          (Prod.ext (congrArg Prod.fst h.symm :) heq.symm)⟩)
      · obtain ⟨p, hp, rfl⟩ := c.exists_of_mem_insertion _ _ hm heq
        exact hx (mem_iUnion.2 ⟨a, p, hp, rfl⟩)
  · push Not at hx'
    obtain ⟨K, hK, hKc, ha⟩ := Γ.agree
    refine AgreeNear.trans (.of_agreeOutside
      (c.isClosed_below (show (0 : ℝ) ≤ 1 / 2 by norm_num)) (c.mapData_agreeOutside Γ
        isCollarChange_prolong isCollarChange_squeezeUp hKc ha (m := 0)
        (fun a y hy => (c.map_mem_interior a y).1 (hK hy)) (by norm_num) ?_ h0
        (c.isClosed_below (show (0 : ℝ) ≤ 1 / 2 by norm_num)) (.inr fun a y hy => ?_)) fun h => ?_)
          (c.insertion_near_pushed Γ _ hx').symm
    · rw [h0 0 le_rfl, squeezeUp_apply]
      norm_num
    · refine mem_iUnion.2 ⟨a, y, ?_, rfl⟩
      rw [h1, squeezeUp_apply, uIcc_of_le (by norm_num)] at hy
      exact hy.2.trans (by norm_num)
    · obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 h
      exact (hx' a y rfl).not_ge hy

/-- **Identity graphs in the collars keep the class of a graph.** -/
theorem mk_insertion_identity {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C]
    (hC : IsUnitCentral C) :
    SpaceWithLegs.mk k (collarInsertion Γ fun a => identityGraph (V a)) = SpaceWithLegs.mk k Γ := by
  have h1 : prolong (-1) = -1 := by
    rw [prolong_apply]
    norm_num
  obtain ⟨Γ', e, h⟩ := c.exists_mk_eq_of_shift (k := k) Γ hC isCollarChange_prolong
    (fun y => le_max_left _ _) h1
  exact (h.trans (c.mk_eq_of_agreeOutside k (e ▸ c.agreeOutside_insertion_identity Γ))).symm

end Collars

end Published5.StringNet
