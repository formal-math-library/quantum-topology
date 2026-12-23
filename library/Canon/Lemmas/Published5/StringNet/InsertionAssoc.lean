import Canon.Lemmas.Published5.StringNet.CollarChange
import Canon.Lemmas.Published5.StringNet.InsertionNear

/-!
# Two annuli in each collar of a surface

Graphs on annuli are inserted into the collars of a surface one after the other, or their stacks are
inserted at once. The two composites differ by a change of the height on the collars. So they have
the same class.

## Main results

* `Published5.StringNet.Collars.mk_insertion_stack`: the class.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

theorem squeezeUp_of_le {y : ℝ} (hy : 1 ≤ y) : squeezeUp y = y :=
  max_eq_left (by linarith)

theorem squeezeDown_of_le {y : ℝ} (hy : y ≤ 0) : squeezeDown y = y :=
  min_eq_left (by linarith)

theorem squeezeUp_neg_one : squeezeUp (-1) = 1 / 2 := by
  rw [squeezeUp_apply]
  norm_num

theorem squeezeDown_two : squeezeDown 2 = 1 / 2 := by
  rw [squeezeDown_apply]
  norm_num

/-- The change of the height between the two ways to put two annuli into a collar. -/
noncomputable def regroup : ℝ ≃o ℝ :=
  squeezeDown.symm.trans (squeezeUp.symm.trans (squeezeDown.trans squeezeUp))

/-- The first annulus. -/
theorem regroup_down_up (y : ℝ) :
    regroup (squeezeDown (squeezeUp y)) = squeezeUp (squeezeDown y) := by
  simp [regroup]

/-- The surface. -/
theorem regroup_up_up {y : ℝ} (hy : -1 ≤ y) : regroup (squeezeUp y) = squeezeUp (squeezeUp y) := by
  have h : 1 ≤ squeezeDown.symm (squeezeUp y) := squeezeDown.le_symm_apply.2
    ((min_le_right _ _).trans ((show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num).trans
      (squeezeUp_neg_one ▸ squeezeUp.monotone hy)))
  simp [regroup, squeezeUp.symm_apply_eq.2 (squeezeUp_of_le h).symm]

/-- The second annulus. -/
theorem regroup_down_down {y : ℝ} (hy : y ≤ 2) :
    regroup (squeezeDown (squeezeDown y)) = squeezeDown y := by
  have h : squeezeUp.symm (squeezeDown y) ≤ -1 := squeezeUp.symm_apply_le.2
    (squeezeUp_neg_one ▸ squeezeDown_two ▸ squeezeDown.monotone hy)
  simp [regroup, squeezeDown_of_le (h.trans (by norm_num))]

theorem le_regroup (y : ℝ) : y ≤ regroup y := by
  obtain ⟨y, rfl⟩ := squeezeDown.surjective y
  have h : squeezeUp.symm (squeezeDown y) ≤ squeezeDown (squeezeUp.symm y) := by
    change min (min y (y / 4)) (4 * min y (y / 4) - 3) ≤
      min (min y (4 * y - 3)) (min y (4 * y - 3) / 4)
    simp only [min_def]
    split_ifs <;> linarith
  simpa [regroup] using squeezeUp.symm_apply_le.1 h

theorem isCollarChange_regroup : IsCollarChange regroup where
  hasPieces :=
    have hd : HasPieces (0 < ·) squeezeDown := .min hasPieces_refl
      (.of_affine (α := 1 / 4) (β := 0) (by norm_num) fun y => by ring)
    have hu' : HasPieces (0 < ·) squeezeUp.symm := .min hasPieces_refl
      (.of_affine (α := 4) (β := -3) (by norm_num) fun y => by ring)
    have hd' : HasPieces (0 < ·) squeezeDown.symm := .max hasPieces_refl
      (.of_affine (α := 4) (β := 0) (by norm_num) fun y => by ring)
    isCollarChange_squeezeUp.hasPieces.comp (hd.comp (hu'.comp hd' fun _ _ => mul_pos)
      fun _ _ => mul_pos) fun _ _ => mul_pos
  apply_of_le y hy := by
    conv_lhs => rw [← squeezeUp_of_le hy]
    rw [regroup_up_up (by linarith), squeezeUp_of_le hy, squeezeUp_of_le hy]

theorem squeezeUp_half : squeezeUp (1 / 2) = 7 / 8 := by
  rw [squeezeUp_apply]
  norm_num

theorem squeezeDown_half : squeezeDown (1 / 2) = 1 / 8 := by
  rw [squeezeDown_apply]
  norm_num

theorem regroup_half : regroup (1 / 2) = 7 / 8 := by
  rw [← squeezeUp_neg_one, regroup_up_up le_rfl, squeezeUp_neg_one, squeezeUp_half]

theorem regroup_eighth : regroup (1 / 8) = 1 / 2 := by
  rw [← squeezeDown_half, ← squeezeDown_two, regroup_down_down le_rfl]

/-- Graphs on the cylinder that agree near a point agree near its new place after a change of the
height. -/
theorem near_heightMap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (f : ℝ ≃o ℝ) {y : Cylinder} {G G' : GraphData C Cylinder}
    (h : AgreeNear (heightMap f.symm y) G G') :
    AgreeNear y (mapData (heightMap f) G) (mapData (heightMap f) G') := by
  have := h.image (heightMap f).isOpenMap (heightMap f).injective
  rwa [show heightMap f (heightMap f.symm y) = y from (heightMap f).apply_symm_apply y] at this

namespace Collars

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] (c : Collars σ A)

omit [Preadditive C] in
/-- Graphs that agree near a point agree near its new place after a change of the height. -/
theorem near_shift {f : ℝ ≃o ℝ} (hf : IsCollarChange f) {x : S} {G G' : GraphData C S}
    (h : AgreeNear (c.shift f.symm x) G G') :
    AgreeNear x (mapData (c.shift f) G) (mapData (c.shift f) G') := by
  have hF := c.isSurfaceEmbedding_shift hf
  have hx : c.shift f (c.shift f.symm x) = x := by
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
    · rw [c.shift_map, c.shift_eq_map_iff]
    · rw [c.shift_of_forall _ hx, c.shift_of_forall _ hx]
  exact hx ▸ h.image hF.isOpenMap hF.injective

omit [Preadditive C] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A] in
/-- A change of the height of a graph on a collar. -/
theorem mapData_shift_map (f : ℝ ≃o ℝ) (a : A) (G : GraphData C Cylinder) :
    mapData (c.shift f) (mapData (c.map a) G) = mapData (c.map a) (mapData (heightMap f) G) :=
  congrArg (fun φ => mapData φ G) (funext fun y => c.shift_map f a y :
    c.shift f ∘ c.map a = c.map a ∘ heightMap f)

variable {V W X : A → CircleValue C} (Γ : GraphWithLegs σ c.interior (c.value V))
  (F : ∀ a, AnnulusGraph (V a) (W a)) (F' : ∀ a, AnnulusGraph (W a) (X a))

/-- The surface in two annuli that are inserted one after the other. -/
theorem insertion_insertion_near_top {x : S} (hx : ∀ a y, c.map a y = x → 7 / 8 < y.2) :
    AgreeNear x (collarInsertion (collarInsertion Γ F) F').toGraphData
      (mapData (c.shift squeezeUp) (mapData (c.shift squeezeUp) Γ.toGraphData)) := by
  refine (c.insertion_near_pushed _ F' fun a y h => (hx a y h).trans' (by norm_num)).trans
    (c.near_shift isCollarChange_squeezeUp (c.insertion_near_pushed Γ F fun a y h => ?_))
  have h := hx a _ (c.shift_eq_map_iff.1 h.symm).symm
  exact squeezeUp.lt_iff_lt.1 (squeezeUp_half.trans_lt h)

/-- The first annulus. -/
theorem insertion_insertion_near_mid {a : A} {y : Cylinder} (h : 1 / 2 < y.2) (h' : y.2 < 7 / 8) :
    AgreeNear (c.map a y) (collarInsertion (collarInsertion Γ F) F').toGraphData
      (mapData (c.shift squeezeUp) (mapData (c.map a) (lowerGraph (F a)).toGraphData)) := by
  refine (c.insertion_near_pushed _ F' fun b z e => ?_).trans
    (c.near_shift isCollarChange_squeezeUp ?_)
  · obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq e
    exact h
  · rw [c.shift_map]
    exact c.insertion_near_collar Γ F (squeezeUp.symm_apply_lt.2 (h'.trans_eq squeezeUp_half.symm))

/-- The surface in the stack of two annuli. -/
theorem regroup_near_top {x : S} (hx : ∀ a y, c.map a y = x → 7 / 8 < y.2) :
    AgreeNear x (mapData (c.shift regroup)
      (collarInsertion Γ fun a => stackGraph (F a) (F' a)).toGraphData)
        (mapData (c.shift regroup) (mapData (c.shift squeezeUp) Γ.toGraphData)) := by
  refine c.near_shift isCollarChange_regroup (c.insertion_near_pushed Γ _ fun a y h => ?_)
  have h := hx a _ (c.shift_eq_map_iff.1 h.symm).symm
  exact regroup.lt_iff_lt.1 (regroup_half.trans_lt h)

/-- The two annuli. -/
theorem regroup_near_collar {a : A} {y : Cylinder} (h : y.2 < 7 / 8) {G : GraphData C Cylinder}
    (hG : AgreeNear (heightMap squeezeDown.symm (heightMap regroup.symm y))
      (stackGraph (F a) (F' a)).toGraphData G) :
    AgreeNear (c.map a y) (mapData (c.shift regroup)
      (collarInsertion Γ fun a => stackGraph (F a) (F' a)).toGraphData)
        (mapData (c.shift regroup) (mapData (c.map a) (mapData (heightMap squeezeDown) G))) := by
  refine c.near_shift isCollarChange_regroup ?_
  rw [c.shift_map]
  exact (c.insertion_near_collar Γ _ (regroup.symm_apply_lt.2 (h.trans_eq regroup_half.symm))).trans
    ((near_heightMap squeezeDown hG).image (c.isSurfaceEmbedding a).isOpenMap
      (c.isSurfaceEmbedding a).injective)

/-- **Two annuli in each collar** may be inserted one after the other or at once. -/
theorem mk_insertion_stack {k : Type w} [Field k] [Linear k C] [PivotalCategoryB C]
    (hC : IsUnitCentral C) :
    SpaceWithLegs.mk k (collarInsertion (collarInsertion Γ F) F') =
      SpaceWithLegs.mk k (collarInsertion Γ fun a => stackGraph (F a) (F' a)) := by
  have := σ.t2Space
  have e7 : regroup.symm (7 / 8) = 1 / 2 := regroup.symm_apply_eq.2 regroup_half.symm
  have e8 : squeezeUp.symm (7 / 8) = 1 / 2 := squeezeUp.symm_apply_eq.2 squeezeUp_half.symm
  have e2 : regroup.symm (1 / 2) = 1 / 8 := regroup.symm_apply_eq.2 regroup_eighth.symm
  obtain ⟨R', e, h⟩ := c.exists_mk_eq_of_shift (k := k)
    (collarInsertion Γ fun a => stackGraph (F a) (F' a)) hC isCollarChange_regroup le_regroup (by
      simpa [squeezeDown_of_le (show (-1 : ℝ) ≤ 0 by norm_num)] using
        regroup_down_down (show (-1 : ℝ) ≤ 2 by norm_num))
  refine (h.trans (c.mk_eq_of_agreeOutside k (agreeOutside_of_near R'.toColouredGraph
    (collarInsertion (collarInsertion Γ F) F').toColouredGraph
    (F := ⋃ a, ((fun p : ℝ × C => c.map a (proj ⟨p.1, 7 / 8⟩)) '' {p | p ∈ (V a).points} ∪
      (fun p : ℝ × C => c.map a (proj ⟨p.1, 1 / 2⟩)) '' {p | p ∈ (W a).points}))
    (finite_iUnion fun a => ((List.finite_toSet _).image _).union ((List.finite_toSet _).image _))
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_))).symm
  · rw [e]
    rintro ⟨v, hv⟩
    obtain ⟨a, ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩⟩ := mem_iUnion.1 hx
    · have hv : c.shift regroup ((collarInsertion Γ fun a => stackGraph (F a) (F' a)).vertex v) =
          c.map a (proj ⟨p.1, 7 / 8⟩) := hv
      exact c.insertion_vertex_ne Γ (fun a => stackGraph (F a) (F' a)) (a := a)
        (y := heightMap regroup.symm (proj ⟨p.1, 7 / 8⟩)) e7
        ⟨v, c.shift_eq_map_iff.1 hv⟩
    · obtain ⟨w, hw⟩ := (c.insertion_near_collar Γ (fun a => stackGraph (F a) (F' a))
        (e2.trans_lt (by norm_num))).mem_range ⟨v, c.shift_eq_map_iff.1 hv⟩
      have hw := congrArg Prod.snd ((c.isSurfaceEmbedding a).injective hw)
      exact stackGraph_vertex_ne (F a) (F' a) w
        (squeezeDown.injective (hw.trans (e2.trans squeezeDown_half.symm)))
  · obtain ⟨a, ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩⟩ := mem_iUnion.1 hx
    · intro hv
      obtain ⟨w, hw⟩ := (c.insertion_near_pushed (collarInsertion Γ F) F' fun b z h => by
        obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq h
        exact (by norm_num : (1 : ℝ) / 2 < 7 / 8)).mem_range hv
      exact c.insertion_vertex_ne Γ F (by exact e8) ⟨w, c.shift_eq_map_iff.1 hw⟩
    · exact c.insertion_vertex_ne _ F' rfl
  by_cases hx' : ∃ a y, c.map a y = x ∧ y.2 ≤ 7 / 8
  · obtain ⟨a, y, rfl, hy⟩ := hx'
    rcases hy.lt_or_eq with hlt | heq
    · rcases lt_trichotomy y.2 (1 / 2) with h2 | h2 | h2
      · have h8 : regroup.symm y.2 < 1 / 8 :=
          regroup.symm_apply_lt.2 (h2.trans_eq regroup_eighth.symm)
        rw [e]
        refine (c.regroup_near_collar Γ F F' hlt (stackGraph_near_lower (F a) (F' a)
          (squeezeDown.symm_apply_lt.2 (h8.trans_eq squeezeDown_half.symm)))).trans
            (.trans ?_ (c.insertion_near_collar _ F' h2).symm)
        rw [c.mapData_shift_map]
        refine AgreeNear.image (c.isSurfaceEmbedding a).isOpenMap
          (c.isSurfaceEmbedding a).injective ?_
        refine .of_agreeOutside (isClosed_le continuous_const continuous_snd) (agreeOutside_mapData
          (F' a).toColouredGraph
          (φ := heightMap regroup ∘ heightMap squeezeDown ∘ heightMap squeezeDown)
          (ψ := heightMap squeezeDown) (K := {x | 1 / 2 ≤ x.2}) (by fun_prop) (by fun_prop)
          (isClosed_le continuous_const continuous_snd) (fun z hz => ?_) fun z hz => ?_)
            (not_le.2 h2)
        · have hz : regroup (squeezeDown (squeezeDown z.2)) < 1 / 2 := not_le.1 hz
          rw [← regroup_eighth, regroup.lt_iff_lt, ← squeezeDown_half, squeezeDown.lt_iff_lt,
            ← squeezeDown_two, squeezeDown.lt_iff_lt] at hz
          exact Prod.ext rfl (regroup_down_down hz.le)
        · have hz : squeezeDown z.2 < 1 / 2 := not_le.1 hz
          rw [← squeezeDown_two, squeezeDown.lt_iff_lt] at hz
          exact Prod.ext rfl (regroup_down_down hz.le)
      · refine agreeNear_of_notMem _ _ (fun hm => ?_) fun hm => ?_
        · rw [e, support_mapData] at hm
          obtain ⟨x, hm, h⟩ := hm
          rw [c.shift_eq_map_iff.1 h] at hm
          have h8 : (heightMap regroup.symm y).2 = 1 / 8 := (congrArg regroup.symm h2).trans e2
          have hm := ((c.map_mem_collarGraph _).1
            (((c.meetAtLegs Γ _).support_join_subset hm).resolve_left
            fun hm => by linarith [(c.height_of_mem_pushedGraph Γ hm).1]))
          rw [lowerGraph, support_mapData] at hm
          obtain ⟨w, hw, e'⟩ := hm
          have hw2 : squeezeDown w.2 = 1 / 8 := (congrArg Prod.snd e').trans h8
          obtain ⟨p, hp, rfl⟩ := exists_of_mem_stackGraph (F a) (F' a) hw
            (squeezeDown.injective (hw2.trans squeezeDown_half.symm))
          exact hx (mem_iUnion.2 ⟨a, .inr ⟨p, hp, congrArg (c.map a)
            (Prod.ext (congrArg Prod.fst e' :) h2.symm)⟩⟩)
        · obtain ⟨p, hp, rfl⟩ := c.exists_of_mem_insertion _ F' hm h2
          exact hx (mem_iUnion.2 ⟨a, .inr ⟨p, hp, rfl⟩⟩)
      · have h8 : 1 / 8 < regroup.symm y.2 := regroup.lt_symm_apply.2 (regroup_eighth.trans_lt h2)
        rw [e]
        refine (c.regroup_near_collar Γ F F' hlt (stackGraph_near_upper (F a) (F' a)
          (squeezeDown.lt_symm_apply.2 (squeezeDown_half.trans_lt h8)))).trans
            (.trans ?_ (c.insertion_insertion_near_mid Γ F F' h2 hlt).symm)
        rw [c.mapData_shift_map, c.mapData_shift_map]
        refine AgreeNear.image (c.isSurfaceEmbedding a).isOpenMap
          (c.isSurfaceEmbedding a).injective ?_
        have he : ∀ z, heightMap regroup (heightMap squeezeDown (heightMap squeezeUp z)) =
            heightMap squeezeUp (heightMap squeezeDown z) := fun z =>
          Prod.ext rfl (regroup_down_up z.2)
        exact .of_agreeOutside isClosed_empty (agreeOutside_mapData (F a).toColouredGraph
          (φ := heightMap regroup ∘ heightMap squeezeDown ∘ heightMap squeezeUp)
          (ψ := heightMap squeezeUp ∘ heightMap squeezeDown) (by fun_prop) (by fun_prop)
            isClosed_empty
          (fun z _ => he z) fun z _ => he z) (notMem_empty _)
    · refine agreeNear_of_notMem _ _ (fun hm => ?_) fun hm => ?_
      · rw [e, support_mapData] at hm
        obtain ⟨x, hm, h⟩ := hm
        rw [c.shift_eq_map_iff.1 h] at hm
        obtain ⟨p, hp, e'⟩ := c.exists_of_mem_insertion Γ _ hm
          ((congrArg regroup.symm heq).trans e7)
        exact hx (mem_iUnion.2 ⟨a, .inl ⟨p, hp, congrArg (c.map a)
          (Prod.ext (congrArg Prod.fst e'.symm :) heq.symm)⟩⟩)
      · have hm := ((c.meetAtLegs _ F').support_join_subset hm).resolve_right fun hm => by
          linarith [(height_of_mem_lowerGraph (F' a) ((c.map_mem_collarGraph F').1 hm)).1]
        rw [pushedGraph, support_mapData] at hm
        obtain ⟨x, hm, h⟩ := hm
        rw [c.shift_eq_map_iff.1 h] at hm
        obtain ⟨p, hp, e'⟩ := c.exists_of_mem_insertion Γ F hm
          ((congrArg squeezeUp.symm heq).trans e8)
        exact hx (mem_iUnion.2 ⟨a, .inl ⟨p, hp, congrArg (c.map a)
          (Prod.ext (congrArg Prod.fst e'.symm :) heq.symm)⟩⟩)
  · push Not at hx'
    rw [e]
    refine (c.regroup_near_top Γ F F' hx').trans (.trans ?_
      (c.insertion_insertion_near_top Γ F F' hx').symm)
    have hc : ∀ {f}, IsCollarChange f → Continuous (c.shift f) := fun hf =>
      (c.isSurfaceEmbedding_shift hf).continuous
    have key : ∀ x, (∀ a y, c.map a y = x → -1 ≤ y.2) →
        c.shift regroup (c.shift squeezeUp x) = c.shift squeezeUp (c.shift squeezeUp x) :=
          fun x hx => by
      rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx
      · rw [c.shift_map, c.shift_map, c.shift_map]
        exact congrArg (c.map a) (Prod.ext rfl (regroup_up_up (hx a y rfl)))
      · rw [c.shift_of_forall _ hx, c.shift_of_forall _ hx, c.shift_of_forall _ hx]
    refine .of_agreeOutside (c.isClosed_below (show (0 : ℝ) ≤ 7 / 8 by norm_num))
      (agreeOutside_mapData Γ.toColouredGraph (φ := c.shift regroup ∘ c.shift squeezeUp)
        (ψ := c.shift squeezeUp ∘ c.shift squeezeUp)
        ((hc isCollarChange_regroup).comp (hc isCollarChange_squeezeUp))
        ((hc isCollarChange_squeezeUp).comp (hc isCollarChange_squeezeUp))
        (c.isClosed_below (show (0 : ℝ) ≤ 7 / 8 by norm_num)) (fun x hx => key x ?_)
        fun x hx => key x ?_) fun h => ?_
    · rintro a y rfl
      refine le_of_not_gt fun h => hx (mem_iUnion.2 ⟨a, heightMap regroup (heightMap squeezeUp y),
        (regroup.monotone (squeezeUp.monotone h.le)).trans_eq ?_, ?_⟩)
      · rw [squeezeUp_neg_one, regroup_half]
      · rw [Function.comp_apply, c.shift_map, c.shift_map]
    · rintro a y rfl
      refine le_of_not_gt fun h => hx (mem_iUnion.2 ⟨a, heightMap squeezeUp (heightMap squeezeUp y),
        (squeezeUp.monotone (squeezeUp.monotone h.le)).trans_eq ?_, ?_⟩)
      · rw [squeezeUp_neg_one, squeezeUp_half]
      · rw [Function.comp_apply, c.shift_map, c.shift_map]
    · obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 h
      exact (hx' a y rfl).not_ge hy

end Collars

end Published5.StringNet
