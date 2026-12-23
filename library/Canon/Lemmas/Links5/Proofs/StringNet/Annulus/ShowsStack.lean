/-
Stacks on the cylinder and on the plane annulus.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.HeightChange
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OutStack
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.PlaneStack
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.StackRadius
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Turn
import Canon.Lemmas.Links5.Proofs.StringNet.LocalAgree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusIsotopy

/-!
# Stacks on the cylinder and on the plane annulus

The stack of two graphs with outward legs, the upper legs of the second turned inwards, is on the
plane annulus the stack of the two graphs moved by a change of the radius.

## Main definitions

* `Links5.StringNet.movedStack`: the moved stack.

## Main results

* `Links5.StringNet.exists_shows_stack`: the two stacks are the same.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet

noncomputable section

namespace Links5.StringNet

open Canon.StringNet (BoundaryValue annulusValue annulus closedAnnulus innerRadius outerRadius
  radialMap annulusPoint innerRadius_mem outerRadius_mem isRadiusChange_innerRadius
  isRadiusChange_outerRadius norm_radialMap radialMap_radialMap)

universe w v u

/-- A change of the radius as a change of the height. -/
theorem radialMap_planeMap {f : ℝ → ℝ} {x : Cylinder} (hx : x.2 < 5) {y : ℝ}
    (h : f ((5 - x.2) / 3) = (5 - y) / 3) : radialMap f (planeMap x) = planeMap (x.1, y) := by
  refine (Canon.StringNet.radialMap_annulusPoint f _ (by linarith)).trans
    (congrArg (annulusPoint _) ?_)
  rw [show 2 - (1 + x.2) / 3 = (5 - x.2) / 3 by ring, h]
  ring

/-- The strands at the nodes. -/
theorem stackRadius_node (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (cond b (1 / 2) (-1 / 4)) (1 / 8 : ℝ) t < 5 ∧
      stackRadius ((5 - AffineMap.lineMap (cond b (1 / 2) (-1 / 4)) (1 / 8 : ℝ) t) / 3) =
        (5 - squeezeDown (AffineMap.lineMap (cond b 2 (1 / 2)) (3 / 4 : ℝ) t)) / 3 := by
  obtain ⟨h0, h1⟩ := ht
  rw [squeezeDown_apply]
  cases b <;> simp only [cond_true, cond_false, AffineMap.lineMap_apply_module, smul_eq_mul]
  · refine ⟨by linarith, ?_⟩
    rw [min_eq_right (by linarith), show (5 - ((1 - t) * (-1 / 4) + t * (1 / 8))) / 3 =
      7 / 4 - t / 8 by ring, stackRadius_lower ⟨h0, h1⟩]
    ring
  · refine ⟨by linarith, ?_⟩
    rw [min_eq_right (by linarith), show (5 - ((1 - t) * (1 / 2) + t * (1 / 8))) / 3 =
      3 / 2 + t / 8 by ring, stackRadius_upper ⟨h0, h1⟩]
    ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

omit [Preadditive C] in
/-- Graphs on the cylinder that agree near a point do so on the plane annulus. -/
theorem agreeNear_planeMap {D D' : GraphData C Cylinder}
    (hD : D.support ⊆ {x | x.2 ∈ Icc (-1 : ℝ) 2}) (hD' : D'.support ⊆ {x | x.2 ∈ Icc (-1 : ℝ) 2})
    {x : Cylinder} (hx : x.2 ∈ Icc (-1 : ℝ) 2) (h : AgreeNear x D D') :
    AgreeNear (planeMap x) (mapData planeMap D) (mapData planeMap D') :=
  agreeNear_image (isCompact_annulus _ _) continuous_planeMap.continuousOn
    (injOn_planeMap.mono fun _ h => h.2.trans_lt (by norm_num)) hD hD' hx h

variable [PivotalCategoryB C]

/-- The heights of the points of vertical strands with a vertex. -/
theorem height_of_mem_nodeDrawing {d : Bool} {P : List (ℝ × C)} {l m u : ℝ} (hl : l ≤ m)
    (hu : m ≤ u) {x : Cylinder} (hx : x ∈ (nodeDrawing d P l m u).toData.support) :
    x.2 ∈ Icc l u := by
  have h : ∀ b : Bool, cond b u l ∈ Icc l u := fun b => by
    cases b
    exacts [left_mem_Icc.2 (hl.trans hu), right_mem_Icc.2 (hl.trans hu)]
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨v | v, rfl⟩ := (Fintype.equivFin _).surjective v <;>
      simp only [nodeDrawing, Equiv.symm_apply_apply]
    exacts [⟨hl, hu⟩, h v.2]
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    cases d
    exacts [(convex_Icc l u).lineMap_mem (h _) ⟨hl, hu⟩ ht,
      (convex_Icc l u).lineMap_mem ⟨hl, hu⟩ (h _) ht]

/-- The nodes of the two stacks. -/
theorem agreeOutside_nodes (P : List (ℝ × C)) :
    (mapData (planeMap ∘ heightMap squeezeDown)
      (nodeDrawing false P (1 / 2) (3 / 4) 2).toData).AgreeOutside
        (mapData (radialMap stackRadius ∘ planeMap)
          (nodeDrawing false P (-1 / 4) (1 / 8) (1 / 2)).toData) ∅ := by
  have key : ∀ (p : ℝ) (b : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      planeMap (heightMap squeezeDown (proj ⟨p, AffineMap.lineMap (cond b 2 (1 / 2)) (3 / 4) t⟩)) =
        radialMap stackRadius
          (planeMap (proj ⟨p, AffineMap.lineMap (cond b (1 / 2) (-1 / 4)) (1 / 8) t⟩)) :=
    fun p b t ht => (radialMap_planeMap (x := proj ⟨p, _⟩) (stackRadius_node b ht).1
      (stackRadius_node b ht).2).symm
  refine agreeOutside_congr (nodeDrawing false P (-1 / 4) (1 / 8) (1 / 2)).toData
    (funext fun v => ?_) (fun e t ht => key _ _ t ht) ∅
  obtain ⟨v | v, rfl⟩ := (Fintype.equivFin (Fin P.length ⊕ Fin P.length × Bool)).surjective v
  · simpa [nodeDrawing] using key P[v].1 true 1 (by simp)
  · simpa [nodeDrawing] using key P[v.1].1 v.2 0 (by simp)

/-- The points of the plane annulus are moved by the change of the radius. -/
theorem exists_radialMap_planeMap {x : Cylinder} {a b a' b' : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ha' : stackRadius a = a') (hb' : stackRadius b = b')
    (hx : x.2 ∈ Ioo (5 - 3 * b') (5 - 3 * a')) :
    ∃ w, ‖w‖ ∈ Ioo a b ∧ radialMap stackRadius w = planeMap x := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo hab
    isRadiusChange_stackRadius.continuous.continuousOn
      (show (5 - x.2) / 3 ∈ Ioo (stackRadius a) (stackRadius b) from
        ⟨ha' ▸ by linarith [hx.2], hb' ▸ by linarith [hx.1]⟩)
  have h0 := ha.trans hr.1
  have h5 : 5 - 3 * r < 5 := by linarith
  have e : (5 - (5 - 3 * r)) / 3 = r := by ring
  exact ⟨_, mem_of_eq_of_mem ((norm_planeMap (x := (x.1, _)) h5).trans e) hr,
    radialMap_planeMap (x := (x.1, _)) h5 ((congrArg stackRadius e).trans h)⟩

section Stack

variable {V W X : CircleValue C} {B B' B'' : BoundaryValue Circle C}
  (G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue B B'))
  (F : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue B' B''))

attribute [local instance] PivotalCategoryB.toOther

/-- The stack of two graphs after the change of the radius. -/
def movedStack :
    Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue B B'') :=
  (Canon.StringNet.stackGraph G F).mapRadial isRadiusChange_stackRadius stackRadius_one
    stackRadius_two

theorem closeData_movedStack : closeData (movedStack G F).toGraphData =
    mapData (radialMap stackRadius) (closeData (Canon.StringNet.stackGraph G F).toGraphData) :=
  closeData_mapMove _ (Canon.StringNet.isPlaneMove_radialMap isRadiusChange_stackRadius
    stackRadius_one stackRadius_two).isMove

/-- A part of the stack after the change of the radius. -/
theorem movedStack_near {D : GraphData C ℂ} (hD : D.support ⊆ closedAnnulus) {w : ℂ}
    (hw : w ∈ closedAnnulus)
    (h : AgreeNear w (closeData (Canon.StringNet.stackGraph G F).toGraphData) D) :
    AgreeNear (radialMap stackRadius w) (closeData (movedStack G F).toGraphData)
      (mapData (radialMap stackRadius) D) := by
  rw [closeData_movedStack]
  exact agreeNear_image ((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2)
    (Canon.StringNet.continuous_radialMap isRadiusChange_stackRadius).continuousOn
    (Canon.StringNet.radialMap_injective isRadiusChange_stackRadius).injOn
    (support_close_closedAnnulus _) hD hw h

variable {G F}

omit [Preadditive C] [PivotalCategoryB C] in
/-- A squeezed graph lies between the same heights. -/
theorem height_of_mem_squeeze {D : GraphData C Cylinder}
    (hD : ∀ u ∈ D.support, u.2 ∈ Icc (-1 : ℝ) 2) {f : ℝ ≃o ℝ} (h1 : -1 ≤ f (-1)) (h2 : f 2 ≤ 2)
    {u : Cylinder} (hu : u ∈ (mapData (heightMap f) D).support) : u.2 ∈ Icc (-1 : ℝ) 2 := by
  rw [support_mapData] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  exact ⟨h1.trans (f.monotone (hD y hy).1), (f.monotone (hD y hy).2).trans h2⟩

/-- The upper parts of the two stacks. -/
theorem agreeNear_stacks_upper {Γ : OutGraph V W} (hG : Shows Γ G) (N : AnnulusGraph W X)
    {x : Cylinder} (hx : x.2 ∈ Ioo (1 / 2 : ℝ) 2) :
    AgreeNear (planeMap x) (mapData planeMap (outStack Γ N).toGraphData)
      (closeData (movedStack G F).toGraphData) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨w, hw, hwx⟩ := exists_radialMap_planeMap (x := x) one_pos (by norm_num) stackRadius_one
    stackRadius_three_halves ⟨by linarith, by linarith⟩
  have hΓ : ∀ u ∈ Γ.support, u.2 ∈ Icc (-1 : ℝ) 2 := fun u hu => (height_of_mem_out Γ hu).1
  have h₁ : AgreeNear (planeMap x) (mapData planeMap (outStack Γ N).toGraphData)
      (mapData planeMap (upperOut Γ).toGraphData) := by
    refine agreeNear_planeMap (fun u hu => (height_of_mem_out _ hu).1) (fun u hu => ?_)
      ⟨by linarith, h2.le⟩ (outStack_near_upper Γ N h1)
    exact height_of_mem_squeeze hΓ (by norm_num [squeezeUp_apply])
      (by norm_num [squeezeUp_apply]) hu
  have h₂ : (mapData planeMap (upperOut Γ).toGraphData).AgreeOutside
      (mapData (radialMap stackRadius ∘ radialMap innerRadius ∘ planeMap) Γ.toGraphData) ∅ :=
    agreeOutside_mapData_congr Γ.toGraphData (φ := planeMap ∘ heightMap squeezeUp) (fun u hu =>
      ((radialMap_radialMap isRadiusChange_innerRadius stackRadius _).trans
        (radialMap_planeMap (f := stackRadius ∘ innerRadius) ((hΓ u hu).2.trans_lt (by norm_num))
          (stackRadius_innerRadius (hΓ u hu)))).symm) ∅
  have h₃ := AgreeOutside.mapData (φ := radialMap stackRadius ∘ radialMap innerRadius) hG
  have h₄ := movedStack_near G F (D := mapData (radialMap innerRadius) (closeData G.toGraphData))
    (by
      rw [support_mapData]
      rintro _ ⟨z, hz, rfl⟩
      have := innerRadius_mem.1 (support_close_closedAnnulus G hz)
      rw [← norm_radialMap isRadiusChange_innerRadius] at this
      exact ⟨this.1, this.2.trans (by norm_num)⟩)
    (w := w) ⟨hw.1.le, hw.2.le.trans (by norm_num)⟩ (planeStack_near_inner G F hw)
  rw [image_empty] at h₃
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty h₂ (notMem_empty _)).trans
    ((AgreeNear.of_agreeOutside isClosed_empty h₃ (notMem_empty _)).trans (hwx ▸ h₄).symm))

omit [PivotalCategoryB C] in
/-- Below the joined legs there is the squeezed graph. -/
theorem outStack_near_squeeze (Γ : OutGraph V W) {N : AnnulusGraph W X} {D : GraphData C Cylinder}
    {x : Cylinder} (hx : x.2 ∈ Icc (-1 : ℝ) 2) (h2 : x.2 < 1 / 2)
    (hD : ∀ u ∈ D.support, u.2 ∈ Icc (-1 : ℝ) 2)
    (h : AgreeNear ((heightMap squeezeDown).symm x) N.toGraphData D) :
    AgreeNear (planeMap x) (mapData planeMap (outStack Γ N).toGraphData)
      (mapData (planeMap ∘ heightMap squeezeDown) D) := by
  refine agreeNear_planeMap (fun u hu => (height_of_mem_out _ hu).1) (fun u hu =>
    height_of_mem_squeeze hD (f := squeezeDown) (by norm_num [squeezeDown_apply])
      (by norm_num [squeezeDown_apply]) hu) hx ((outStack_near_lower Γ N h2).trans ?_)
  have h := h.mapHeight squeezeDown
  rwa [Homeomorph.apply_symm_apply] at h

/-- The nodes of the two stacks. -/
theorem agreeNear_stacks_node (Γ : OutGraph V W) (Φ : OutGraph W X) (hB' : IsListed B' W)
    {x : Cylinder} (hx : x.2 ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    AgreeNear (planeMap x) (mapData planeMap (outStack Γ (turnedGraph Φ)).toGraphData)
      (closeData (movedStack G F).toGraphData) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨w, hw, hwx⟩ := exists_radialMap_planeMap (x := x) (by norm_num) (by norm_num)
    stackRadius_three_halves stackRadius_seven_quarters ⟨by linarith, by linarith⟩
  have hy : 1 / 2 < squeezeDown.symm x.2 := by
    rw [← squeezeDown.lt_iff_lt, OrderIso.apply_symm_apply, squeezeDown_apply]
    exact (min_le_right _ _).trans_lt (by linarith)
  have h₁ := outStack_near_squeeze Γ (x := x) ⟨by linarith, by linarith⟩ h2 (fun u hu => by
    have := height_of_mem_nodeDrawing (d := false) (P := W.points) (l := 1 / 2) (m := 3 / 4)
      (u := 2) (by norm_num) (by norm_num) hu
    exact ⟨by linarith [this.1], this.2⟩) (turnedGraph_near_upper Φ hy)
  have h₄ := movedStack_near G F (w := w) (D := mapData planeMap
    (nodeDrawing false W.points (-1 / 4) (1 / 8) (1 / 2)).toData) (by
      rw [support_mapData]
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h1, h2⟩ := height_of_mem_nodeDrawing (by norm_num) (by norm_num) hu
      change _ ≤ ‖_‖ ∧ ‖_‖ ≤ _
      rw [norm_planeMap (by linarith)]
      exact ⟨by linarith, by linarith⟩)
    ⟨le_trans (by norm_num) hw.1.le, hw.2.le.trans (by norm_num)⟩ (planeStack_near_node G F hB' hw)
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty (agreeOutside_nodes W.points)
    (notMem_empty _)).trans (hwx ▸ h₄).symm)

/-- The lower parts of the two stacks. -/
theorem agreeNear_stacks_lower (Γ : OutGraph V W) {Φ : OutGraph W X} (hF : Shows Φ F)
    {x : Cylinder} (hx : x.2 ∈ Ioo (-1 : ℝ) (1 / 8)) :
    AgreeNear (planeMap x) (mapData planeMap (outStack Γ (turnedGraph Φ)).toGraphData)
      (closeData (movedStack G F).toGraphData) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨w, hw, hwx⟩ := exists_radialMap_planeMap (x := x) (by norm_num) (by norm_num)
    stackRadius_seven_quarters stackRadius_two ⟨by linarith, by linarith⟩
  have hy : squeezeDown.symm x.2 < 1 / 2 := by
    rw [← squeezeDown.lt_iff_lt, OrderIso.apply_symm_apply, squeezeDown_apply]
    exact lt_min (by linarith) (by linarith)
  have hΦ : ∀ u ∈ Φ.support, u.2 ∈ Icc (-1 : ℝ) 2 := fun u hu => (height_of_mem_out Φ hu).1
  have h₁ := outStack_near_squeeze Γ (x := x) ⟨by linarith, by linarith⟩ (by linarith)
    (fun u hu => height_of_mem_squeeze hΦ (f := squeezeDown) (by norm_num [squeezeDown_apply])
      (by norm_num [squeezeDown_apply]) hu) (turnedGraph_near_lower Φ hy)
  have h₂ : (mapData (planeMap ∘ heightMap squeezeDown) (lowerOut Φ).toGraphData).AgreeOutside
      (mapData (radialMap stackRadius ∘ radialMap outerRadius ∘ planeMap) Φ.toGraphData) ∅ :=
    agreeOutside_mapData_congr Φ.toGraphData
      (φ := planeMap ∘ heightMap squeezeDown ∘ heightMap squeezeDown) (fun u hu =>
      ((radialMap_radialMap isRadiusChange_outerRadius stackRadius _).trans
        (radialMap_planeMap (f := stackRadius ∘ outerRadius) ((hΦ u hu).2.trans_lt (by norm_num))
          (stackRadius_outerRadius (hΦ u hu)))).symm) ∅
  have h₃ := AgreeOutside.mapData (φ := radialMap stackRadius ∘ radialMap outerRadius) hF
  have h₄ := movedStack_near G F (D := mapData (radialMap outerRadius) (closeData F.toGraphData))
    (by
      rw [support_mapData]
      rintro _ ⟨z, hz, rfl⟩
      have := outerRadius_mem.1 (support_close_closedAnnulus F hz)
      rw [← norm_radialMap isRadiusChange_outerRadius] at this
      exact ⟨le_trans (by norm_num) this.1, this.2⟩)
    (w := w) ⟨le_trans (by norm_num) hw.1.le, hw.2.le⟩ (planeStack_near_outer G F hw)
  rw [image_empty] at h₃
  exact h₁.trans ((AgreeNear.of_agreeOutside isClosed_empty h₂ (notMem_empty _)).trans
    ((AgreeNear.of_agreeOutside isClosed_empty h₃ (notMem_empty _)).trans (hwx ▸ h₄).symm))

/-- The points where the parts of the two stacks meet. -/
def meetingPoints (B : BoundaryValue Circle C) : Set ℂ :=
  range fun i : Fin B.size × Bool => annulusPoint (B.point i.1) (cond i.2 (1 / 2) (3 / 8))

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
theorem planeMap_mem_meetingPoints (hB' : IsListed B' W) {p : ℝ × C} (hp : p ∈ W.points)
    (b : Bool) : planeMap (proj ⟨p.1, cond b (1 / 2) (1 / 8)⟩) ∈ meetingPoints B' := by
  obtain ⟨j, hj, -⟩ := hB'.exists_of_mem hp
  refine ⟨(j, b), ?_⟩
  simp only [hj, planeMap, proj]
  congr 1
  cases b <;> norm_num

theorem squeezeDown_eq {y : ℝ} (h : squeezeDown y = 1 / 8) : y = 1 / 2 :=
  squeezeDown.injective (h.trans (by norm_num [squeezeDown_apply]))

theorem mem_meetingPoints_of_lowerGraph {Φ : OutGraph W X} (hB' : IsListed B' W) {u : Cylinder}
    (hu : u ∈ (lowerGraph (turnedGraph Φ)).support) (h : u.2 = 1 / 8) :
    planeMap u ∈ meetingPoints B' := by
  rw [lowerGraph, support_mapData] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  obtain ⟨p, hp, rfl⟩ := exists_of_mem_turnedGraph Φ hy (squeezeDown_eq h)
  convert planeMap_mem_meetingPoints hB' hp false using 2
  exact Prod.ext rfl h

/-- The points of the stack on the cylinder where its parts meet. -/
theorem mem_meetingPoints_of_outStack {Γ : OutGraph V W} {Φ : OutGraph W X} (hB' : IsListed B' W)
    {u : Cylinder} (hu : u ∈ (outStack Γ (turnedGraph Φ)).support) (h : u.2 = 1 / 2 ∨ u.2 = 1 / 8) :
    planeMap u ∈ meetingPoints B' := by
  rcases h with h | h
  · obtain ⟨p, hp, rfl⟩ := exists_of_mem_outStack Γ _ hu h
    exact planeMap_mem_meetingPoints hB' hp true
  · exact mem_meetingPoints_of_lowerGraph hB' ((outStack_near_lower Γ (turnedGraph Φ)
      (by linarith)).mem_support (G := (outStack Γ (turnedGraph Φ)).toColouredGraph) hu) h

/-- The vertices of the stack on the cylinder. -/
theorem outStack_vertex_notMem (Γ : OutGraph V W) (Φ : OutGraph W X)
    (v : Fin (outStack Γ (turnedGraph Φ)).numVertices) :
    ((outStack Γ (turnedGraph Φ)).vertex v).2 ≠ 1 / 2 ∧
      ((outStack Γ (turnedGraph Φ)).vertex v).2 ≠ 1 / 8 := by
  refine ⟨outStack_vertex_ne Γ _ v, fun h => ?_⟩
  obtain ⟨w, hw⟩ : _ ∈ range (heightMap squeezeDown ∘ (turnedGraph Φ).vertex) :=
    (outStack_near_lower Γ (turnedGraph Φ) (by linarith)).mem_range ⟨v, rfl⟩
  exact turnedGraph_vertex_ne Φ w (squeezeDown_eq ((congrArg Prod.snd hw).trans h))

theorem eq_of_stackRadius_eq {r : ℝ} (h : stackRadius r = 3 / 2 ∨ stackRadius r = 13 / 8) :
    r = 3 / 2 ∨ r = 7 / 4 :=
  h.imp (fun h => isRadiusChange_stackRadius.strictMono.injective
    (h.trans stackRadius_three_halves.symm)) fun h =>
      isRadiusChange_stackRadius.strictMono.injective (h.trans stackRadius_seven_quarters.symm)

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
theorem radialMap_mem_meetingPoints {w : ℂ} (h : ‖w‖ = 3 / 2 ∨ ‖w‖ = 7 / 4)
    (hw : ∃ i, annulusPoint (B.point i) (2 - ‖w‖) = w) :
    radialMap stackRadius w ∈ meetingPoints B := by
  obtain ⟨i, hi⟩ := hw
  rw [← hi, Canon.StringNet.radialMap_annulusPoint _ _ (by rcases h with h | h <;> norm_num [h]),
    sub_sub_cancel]
  rcases h with h | h
  · exact ⟨(i, true), by norm_num [h, stackRadius_three_halves]⟩
  · exact ⟨(i, false), by norm_num [h, stackRadius_seven_quarters]⟩

/-- The points of the stack on the plane annulus where its parts meet. -/
theorem mem_meetingPoints_of_movedStack {z : ℂ}
    (hz : z ∈ (closeData (movedStack G F).toGraphData).support) (h : ‖z‖ = 3 / 2 ∨ ‖z‖ = 13 / 8) :
    z ∈ meetingPoints B' := by
  rw [closeData_movedStack, support_mapData] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [norm_radialMap isRadiusChange_stackRadius] at h
  exact radialMap_mem_meetingPoints (eq_of_stackRadius_eq h)
    (exists_of_mem_planeStack G F (eq_of_stackRadius_eq h) hw)

omit [Preadditive C] in
/-- The vertices of the stack on the plane annulus. -/
theorem norm_movedStack_vertex (v : Fin (movedStack G F).numVertices) :
    ‖(movedStack G F).vertex v‖ ≠ 3 / 2 ∧ ‖(movedStack G F).vertex v‖ ≠ 13 / 8 := by
  have h : ‖(movedStack G F).vertex v‖ = stackRadius ‖(Canon.StringNet.stackGraph G F).vertex v‖ :=
    norm_radialMap isRadiusChange_stackRadius _
  have hv := norm_planeStack_vertex G F v
  rw [h]
  exact ⟨fun h => (eq_of_stackRadius_eq (.inl h)).elim hv.1 hv.2,
    fun h => (eq_of_stackRadius_eq (.inr h)).elim hv.1 hv.2⟩

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
theorem norm_meetingPoints {z : ℂ} (hz : z ∈ meetingPoints B) : ‖z‖ = 3 / 2 ∨ ‖z‖ = 13 / 8 := by
  obtain ⟨⟨i, _ | _⟩, rfl⟩ := hz <;> norm_num [Canon.StringNet.norm_annulusPoint]

/-- The points of the plane as points of the cylinder. -/
theorem exists_planeMap_eq {z : ℂ} (hz : z ≠ 0) :
    ∃ x : Cylinder, x.2 = 5 - 3 * ‖z‖ ∧ planeMap x = z := by
  have h0 : 2 / z ≠ 0 := div_ne_zero two_ne_zero hz
  have h := planeMap_polarPoint h0
  have hn := norm_planeMap (height_polarPoint h0)
  rw [div_div_cancel₀ two_ne_zero] at h
  rw [h] at hn
  exact ⟨_, by linarith, h⟩

/-- **The stacks of the two kinds are the same**, after a change of the radius. -/
theorem shows_movedStack (hB : IsListed B V) (hB' : IsListed B' W) (hB'' : IsListed B'' X)
    {Γ : OutGraph V W} {Φ : OutGraph W X} (hG : Shows Γ G) (hF : Shows Φ F) :
    Shows (outStack Γ (turnedGraph Φ)) (movedStack G F) := by
  obtain ⟨H, hH⟩ := exists_shows hB hB'' (outStack Γ (turnedGraph Φ))
  have hheight : ∀ u : Cylinder, u ∈ (outStack Γ (turnedGraph Φ)).support →
      ‖planeMap u‖ = (5 - u.2) / 3 := fun u hu =>
    norm_planeMap ((height_of_mem_out _ hu).1.2.trans_lt (by norm_num))
  refine AgreeOutside.trans hH (agreeOutside_close_of_near (F := meetingPoints B') (finite_range _)
    (fun z hz => ?_) (fun z hz => ?_) fun z hz hzB => ?_)
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw⟩ : H.vertex v ∈ range (planeMap ∘ (outStack Γ (turnedGraph Φ)).vertex) :=
      let ⟨w, hw, _⟩ := hH.2.2 (Fin.castAdd _ v) (notMem_empty _)
      ⟨w, hw.trans (Fin.append_left _ _ v)⟩
    have h := hheight _ (.inl ⟨w, rfl⟩)
    have hv := outStack_vertex_notMem Γ Φ w
    rw [show planeMap _ = H.vertex v from hw] at h
    rcases norm_meetingPoints hz with hz | hz <;> rw [hz] at h
    exacts [hv.1 (by linarith), hv.2 (by linarith)]
  · rintro ⟨v, rfl⟩
    exact (norm_meetingPoints hz).elim (norm_movedStack_vertex v).1 (norm_movedStack_vertex v).2
  by_cases hzA : z ∈ annulus
  · obtain ⟨x, hx', rfl⟩ := exists_planeMap_eq (norm_pos_iff.1 (one_pos.trans hzA.1))
    have hx : x.2 ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hzA.2], by linarith [hzA.1]⟩
    have h₀ := (AgreeNear.of_agreeOutside isClosed_empty hH (notMem_empty (planeMap x))).symm
    have off : x.2 = 1 / 2 ∨ x.2 = 1 / 8 → AgreeNear (planeMap x) (closeData H.toGraphData)
        (closeData (movedStack G F).toGraphData) := fun h => by
      have hn := norm_planeMap (x := x) (by linarith [hx.2])
      refine agreeNear_close_of_notMem (fun hx => hz ?_) fun hx => hz
        (mem_meetingPoints_of_movedStack hx (h.imp (fun h => ?_) fun h => ?_))
      · have hx := support_subset_of_occurs hH.2 hx
        rw [support_mapData] at hx
        obtain ⟨u, hu, hux⟩ := hx
        have h' := hheight u hu
        rw [hux, hn] at h'
        exact hux ▸ mem_meetingPoints_of_outStack hB' hu (h.imp (fun h => by linarith)
          fun h => by linarith)
      · rw [hn, h]
        norm_num
      · rw [hn, h]
        norm_num
    rcases lt_trichotomy x.2 (1 / 2) with h2 | h2 | h2
    · rcases lt_trichotomy x.2 (1 / 8) with h1 | h1 | h1
      · exact h₀.trans (agreeNear_stacks_lower Γ hF ⟨hx.1, h1⟩)
      · exact off (.inr h1)
      · exact h₀.trans (agreeNear_stacks_node Γ Φ hB' ⟨h1, h2⟩)
    · exact off (.inl h2)
    · exact h₀.trans (agreeNear_stacks_upper hG _ ⟨h2, hx.2⟩)
  · exact agreeNear_close_of_notMem (fun h => (support_close_annulus _ h).elim hzA hzB)
      fun h => (support_close_annulus _ h).elim hzA hzB

/-- **The stack of two graphs on the plane annulus** is that of the graphs on the cylinder, with the
upper legs of the second turned inwards. -/
theorem exists_shows_stack (k : Type w) [Field k] [Linear k C] (hB : IsListed B V)
    (hB' : IsListed B' W) (hB'' : IsListed B'' X) {Γ : OutGraph V W} {Φ : OutGraph W X}
    (hG : Shows Γ G) (hF : Shows Φ F) :
    ∃ H : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus
        (annulusValue B B''), Shows (outStack Γ (turnedGraph Φ)) H ∧
      Canon.StringNet.toSpace k _ _ _ H =
        Canon.StringNet.toSpace k _ _ _ (Canon.StringNet.stackGraph G F) :=
  ⟨movedStack G F, shows_movedStack hB hB' hB'' hG hF, Canon.StringNet.toSpace_mapRadial _ k
    isRadiusChange_stackRadius stackRadius_one stackRadius_two⟩

end Stack

end Links5.StringNet

end
