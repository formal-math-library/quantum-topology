/-
Turned legs of a stack.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.HeightChange
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OutStack
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Turn

/-!
# Turned legs of a stack

The upper legs of a graph whose legs all run out of the annulus can be turned before or after a
graph on the annulus is put below it. The two results differ by a change of the height.

## Main definitions

* `Links5.StringNet.CrossesAt`: a graph meets a height in finitely many points of edges.

## Main results

* `Links5.StringNet.agreeOutside_of_crossesAt`: such heights do not matter for agreement.
* `Links5.StringNet.mk_turnedGraph_outStack`: turns commute with stacks.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D E : GraphData C Cylinder} {a : ℝ}

/-! ### Heights that a graph crosses -/

/-- A graph meets a height in finitely many points of edges. -/
def CrossesAt (a : ℝ) (D : GraphData C Cylinder) : Prop :=
  (∀ v, (D.vertex v).2 ≠ a) ∧ {x ∈ D.support | x.2 = a}.Finite

namespace CrossesAt

theorem of_points (h : ∀ v, (D.vertex v).2 ≠ a) (P : List (ℝ × C))
    (h' : ∀ {x : Cylinder}, x ∈ D.support → x.2 = a → ∃ p ∈ P, x = proj ⟨p.1, a⟩) :
    CrossesAt a D :=
  ⟨h, ((List.finite_toSet P).image fun p => proj ⟨p.1, a⟩).subset fun _ hx =>
    let ⟨p, hp, e⟩ := h' hx.1 hx.2
    ⟨p, hp, e.symm⟩⟩

theorem mapHeight (h : CrossesAt a D) (f : ℝ ≃o ℝ) :
    CrossesAt (f a) (mapData (heightMap f) D) := by
  refine ⟨fun v => f.injective.ne (h.1 v), (h.2.image (heightMap f)).subset ?_⟩
  rw [support_mapData]
  rintro _ ⟨⟨x, hx, rfl⟩, h⟩
  exact ⟨x, ⟨hx, f.injective h⟩, rfl⟩

theorem of_agreeNear {G G' : ColouredGraph C orientation (univ : Set Cylinder)}
    (h : CrossesAt a G'.toGraphData)
    (hG : ∀ x : Cylinder, x.2 = a → AgreeNear x G.toGraphData G'.toGraphData) :
    CrossesAt a G.toGraphData := by
  refine ⟨fun v hv => ?_, h.2.subset fun x hx => ⟨(hG x hx.2).mem_support hx.1, hx.2⟩⟩
  obtain ⟨w, hw⟩ := (hG _ hv).mem_range ⟨v, rfl⟩
  exact h.1 w (hw ▸ hv)

end CrossesAt

/-- **Graphs that agree near all points agree**, and finitely many heights that both graphs cross do
not matter. -/
theorem agreeOutside_of_crossesAt (G G' : ColouredGraph C orientation (univ : Set Cylinder))
    {A : Set ℝ} (hA : A.Finite)
    (h : ∀ a ∈ A, CrossesAt a G.toGraphData ∧ CrossesAt a G'.toGraphData)
    (hG : ∀ x : Cylinder, x.2 ∉ A → AgreeNear x G.toGraphData G'.toGraphData) :
    G.AgreeOutside G'.toGraphData ∅ := by
  refine agreeOutside_of_near G G' (hA.biUnion fun a ha => (h a ha).1.2.union (h a ha).2.2)
    (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · rintro ⟨v, rfl⟩
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    exact (h a ha).1.1 v (hx.elim And.right And.right)
  · rintro ⟨v, rfl⟩
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    exact (h a ha).2.1 v (hx.elim And.right And.right)
  · by_cases hxA : x.2 ∈ A
    · exact agreeNear_of_notMem G G' (fun h => hx (mem_iUnion₂.2 ⟨_, hxA, .inl ⟨h, rfl⟩⟩))
        fun h => hx (mem_iUnion₂.2 ⟨_, hxA, .inr ⟨h, rfl⟩⟩)
    · exact hG x hxA

/-! ### The change of the height -/

/-- The change of the height that carries the turn of a stack to the stack of a turn. -/
def turnShift : ℝ ≃o ℝ :=
  minIso squeezeDown.symm (minIso (OrderIso.addRight (9 / 16)) squeezeUp)

theorem turnShift_apply (y : ℝ) :
    turnShift y = min (max y (4 * y)) (min (y + 9 / 16) (max y ((y + 3) / 4))) :=
  rfl

theorem hasPieces_turnShift : HasPieces (0 < ·) turnShift :=
  .min (.max (.of_affine (α := 1) (β := 0) one_pos fun y => by ring)
    (.of_affine (α := 4) (β := 0) four_pos fun y => by ring))
    (.min (.of_affine (α := 1) (β := 9 / 16) one_pos fun y => by rw [one_mul]; rfl)
      isCollarChange_squeezeUp.hasPieces)

/-- A graph agrees with another one after a change of the height if near a point both come from one
graph. -/
theorem agreeNear_of_eventuallyEq (G : ColouredGraph C orientation (univ : Set Cylinder))
    {f p q : ℝ ≃o ℝ} {z : Cylinder} (h : p.trans f =ᶠ[𝓝 z.2] q)
    (hD : AgreeNear (heightMap p z) D (mapData (heightMap p) G.toGraphData))
    (hE : AgreeNear (heightMap q z) E (mapData (heightMap q) G.toGraphData)) :
    AgreeNear (heightMap q z) (mapData (heightMap f) D) E := by
  have h' := hD.mapHeight f
  rw [show heightMap f (heightMap p z) = heightMap q z from Prod.ext rfl h.self_of_nhds] at h'
  exact h'.trans ((agreeNear_heightMap G h).trans hE.symm)

variable [Preadditive C] [PivotalCategoryB C] {V W X : CircleValue C}

/-- The change of the height carries the turn of a stack to the stack of a turn near all points off
the heights at which legs are joined. -/
theorem agreeNear_turnShift (G : OutGraph V W) (N : AnnulusGraph W X) {x : Cylinder}
    (h1 : x.2 ≠ 1 / 2) (h2 : x.2 ≠ 7 / 8) : AgreeNear x
      (mapData (heightMap turnShift) (turnedGraph (outStack G N)).toGraphData)
      (stackGraph (turnedGraph G) N).toGraphData := by
  rcases lt_or_gt_of_ne h1 with h | h
  · obtain ⟨z, rfl⟩ := (heightMap squeezeDown).surjective x
    have hz : z.2 < 2 := squeezeDown.lt_iff_lt.1 (h.trans_eq (by grind [squeezeDown_apply]))
    refine agreeNear_of_eventuallyEq N.toColouredGraph (p := squeezeDown.trans squeezeDown)
      ((eventually_lt_nhds hz).mono fun y hy => ?_)
      ((turnedGraph_near_lower _ ((min_le_left _ _).trans_lt h)).trans
        ((outStack_near_lower G N h).mapHeight squeezeDown)) (stackGraph_near_lower _ N h)
    grind [OrderIso.trans_apply, turnShift_apply, squeezeDown_apply]
  obtain ⟨z, rfl⟩ := (heightMap squeezeUp).surjective x
  rcases lt_or_gt_of_ne h2 with h' | h'
  · obtain ⟨z, rfl⟩ := (heightMap squeezeDown).surjective z
    have e1 : squeezeUp (squeezeDown (-1)) = 1 / 2 := by grind [squeezeDown_apply, squeezeUp_apply]
    have e2 : squeezeUp (squeezeDown 2) = 7 / 8 := by grind [squeezeDown_apply, squeezeUp_apply]
    have hz : z.2 ∈ Ioo (-1 : ℝ) 2 :=
      ⟨(squeezeDown.trans squeezeUp).lt_iff_lt.1 (e1.trans_lt h),
        (squeezeDown.trans squeezeUp).lt_iff_lt.1 (h'.trans_eq e2.symm)⟩
    refine agreeNear_of_eventuallyEq G.toColouredGraph (p := squeezeUp.trans squeezeDown)
      (q := squeezeDown.trans squeezeUp) ((isOpen_Ioo.eventually_mem hz).mono fun y hy => ?_)
      ((turnedGraph_near_lower _ ?_).trans
        ((outStack_near_upper G N (x := heightMap squeezeUp z) ?_).mapHeight squeezeDown))
      ((stackGraph_near_upper _ N h).trans
        ((turnedGraph_near_lower G (x := heightMap squeezeDown z) ?_).mapHeight squeezeUp))
    · grind [OrderIso.trans_apply, turnShift_apply, squeezeDown_apply, squeezeUp_apply]
    · change squeezeDown (squeezeUp z.2) < 1 / 2
      grind [squeezeDown_apply, squeezeUp_apply]
    · change 1 / 2 < squeezeUp z.2
      grind [squeezeUp_apply]
    · change squeezeDown z.2 < 1 / 2
      grind [squeezeDown_apply]
  · have e : squeezeUp (1 / 2) = 7 / 8 := by grind [squeezeUp_apply]
    have hz : 1 / 2 < z.2 := squeezeUp.lt_iff_lt.1 (e.trans_lt h')
    refine agreeNear_of_eventuallyEq (turnGraph V) (p := .refl ℝ)
      ((eventually_gt_nhds hz).mono fun y hy => ?_) (turnedGraph_near_upper _ hz)
      ((stackGraph_near_upper _ N h).trans ((turnedGraph_near_upper G hz).mapHeight squeezeUp))
    grind [OrderIso.trans_apply, OrderIso.refl_apply, turnShift_apply, squeezeUp_apply]

variable (k : Type w) [Field k] [Linear k C]

/-- **Turns commute with stacks.** -/
theorem mk_turnedGraph_outStack (hC : IsUnitCentral C) (G : OutGraph V W) (N : AnnulusGraph W X) :
    SpaceWithLegs.mk k (turnedGraph (outStack G N)) =
      SpaceWithLegs.mk k (stackGraph (turnedGraph G) N) := by
  have hT : ∀ {W} (G : OutGraph V W), CrossesAt (1 / 2) (turnedGraph G).toGraphData := fun G =>
    .of_points (turnedGraph_vertex_ne G) V.points (exists_of_mem_turnedGraph G)
  have e1 : squeezeDown (1 / 2) = 1 / 8 := by grind [squeezeDown_apply]
  have e2 : squeezeUp (1 / 2) = 7 / 8 := by grind [squeezeUp_apply]
  have e3 : turnShift (1 / 8) = 1 / 2 := by grind [turnShift_apply]
  have e4 : turnShift (1 / 2) = 7 / 8 := by grind [turnShift_apply]
  refine mk_eq_of_heightMap hC hasPieces_turnShift (fun y hy => by grind [turnShift_apply])
    (fun y => by grind [turnShift_apply]) (agreeOutside_of_crossesAt (imageGraph
      (isSurfaceEmbedding_heightMap hasPieces_turnShift) (mapsTo_univ _ univ)
        (turnedGraph (outStack G N)).toColouredGraph) (stackGraph (turnedGraph G) N).toColouredGraph
          (A := {1 / 2, 7 / 8}) (toFinite _) ?_ fun x hx => ?_)
  · rintro a (rfl | rfl)
    · have h := (CrossesAt.of_points (outStack_vertex_ne G N) W.points
        (exists_of_mem_outStack G N)).mapHeight squeezeDown
      rw [e1] at h
      exact ⟨e3 ▸ (CrossesAt.of_agreeNear (G := (turnedGraph (outStack G N)).toColouredGraph)
        (G' := lowerOut (outStack G N)) h fun x hx =>
          turnedGraph_near_lower _ (by rw [hx]; norm_num)).mapHeight turnShift,
        .of_points (stackGraph_vertex_ne _ N) W.points (exists_of_mem_stackGraph _ N)⟩
    · exact ⟨e4 ▸ (hT (outStack G N)).mapHeight turnShift, .of_agreeNear
        (G' := upperGraph (turnedGraph G)) (e2 ▸ (hT G).mapHeight squeezeUp) fun x hx =>
          stackGraph_near_upper _ N (by rw [hx]; norm_num)⟩
  · exact agreeNear_turnShift G N (fun h => hx (.inl h)) fun h => hx (.inr h)

end Links5.StringNet

end
