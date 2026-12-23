/-
Cut regions over skeletons: the triangulated lifts of a cut surface with their boundary labels.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Double
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.Combinatorics.FinePattern.RegionLevels
import Canon.Lemmas.Manifold3.Pattern.Skeleton

/-!
# Cut regions

A cut region of a skeleton is one triangulated region for all lifts of the cut surface, with the
edge of the tree for each vertex and a label for each position of the boundary: the parent face
there, or the line of the rim there if the rim runs inside the cusps and misses their sides.  The
faces of its fine pattern that touch one label form an arc on each surface.

## Main definitions and results

* `Manifold3.Pattern.CutRegion`.
* `Manifold3.Pattern.CutRegion.TouchAt`, `Manifold3.Pattern.CutRegion.reflTransGen_touch`.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

/-- An oriented edge or its reverse, by a side. -/
def sideEdge {V : Type} (e : V × V) (s : Bool) : V × V := if s then e.swap else e

@[simp] theorem sideEdge_false {V : Type} (e : V × V) : sideEdge e false = e := rfl

@[simp] theorem sideEdge_true {V : Type} (e : V × V) : sideEdge e true = e.swap := rfl

theorem sideEdge_not {V : Type} (e : V × V) (s : Bool) :
    sideEdge e (!s) = (sideEdge e s).swap := by cases s <;> simp

/-- The lifts of a cut surface over a skeleton: a triangulated region with an edge for each
vertex and a label for each position of the boundary, a parent face or one of the lines `L` of the
rim inside the cusps. -/
structure CutRegion {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {V : Type}
    [MulAction G V] (σ : Skeleton G D V) (L : Type) [MulAction G L] where
  /-- The lifted surfaces, triangulated. -/
  region : Region.{0, 0, 0} G Unit
  /-- The edge of the surface through a vertex, from its first side. -/
  plane : region.Vert → V × V
  /-- It is constant on simplices. -/
  isLevel : IsLevel region.faces plane
  /-- It moves with the vertex. -/
  plane_act : ∀ g a, plane (region.act g a) = g • plane a
  /-- It is an edge. -/
  adj_plane : ∀ a, σ.T.Adj (plane a).1 (plane a).2
  /-- An edge has one first side. -/
  plane_ne_swap : ∀ a c, plane a ≠ (plane c).swap
  /-- Every edge carries a triangle of a surface. -/
  exists_simplex : ∀ x y, σ.T.Adj x y →
    ∃ t ∈ region.faces, t.card = 3 ∧ ∃ a ∈ t, plane a = (x, y) ∨ plane a = (y, x)
  /-- Each surface is connected. -/
  connected : ∀ a c, plane a = plane c → Relation.ReflTransGen (EdgeRel region.faces) a c
  /-- The triangulation is closed under edges of triangles. -/
  closed : IsClosedComplex region.faces
  /-- Each surface is simply connected. -/
  simplyConnected : IsSimplyConnectedComplex.{0, 0} region.faces
  /-- The parent face at a position of the boundary, or the line of the rim in the cusps through
  it; between two positions it changes in the middle of their edge. -/
  label : region.Pos → F ⊕ L
  /-- It moves with the position. -/
  label_act : ∀ g y, label (region.actPos g y) = Sum.map (g • ·) (g • ·) (label y)
  /-- A parent face there is at both ends of the edge of the surface. -/
  mem_label : ∀ y u, label y = .inl u →
    u ∈ σ.S (plane (region.bd y)).1 ∧ u ∈ σ.S (plane (region.bd y)).2
  /-- A parent face at both ends of an edge lies along its surface. -/
  exists_label : ∀ {u x y}, σ.T.Adj x y → u ∈ σ.S x → u ∈ σ.S y →
    ∃ z, label z = .inl u ∧ (plane (region.bd z) = (x, y) ∨ plane (region.bd z) = (y, x))
  /-- Every line has a position. -/
  exists_line : ∀ l, ∃ y, label y = .inr l
  /-- A line is on one surface. -/
  plane_eq_of_line : ∀ {y z l}, label y = .inr l → label z = .inr l →
    plane (region.bd y) = plane (region.bd z)
  /-- On one surface the positions with one label follow each other. -/
  connected_label : ∀ y z, label y = label z → plane (region.bd y) = plane (region.bd z) →
    Relation.ReflTransGen
      (fun a c => label c = label a ∧ (c = region.next a ∨ a = region.next c)) y z
  /-- Adjacent parent faces along one surface follow each other somewhere. -/
  exists_change : ∀ y z u v, label y = .inl u → label z = .inl v → D.Adj u v →
    plane (region.bd y) = plane (region.bd z) → ∃ w, plane (region.bd w) = plane (region.bd y) ∧
      ((label w = .inl u ∧ label (region.next w) = .inl v) ∨
        (label w = .inl v ∧ label (region.next w) = .inl u))
  /-- The orientation of the surfaces. -/
  positive : region.Vert → region.Vert → region.Vert → Prop
  /-- It is an orientation. -/
  isOrientation : IsOrientation region.faces positive
  /-- It is invariant. -/
  positive_act : ∀ g {a b c}, positive a b c →
    positive (region.act g a) (region.act g b) (region.act g c)
  /-- The chosen ideal vertices. -/
  ideal : Set (Sym2 region.Face)
  /-- At most one in each triangle. -/
  sparse : IsSparse ideal
  /-- They are invariant. -/
  ideal_act : ∀ g : G, ∀ e ∈ ideal, e.map (region.faceHom g) ∈ ideal
  /-- Finitely many lifted vertices up to the group. -/
  finite_vert : ∃ E : Finset region.Vert, ∀ a, ∃ g : G, region.act g a ∈ E
  /-- Finitely many lifted simplices up to the group. -/
  finite_simplex : ∃ E : Finset (Finset region.Vert), ∀ s ∈ region.faces,
    ∃ g : G, s.image (region.act g) ∈ E

namespace CutRegion

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The pattern on one side: the fine pattern without the chosen ideal edges. -/
abbrev faceGraph : SimpleGraph S.region.Face :=
  S.region.fineRegion.graph.deleteEdges S.ideal

/-- A face of the fine pattern touches a label. -/
def TouchAt (t : F ⊕ L) (p : S.region.Face) : Prop :=
  Touches S.region.faceBoundary (doublePerm S.region.fineRegion.next)
    (S.region.faceLabel S.label) p t

/-- A face of the fine pattern lies on the surface of some vertex. -/
theorem exists_plane_eq (p : S.region.Face) : ∃ a, S.region.faceLevel S.plane p = S.plane a := by
  obtain ⟨q, hq⟩ := fineLevel_mem_range (isLevel_fineLevel (isLevel_fineLevel S.isLevel)) p
  obtain ⟨r, hr⟩ := fineLevel_mem_range (isLevel_fineLevel S.isLevel) q
  obtain ⟨a, ha⟩ := fineLevel_mem_range S.isLevel r
  exact ⟨a, hq.symm.trans (hr.symm.trans ha.symm)⟩

/-- The label of an edge of the subdivided boundary is that of a position on the same surface. -/
theorem exists_faceLabel_eq (x : S.region.fineRegion.Pos × Bool) :
    ∃ y, S.region.faceLabel S.label x = S.label y ∧
      S.region.faceLevel S.plane (S.region.faceBoundary x) = S.plane (S.region.bd y) := by
  obtain ⟨⟨⟨y, _ | _⟩, c⟩, d⟩ := x
  · exact ⟨y, rfl, S.region.faceLevel_faceBoundary S.isLevel _⟩
  · refine ⟨S.region.next y, rfl, (S.region.faceLevel_faceBoundary S.isLevel _).trans ?_⟩
    exact S.isLevel _ (S.region.isBoundary.edge_mem y) _ (by simp) _ (by simp)

/-- A touched label is that of a position on the surface of the face. -/
theorem exists_position_of_touch {t : F ⊕ L} {p : S.region.Face} (h : S.TouchAt t p) :
    ∃ y, S.label y = t ∧ S.region.faceLevel S.plane p = S.plane (S.region.bd y) := by
  obtain ⟨x, hx, h⟩ := h
  have hadj : S.region.fineRegion.graph.Adj (S.region.faceBoundary x)
      (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) :=
    ((isInducedBoundary_fine S.region.fineRegion.isBoundary).adj_iff _ _).2 (.inl rfl)
  rw [← hx]
  rcases h with rfl | rfl
  · obtain ⟨y, hy, hl⟩ := S.exists_faceLabel_eq x
    exact ⟨y, hy.symm, (S.region.faceLevel_eq_of_adj S.isLevel hadj).symm.trans hl⟩
  · obtain ⟨y, hy, hl⟩ := S.exists_faceLabel_eq _
    exact ⟨y, hy.symm, hl⟩

/-- The label of the subdivided boundary moves with the position. -/
theorem faceLabel_map (g : G) (x : S.region.fineRegion.Pos × Bool) :
    S.region.faceLabel S.label (S.region.fineRegion.actDouble g x) =
      Sum.map (g • ·) (g • ·) (S.region.faceLabel S.label x) := by
  obtain ⟨⟨⟨y, _ | _⟩, c⟩, d⟩ := x
  · exact S.label_act g y
  · exact (congrArg S.label (S.region.actPos_next g y).symm).trans
      (S.label_act g (S.region.next y))

/-- The subdivided boundary moves with the position. -/
theorem faceBoundary_map (g : G) (x : S.region.fineRegion.Pos × Bool) :
    S.region.faceBoundary (S.region.fineRegion.actDouble g x) =
      S.region.faceHom g (S.region.faceBoundary x) :=
  S.region.subdivide.subdivide.subdivide.bd_actPos g x

/-- The action commutes with the successor of the subdivided boundary. -/
theorem actDouble_next (g : G) (x : S.region.fineRegion.Pos × Bool) :
    S.region.fineRegion.actDouble g (doublePerm S.region.fineRegion.next x) =
      doublePerm S.region.fineRegion.next (S.region.fineRegion.actDouble g x) :=
  S.region.subdivide.subdivide.subdivide.actPos_next g x

/-- Touching is invariant. -/
theorem touchAt_smul (g : G) {t : F ⊕ L} {p : S.region.Face} (h : S.TouchAt t p) :
    S.TouchAt (Sum.map (g • ·) (g • ·) t) (S.region.faceHom g p) := by
  obtain ⟨x, hx, ht⟩ := h
  refine ⟨S.region.fineRegion.actDouble g x, ?_, ?_⟩
  · rw [← S.actDouble_next, S.faceBoundary_map, hx]
  · rw [← S.actDouble_next, S.faceLabel_map, S.faceLabel_map]
    exact ht.imp (congrArg _) (congrArg _)

/-- Consecutive faces on the boundary are adjacent. -/
theorem adj_faceBoundary_next (x : S.region.fineRegion.Pos × Bool) :
    S.faceGraph.Adj (S.region.faceBoundary x)
      (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) := by
  refine SimpleGraph.deleteEdges_adj.2
    ⟨((isInducedBoundary_fine S.region.fineRegion.isBoundary).adj_iff _ _).2 (.inl rfl),
      fun h => ?_⟩
  obtain ⟨p, q, t, a, c, e, hp, hq, -⟩ := S.sparse.1 _ h
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.region.faceBoundary_ne_inner x _ _ hp
  · exact S.region.faceBoundary_ne_inner x _ _ hq

/-- A step inside the faces that touch a label. -/
def TouchStep (t : F ⊕ L) (p q : S.region.Face) : Prop :=
  S.faceGraph.Adj p q ∧ S.TouchAt t p ∧ S.TouchAt t q

/-- The two ends of a subdivided boundary edge are joined among the faces that touch its label. -/
theorem touchStep_faceBoundary {t : F ⊕ L} {x : S.region.fineRegion.Pos × Bool}
    (ht : S.region.faceLabel S.label x = t) :
    S.TouchStep t (S.region.faceBoundary x)
      (S.region.faceBoundary (doublePerm S.region.fineRegion.next x)) :=
  ⟨S.adj_faceBoundary_next x,
    ⟨(doublePerm S.region.fineRegion.next).symm x, by simp, .inr (by simp [ht])⟩,
    ⟨x, rfl, .inl ht.symm⟩⟩

/-- The face at a position of the boundary. -/
def positionFace (y : S.region.Pos) : S.region.Face :=
  S.region.faceBoundary (((y, false), false), false)

/-- The face at a position is on the surface there. -/
theorem faceLevel_positionFace (y : S.region.Pos) :
    S.region.faceLevel S.plane (S.positionFace y) = S.plane (S.region.bd y) :=
  S.region.faceLevel_faceBoundary S.isLevel (((y, false), false), false)

/-- The face at a position touches the label there. -/
theorem touchAt_positionFace (y : S.region.Pos) : S.TouchAt (S.label y) (S.positionFace y) :=
  (S.touchStep_faceBoundary (x := (((y, false), false), false)) rfl).2.1

/-- The faces that touch a label are joined to the faces at its positions. -/
theorem exists_reflTransGen_touch {t : F ⊕ L} {p : S.region.Face} (h : S.TouchAt t p) :
    ∃ y, S.label y = t ∧ Relation.ReflTransGen (S.TouchStep t) (S.positionFace y) p := by
  have before : ∀ {y : S.region.Pos}, S.label y = t → ∀ c d,
      Relation.ReflTransGen (S.TouchStep t) (S.positionFace y)
        (S.region.faceBoundary (((y, false), c), d)) := by
    intro y hy c d
    have s₀ : S.TouchStep t (S.positionFace y) (S.region.faceBoundary (((y, false), false), true)) :=
      S.touchStep_faceBoundary (x := (((y, false), false), false)) hy
    have s₁ : S.TouchStep t (S.region.faceBoundary (((y, false), false), true))
        (S.region.faceBoundary (((y, false), true), false)) :=
      S.touchStep_faceBoundary (x := (((y, false), false), true)) hy
    have s₂ : S.TouchStep t (S.region.faceBoundary (((y, false), true), false))
        (S.region.faceBoundary (((y, false), true), true)) :=
      S.touchStep_faceBoundary (x := (((y, false), true), false)) hy
    cases c <;> cases d
    · exact .refl
    · exact .single s₀
    · exact (Relation.ReflTransGen.single s₀).tail s₁
    · exact ((Relation.ReflTransGen.single s₀).tail s₁).tail s₂
  have symm : ∀ {a c}, S.TouchStep t a c → S.TouchStep t c a :=
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
  have after : ∀ {y : S.region.Pos}, S.label (S.region.next y) = t → ∀ c d,
      Relation.ReflTransGen (S.TouchStep t) (S.positionFace (S.region.next y))
        (S.region.faceBoundary (((y, true), c), d)) := by
    intro y hy c d
    have t₃ : S.TouchStep t (S.positionFace (S.region.next y))
        (S.region.faceBoundary (((y, true), true), true)) :=
      symm (S.touchStep_faceBoundary (x := (((y, true), true), true)) hy)
    have t₂ : S.TouchStep t (S.region.faceBoundary (((y, true), true), true))
        (S.region.faceBoundary (((y, true), true), false)) :=
      symm (S.touchStep_faceBoundary (x := (((y, true), true), false)) hy)
    have t₁ : S.TouchStep t (S.region.faceBoundary (((y, true), true), false))
        (S.region.faceBoundary (((y, true), false), true)) :=
      symm (S.touchStep_faceBoundary (x := (((y, true), false), true)) hy)
    have t₀ : S.TouchStep t (S.region.faceBoundary (((y, true), false), true))
        (S.region.faceBoundary (((y, true), false), false)) :=
      symm (S.touchStep_faceBoundary (x := (((y, true), false), false)) hy)
    cases c <;> cases d
    · exact (((Relation.ReflTransGen.single t₃).tail t₂).tail t₁).tail t₀
    · exact ((Relation.ReflTransGen.single t₃).tail t₂).tail t₁
    · exact (Relation.ReflTransGen.single t₃).tail t₂
    · exact .single t₃
  have main : ∀ z : S.region.fineRegion.Pos × Bool, S.region.faceLabel S.label z = t →
      ∃ y, S.label y = t ∧
        Relation.ReflTransGen (S.TouchStep t) (S.positionFace y) (S.region.faceBoundary z) := by
    rintro ⟨⟨⟨y, _ | _⟩, c⟩, d⟩ hz
    · exact ⟨y, hz, before hz c d⟩
    · exact ⟨_, hz, after hz c d⟩
  obtain ⟨x, hx, ht | ht⟩ := h
  · obtain ⟨y, hy, hr⟩ := main x ht.symm
    have hs := S.touchStep_faceBoundary ht.symm
    rw [hx] at hs
    exact ⟨y, hy, hr.tail hs⟩
  · obtain ⟨y, hy, hr⟩ := main _ ht.symm
    rw [hx] at hr
    exact ⟨y, hy, hr⟩

/-- **The faces on one surface that touch one label form an arc.** -/
theorem reflTransGen_touch {t : F ⊕ L} {p q : S.region.Face} (hp : S.TouchAt t p)
    (hq : S.TouchAt t q) (hlev : S.region.faceLevel S.plane p = S.region.faceLevel S.plane q) :
    Relation.ReflTransGen (S.TouchStep t) p q := by
  have : Std.Symm (S.TouchStep t) := ⟨fun a c h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  obtain ⟨y, hy, hyp⟩ := S.exists_reflTransGen_touch hp
  obtain ⟨z, hz, hzq⟩ := S.exists_reflTransGen_touch hq
  have level : ∀ {a c}, Relation.ReflTransGen (S.TouchStep t) a c →
      S.region.faceLevel S.plane a = S.region.faceLevel S.plane c := by
    intro a c h
    induction h with
    | refl => rfl
    | tail _ h' ih =>
      exact ih.trans
        (S.region.faceLevel_eq_of_adj S.isLevel (SimpleGraph.deleteEdges_le _ h'.1))
  have hyz : S.plane (S.region.bd y) = S.plane (S.region.bd z) := by
    rw [← S.faceLevel_positionFace, ← S.faceLevel_positionFace, level hyp, level hzq, hlev]
  have step : ∀ {w}, S.label w = t → S.label (S.region.next w) = t →
      Relation.ReflTransGen (S.TouchStep t) (S.positionFace w)
        (S.positionFace (S.region.next w)) := by
    intro w hw hw'
    have chain : ∀ (n : ℕ) (x : S.region.fineRegion.Pos × Bool),
        (∀ i < n, S.region.faceLabel S.label
          ((⇑(doublePerm S.region.fineRegion.next))^[i] x) = t) →
        Relation.ReflTransGen (S.TouchStep t) (S.region.faceBoundary x)
          (S.region.faceBoundary ((⇑(doublePerm S.region.fineRegion.next))^[n] x)) := by
      intro n x
      induction n with
      | zero => exact fun _ => .refl
      | succ n ih =>
        intro hi
        rw [Function.iterate_succ_apply']
        exact (ih fun i h => hi i (h.trans n.lt_succ_self)).tail
          (S.touchStep_faceBoundary (hi n n.lt_succ_self))
    refine chain 8 (((w, false), false), false) fun i hi => ?_
    interval_cases i <;> first | exact hw | exact hw'
  have walk : ∀ {w}, Relation.ReflTransGen
      (fun a c => S.label c = S.label a ∧ (c = S.region.next a ∨ a = S.region.next c)) y w →
      S.label w = t ∧
        Relation.ReflTransGen (S.TouchStep t) (S.positionFace y) (S.positionFace w) := by
    intro w h
    induction h with
    | refl => exact ⟨hy, .refl⟩
    | tail _ h' ih =>
      obtain ⟨hl, hh⟩ := h'
      refine ⟨hl.trans ih.1, ih.2.trans ?_⟩
      rcases hh with rfl | rfl
      · exact step ih.1 (hl.trans ih.1)
      · exact Relation.ReflTransGen.stdSymm.symm _ _ (step (hl.trans ih.1) ih.1)
  exact ((Relation.ReflTransGen.stdSymm.symm _ _ hyp).trans
    (walk (S.connected_label y z (hy.trans hz.symm) hyz)).2).trans hzq

/-- Finitely many positions on the subdivided boundary up to the group. -/
theorem exists_orbit_position :
    ∃ E : Finset (S.region.fineRegion.Pos × Bool),
      ∀ x, ∃ g : G, S.region.fineRegion.actDouble g x ∈ E := by
  classical
  obtain ⟨E₀, hE₀⟩ := S.finite_vert
  obtain ⟨E₁, hE₁⟩ := S.finite_simplex
  obtain ⟨⟨E, hE⟩, -⟩ := S.region.exists_orbit_faces hE₀ hE₁
  refine ⟨E.preimage S.region.faceBoundary
    (fineBoundary_injective S.region.fineRegion.isBoundary).injOn, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hE (S.region.faceBoundary x)
  exact ⟨g, Finset.mem_preimage.2 (by rwa [S.faceBoundary_map])⟩

/-- Finitely many touching pairs up to the group. -/
theorem finite_touchAt : ∃ E : Finset ((F ⊕ L) × S.region.Face), ∀ t p, S.TouchAt t p →
    ∃ g : G, (Sum.map (g • ·) (g • ·) t, S.region.faceHom g p) ∈ E := by
  classical
  obtain ⟨EX, hEX⟩ := S.exists_orbit_position
  let σ' := doublePerm S.region.fineRegion.next
  let l := S.region.faceLabel S.label
  refine ⟨EX.biUnion fun x =>
    {(l x, S.region.faceBoundary (σ' x)), (l (σ' x), S.region.faceBoundary (σ' x))}, ?_⟩
  rintro t p ⟨x, rfl, ht⟩
  obtain ⟨g, hg⟩ := hEX x
  refine ⟨g, Finset.mem_biUnion.2 ⟨_, hg, ?_⟩⟩
  have hn : S.region.faceHom g (S.region.faceBoundary (σ' x)) =
      S.region.faceBoundary (σ' (S.region.fineRegion.actDouble g x)) := by
    rw [← S.actDouble_next, S.faceBoundary_map]
  refine Finset.mem_insert.2 (ht.imp (fun e => Prod.ext ?_ hn)
    fun e => Finset.mem_singleton.2 (Prod.ext ?_ hn))
  · exact (congrArg (Sum.map (g • ·) (g • ·)) e).trans (S.faceLabel_map g x).symm
  · exact (congrArg (Sum.map (g • ·) (g • ·)) e).trans ((S.faceLabel_map g _).symm.trans
      (congrArg _ (S.actDouble_next g x)))

end CutRegion

end Manifold3.Pattern

end
