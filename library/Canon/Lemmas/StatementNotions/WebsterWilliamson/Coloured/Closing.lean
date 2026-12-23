import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.OpenWeb
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RaiseNaturality

/-!
# Closing webs

If two edges of an open web are identified, whose strands have the colour one, then the group of the
new web is the part of the old one where the characters of the strands of the two edges agree. The
quotient stack does not change otherwise.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsClosing`: maps from the part of a quotient stack where
  characters agree.
* `WebsterWilliamson.QuotientStack.IsOverOpenWeb`: affine bundles over open webs.
* `WebsterWilliamson.Web.Hom.IsClosing`: maps of webs that identify two edges.
* `WebsterWilliamson.Web.Move.Hom.IsClosing`: two edges are identified before and after an index is
  moved to another strand.

## Main results

* `WebsterWilliamson.Web.Hom.IsClosing.map`: the map of the quotient stacks.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

namespace QuotientStack

variable {k : Type} [CommRing k] {U S : QuotientStack k}

/-- The source of the map is the part of the target where two families of characters agree: the
group is the subgroup where they agree, and the space does not change. The quotients of the
characters are a surjective map to a torus. -/
structure Map.IsClosing (φ : Map U S) (χ χ' : Fin N → Character S) : Prop where
  bijective_onPoints (A : Type) [CommRing A] [Algebra k A] :
    Function.Bijective (φ.onPoints (A := A))
  injective_onGroup (A : Type) [CommRing A] [Algebra k A] : Function.Injective (φ.onGroup A)
  mem_range_iff (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) :
    g ∈ (φ.onGroup A).range ↔ ∀ s, (χ s).value A g = (χ' s).value A g
  exists_value_eq (A : Type) [CommRing A] [Algebra k A] (t : Fin N → Aˣ) :
    ∃ g : S.Group A, ∀ s, (χ s).value A g = t s * (χ' s).value A g

theorem Map.IsClosing.congr {φ : Map U S} {χ χ' ξ ξ' : Fin N → Character S}
    (h : φ.IsClosing χ χ') (hχ : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (χ s).value A g = (ξ s).value A g)
    (hχ' : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (χ' s).value A g = (ξ' s).value A g) : φ.IsClosing ξ ξ' where
  bijective_onPoints := h.bijective_onPoints
  injective_onGroup := h.injective_onGroup
  mem_range_iff A _ _ g := by simp only [h.mem_range_iff, hχ, hχ']
  exists_value_eq A _ _ t := by simpa only [hχ, hχ'] using h.exists_value_eq A t

/-- Open parts of quotient stacks where characters agree. -/
theorem Map.IsClosing.restrict {φ : Map U S} {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ')
    {O : OpenPart U} {P : OpenPart S}
    (hO : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ O.1 A, φ.onPoints x ∈ P.1 A)
    (hP : ∀ (A : Type) [CommRing A] [Algebra k A] (x), φ.onPoints x ∈ P.1 A → x ∈ O.1 A) :
    (φ.restrict hO).IsClosing (fun s ↦ (χ s).pullback P.inclusion)
      fun s ↦ (χ' s).pullback P.inclusion where
  bijective_onPoints A _ _ := by
    refine ⟨fun x y hxy ↦ Subtype.ext ((h.bijective_onPoints A).1 congr(($hxy).1)), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (h.bijective_onPoints A).2 y.1
    exact ⟨⟨x, hP A x (hx ▸ y.2)⟩, Subtype.ext hx⟩
  injective_onGroup := h.injective_onGroup
  mem_range_iff := h.mem_range_iff
  exists_value_eq := h.exists_value_eq

/-- The quotient stack is an affine bundle over the one of an open web. So the Frobenius
automorphism acts on its cohomology by scalars. -/
def IsOverOpenWeb (S : QuotientStack k) : Prop :=
  ∃ (M : ℕ) (W : Web M) (_ : Finite W.Vertex) (_ : Finite W.Edge) (ι : Type) (_ : Finite ι)
    (φ : Map S (W.stack k)), W.IsOpen ∧ φ.IsAffineBundle ι

end QuotientStack

namespace Web

variable {W : Web N} [hv : Finite W.Vertex] [he : Finite W.Edge] (hW : W.IsOpen)

include hW

theorem IsOpen.isOverOpenWeb (k : Type) [CommRing k] : (W.stack k).IsOverOpenWeb := by
  let f : W.Hom W := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ id, fun _ _ _ ↦ id⟩
  have hf : (f.map k).IsEquivalence := f.isEquivalence_map_of_bijective k Function.bijective_id
    Function.bijective_id (fun _ _ _ ↦ id) fun _ _ _ ↦ id
  exact ⟨N, W, hv, he, Empty, inferInstance, f.map k, hW, hf.isAffineBundle⟩

theorem Pivot.isOverOpenWeb_cell (p : W.Pivot) (k : Type) [Field k] :
    (p.cell k).IsOverOpenWeb :=
  ⟨N, p.web, hv, he, _, inferInstance, p.elimination k, ⟨hW.injective_right, hW.exists_lt⟩,
    p.isAffineBundle_elimination k⟩

end Web

namespace Web.Hom

variable {V W : Web N}

/-- A map of webs that identifies two edges whose strands have the colour one, and changes nothing
else. -/
structure IsClosing (f : V.Hom W) (x₀ x₁ : W.Edge) : Prop where
  bijective_vertex : Function.Bijective f.vertex
  surjective_edge : Function.Surjective f.edge
  vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → V.vertex (f.vertex a) i = V.vertex (f.vertex a) j
  edge_eq (x : W.Edge) (i j : Fin N) :
    W.edge x i = W.edge x j → V.edge (f.edge x) i = V.edge (f.edge x) j
  ne : x₀ ≠ x₁
  edge_eq_iff (x y : W.Edge) : f.edge x = f.edge y ↔ x = y ∨ x = x₀ ∧ y = x₁ ∨ x = x₁ ∧ y = x₀
  injective_left : Function.Injective (W.edge x₀)
  injective_right : Function.Injective (W.edge x₁)

variable {f : V.Hom W} {x₀ x₁ : W.Edge} (h : f.IsClosing x₀ x₁) (k : Type) [CommRing k]

/-- The characters of the strands of the first edge. -/
def IsClosing.left (s : Fin N) : QuotientStack.Character (W.stack k) :=
  W.strandCharacter k x₀ s fun _ hq ↦ h.injective_left hq

/-- The characters of the strands of the second edge. -/
def IsClosing.right (s : Fin N) : QuotientStack.Character (W.stack k) :=
  W.strandCharacter k x₁ s fun _ hq ↦ h.injective_right hq

include h

/-- If two edges of a web are identified, then the characters of their strands agree. -/
theorem IsClosing.map : (f.map k).IsClosing (h.left k) (h.right k) where
  bijective_onPoints := bijective_onPoints h.vertex_eq h.bijective_vertex
  injective_onGroup A _ _ g g' hg := by
    refine (V.group A).injective (funext fun e ↦ ?_)
    obtain ⟨e, rfl⟩ := h.surjective_edge e
    exact Subtype.ext congr(($hg e).1)
  mem_range_iff A _ _ g := by
    let z (x : W.Edge) : GL (Fin N) A := (W.group A g x).1
    constructor
    · rintro ⟨g, rfl⟩ s
      have h₀ : f.edge x₀ = f.edge x₁ := (h.edge_eq_iff _ _).2 (.inr (.inl ⟨rfl, rfl⟩))
      exact Units.ext congr((V.group A g $h₀).1.1 s s)
    · intro hg
      have h₁ : z x₀ = z x₁ := Units.ext <| Matrix.ext fun i j ↦ by
        obtain rfl | hij := eq_or_ne i j
        · exact congr(($(hg i)).1)
        · exact ((W.group A g x₀).2 i j (h.injective_left.ne hij)).trans
            ((W.group A g x₁).2 i j (h.injective_right.ne hij)).symm
      have key (e : V.Edge) : ∃ u : blockSubgroup (V.edge e) A, ∀ x, f.edge x = e → u.1 = z x := by
        obtain ⟨e, rfl⟩ := h.surjective_edge e
        refine ⟨⟨z e, fun i j hij ↦ (W.group A g e).2 i j fun hij' ↦ hij (h.edge_eq e i j hij')⟩,
          fun x hx ↦ ?_⟩
        obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (h.edge_eq_iff _ _).1 hx
        exacts [rfl, h₁.symm, h₁]
      choose u hu using key
      exact ⟨(V.group A).symm u, (W.group A).injective (funext fun x ↦ Subtype.ext (hu _ x rfl))⟩
  exists_value_eq A _ _ t := by
    classical
    let u : W.EdgeMatrices A := Pi.mulSingle x₀ (blockSubgroup.diagonal _ t)
    have h₀ : u x₀ = blockSubgroup.diagonal _ t := Pi.mulSingle_eq_same ..
    have h₁ : u x₁ = 1 := Pi.mulSingle_eq_of_ne h.ne.symm _
    refine ⟨(W.group A).symm u, fun s ↦ Units.ext ?_⟩
    change (u x₀).1.1 s s = t s * (u x₁).1.1 s s
    rw [h₀, h₁]
    exact (Matrix.diagonal_apply_eq _ s).trans
      ((mul_one _).symm.trans (congrArg _ (Matrix.one_apply_eq s).symm))

omit h in
/-- An edge that is not identified with another one has its own image. -/
theorem IsClosing.edge_ne (h : f.IsClosing x₀ x₁) {x y : W.Edge} (hy : y ≠ x₀ ∧ y ≠ x₁)
    (hx : x ≠ y) : f.edge x ≠ f.edge y := fun hxy ↦ by
  obtain hxy | hxy | hxy := (h.edge_eq_iff x y).1 hxy
  exacts [hx hxy, hy.2 hxy.2, hy.1 hxy.2]

end Web.Hom

namespace Web.Hom.IsClosing

variable {V W : Web N} {f : V.Hom W} {x₀ x₁ : W.Edge} (h : f.IsClosing x₀ x₁)

include h

section Edge

variable {y : W.Edge} (hy : y ≠ x₀ ∧ y ≠ x₁) {e : V.Edge} (he : f.edge y = e)

include hy he

/-- An index is split off another edge. -/
theorem splitOff {q q' : Fin N} (hq : q = q') {g : (V.splitOff e q').Hom (W.splitOff y q)}
    (hv : g.vertex = f.vertex) (he' : g.edge = f.edge) : g.IsClosing x₀ x₁ := by
  subst he hq
  cases g
  cases hv
  cases he'
  refine ⟨h.bijective_vertex, h.surjective_edge, h.vertex_eq, fun x i j hij ↦ ?_, h.ne,
    h.edge_eq_iff, fun i j hij ↦ h.injective_left (W.edge_eq_of_splitEdge _ _ hij),
    fun i j hij ↦ h.injective_right (W.edge_eq_of_splitEdge _ _ hij)⟩
  obtain rfl | hx := eq_or_ne y x
  · exact (V.splitEdge_self_eq_iff _ _).2 (((W.splitEdge_self_eq_iff _ _).1 hij).imp_right
      fun h' ↦ ⟨h'.1, h'.2.1, h.edge_eq _ i j h'.2.2⟩)
  · have h₂ := congrFun (V.splitEdge_of_ne _ q (h.edge_ne hy hx.symm))
    have h₃ := congrFun (W.splitEdge_of_ne _ q hx.symm)
    exact (h₂ i).trans ((h.edge_eq x i j ((h₃ i).symm.trans (hij.trans (h₃ j)))).trans (h₂ j).symm)

/-- The strands of another edge are split. -/
theorem flagsAt {g : (V.flagsAt {e}).Hom (W.flagsAt {y})}
    (hv : g.vertex = f.vertex) (he' : g.edge = f.edge) : g.IsClosing x₀ x₁ := by
  subst he
  cases g
  cases hv
  cases he'
  refine ⟨h.bijective_vertex, h.surjective_edge, h.vertex_eq, fun x i j hij ↦ ?_, h.ne,
    h.edge_eq_iff, fun i j hij ↦ h.injective_left ((W.fromFlagsAt _).edge_eq _ i j hij),
    fun i j hij ↦ h.injective_right ((W.fromFlagsAt _).edge_eq _ i j hij)⟩
  obtain rfl | hx := eq_or_ne y x
  · have h₁ := flagsAt_edge_of_mem (W := W) (Set.mem_singleton y)
    exact congrArg _ ((congrFun h₁ i).symm.trans (hij.trans (congrFun h₁ j)))
  · have h₂ := congrFun (flagsAt_edge_of_notMem (W := V) (s := {f.edge y}) (h.edge_ne hy hx.symm))
    have h₃ := congrFun (flagsAt_edge_of_notMem (W := W) (s := {y}) hx.symm)
    exact (h₂ i).trans ((h.edge_eq x i j ((h₃ i).symm.trans (hij.trans (h₃ j)))).trans (h₂ j).symm)

end Edge

/-- An index is split off a vertex. -/
theorem webMap (p : W.Pivot) : (p.webMap h.bijective_vertex.1).IsClosing x₀ x₁ where
  bijective_vertex := h.bijective_vertex
  surjective_edge := h.surjective_edge
  vertex_eq a i j hij := by
    obtain rfl | ha := eq_or_ne a p.vertex
    · exact (p.pullback f).blocks_vertex_eq_iff.2 ((p.blocks_vertex_eq_iff.1 hij).imp_right
        fun h' ↦ ⟨h'.1, h'.2.1, h.vertex_eq _ _ _ h'.2.2⟩)
    · change (p.pullback f).blocks (f.vertex a) i = (p.pullback f).blocks (f.vertex a) j
      rw [(p.pullback f).blocks_of_ne fun h' ↦ ha (h.bijective_vertex.1 h')]
      exact h.vertex_eq _ _ _ ((p.blocks_of_ne ha) ▸ hij)
  edge_eq := h.edge_eq
  ne := h.ne
  edge_eq_iff := h.edge_eq_iff
  injective_left := h.injective_left
  injective_right := h.injective_right

end Web.Hom.IsClosing

namespace Web.Move.Hom

variable {V V' W W' : Web N} {m : V.Move V'} {m' : W.Move W'}

/-- Two edges of open webs are identified, away from the vertex where an index is moved. -/
structure IsClosing (f : m.Hom m') (x₀ x₁ : W'.Edge) : Prop where
  source : f.source.IsClosing (m'.edge x₀) (m'.edge x₁)
  target : f.target.IsClosing x₀ x₁
  left_ne : W'.left m'.center ≠ x₀ ∧ W'.left m'.center ≠ x₁
  right_ne : W'.right m'.center ≠ x₀ ∧ W'.right m'.center ≠ x₁
  isOpen_source : W.IsOpen
  isOpen_target : W'.IsOpen

namespace IsClosing

variable {f : m.Hom m'} {x₀ x₁ : W'.Edge} (h : f.IsClosing x₀ x₁)

include h

theorem leftEdge_ne : m'.leftEdge ≠ m'.edge x₀ ∧ m'.leftEdge ≠ m'.edge x₁ := by
  rw [leftEdge, m'.left_vertex]
  exact h.left_ne.imp m'.edge.injective.ne m'.edge.injective.ne

theorem rightEdge_ne : m'.rightEdge ≠ m'.edge x₀ ∧ m'.rightEdge ≠ m'.edge x₁ := by
  rw [rightEdge, m'.right_vertex]
  exact h.right_ne.imp m'.edge.injective.ne m'.edge.injective.ne

theorem leftWeb : f.leftWeb.IsClosing (m'.edge x₀) (m'.edge x₁) :=
  h.source.splitOff h.leftEdge_ne f.source_leftEdge f.index_eq rfl rfl

theorem web : f.web.IsClosing (m'.edge x₀) (m'.edge x₁) :=
  h.leftWeb.splitOff h.rightEdge_ne f.source_rightEdge f.index_eq rfl rfl

theorem flagWeb : f.flagWeb.IsClosing (m'.edge x₀) (m'.edge x₁) :=
  h.web.flagsAt h.leftEdge_ne f.source_leftEdge rfl rfl

theorem cell (k : Type) [Field k] :
    (f.cell k).IsClosing (fun s ↦ (h.source.left k s).pullback (m'.toSource k))
      fun s ↦ (h.source.right k s).pullback (m'.toSource k) := by
  refine ((h.web.map k).restrict (O := (m.pivot.entry k).openPart)
    (P := (m'.pivot.entry k).openPart) _ fun A _ _ x hx ↦ ?_).congr (fun _ _ _ _ _ ↦ rfl)
      fun _ _ _ _ _ ↦ rfl
  have key (a) (ha : a = m.vertex m.center) (q) (hq : q = m.index)
      (hx : IsUnit ((m.web.points A x a).1.1 q q)) : x ∈ (m.pivot.entry k).openPart.1 A := by
    subst ha hq
    exact hx
  exact key _ f.vertex_center _ f.index_eq hx

end IsClosing

end Web.Move.Hom

end WebsterWilliamson
