/-
Drawings that a homeomorphism of the sphere carries into each other are joined by moves.
-/
import Canon.Lemmas.PlaneMaps.Components
import Canon.Lemmas.PlaneMaps.Fresh
import Canon.Lemmas.PlaneMaps.Isotopy

/-!
# Drawings that a homeomorphism of the sphere carries into each other

Two drawings of a connected graph with a vertex are joined by moves when a homeomorphism of the
sphere carries the figure of one to that of the other and keeps the cyclic order of the ends and the
vectors at the vertices.

## Main results

* `CategoryTheory.PivotalCategoryB.isConnectedDrawing_of_isPreconnected`: a connected figure is that
  of a connected graph.
* `CategoryTheory.PivotalCategoryB.eqvGen_sphereMove_of_carriesGraph`: the drawings are joined by
  moves.
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- In a connected picture two disjoint parts with the names true and false are not both there. -/
theorem IsParts.eq_of_isPreconnected {u : ℕ → Bool} {D : drawingRow K [] ⟶ drawingRow K []}
    {T : List (NamedVertex obj Bool ⊕ Bool)} {A : Bool → Set ℂ} (hA : IsParts u D [] T A)
    (hc : _root_.IsPreconnected (picture K D))
    (hT : ∀ t ∈ T, ∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) {i j : Bool}
    (hi : (A i).Nonempty) (hj : (A j).Nonempty) : i = j := by
  by_contra hij
  have hsub : ∀ i, A i ⊆ picture K D := fun i => hA.picture_eq ▸ subset_iUnion A i
  have hcov : picture K D ⊆ A i ∪ A j := by
    rw [hA.picture_eq]
    refine iUnion_subset fun k => ?_
    rcases eq_or_ne k i with rfl | hk
    · exact subset_union_left
    · have : k = j := by cases k <;> cases i <;> cases j <;> simp_all
      subst this
      exact subset_union_right
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hc _ _ (hA.isClosed i) (hA.isClosed j) hcov
    (hi.imp fun x hx => ⟨hsub _ hx, hx⟩) (hj.imp fun x hx => ⟨hsub _ hx, hx⟩)
  obtain ⟨-, t, ht, h1, h2⟩ := hA.meet i j x hij hx hx'
  exact hij (hT t ht i h1 j h2)

/-- **A drawing with a connected picture is connected.** -/
theorem isConnectedDrawing_of_isPreconnected {D : drawingRow K [] ⟶ drawingRow K []}
    (hc : _root_.IsPreconnected (picture K D)) : IsConnectedDrawing K D := by
  intro T hT hmono
  by_cases hiso : ∃ t ∈ T, pieceNames t = []
  · obtain ⟨t, ht, h0⟩ := hiso
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
    obtain ⟨A, hA⟩ := (hT.rename fun _ => false).exists_parts (fun h => decide (h = k)) rfl
    have hnames : ∀ t ∈ T.map (renamePiece fun _ => false), ∀ i ∈ pieceNames t, i = false := by
      intro t ht i hi
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
      rw [pieceNames_renamePiece] at hi
      obtain ⟨_, -, h⟩ := List.mem_map.1 hi
      exact h.symm
    have htrue : (A true).Nonempty := by
      obtain ⟨-, h2⟩ := hA.piece k (renamePiece (fun _ => false) t) (by simp [hk])
      obtain ⟨x, hx, -⟩ := h2 (by simp [pieceNames_renamePiece, h0])
      exact ⟨x, by simpa using hx⟩
    have hone : ∀ k', k' < T.length → k' = k := by
      intro k' hk'
      by_contra hne
      have hfalse : (A false).Nonempty := by
        obtain ⟨h1, h2⟩ := hA.piece k' (renamePiece (fun _ => false) T[k']) (by simp [hk'])
        rcases List.eq_nil_or_concat (pieceNames (renamePiece (fun _ => false) T[k'])) with h3 | h3
        · obtain ⟨x, hx, -⟩ := h2 h3
          exact ⟨x, by simpa [hne] using hx⟩
        · obtain ⟨l, i, h3⟩ := h3
          have hi : i ∈ pieceNames (renamePiece (fun _ => false) T[k']) := by simp [h3]
          obtain ⟨x, hx, -⟩ := h1 i hi
          rw [hnames _ (List.mem_map_of_mem (List.getElem_mem hk')) i hi] at hx
          exact ⟨x, hx⟩
      exact absurd (hA.eq_of_isPreconnected hc (fun t ht i hi j hj =>
        (hnames t ht i hi).trans (hnames t ht j hj).symm) htrue hfalse) (by simp)
    have hl : T.length = 1 := by
      have h1 := (List.getElem?_eq_some_iff.1 hk).1
      rcases Nat.lt_or_ge 1 T.length with h | h
      · have h2 := hone 0 (by omega)
        have h3 := hone 1 h
        omega
      · omega
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain rfl : t = s := by simpa using ht
    refine ⟨true, fun t' ht' => ?_⟩
    obtain rfl := List.mem_singleton.1 ht'
    exact ⟨by simp [h0], fun _ => rfl⟩
  · obtain ⟨A, hA⟩ := hT.exists_parts (fun _ => true) rfl
    have hne : ∀ t ∈ T, ∀ i ∈ pieceNames t, (A i).Nonempty := by
      intro t ht i hi
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ht
      obtain ⟨x, hx, -⟩ := (hA.piece k t hk).1 i hi
      exact ⟨x, hx⟩
    rcases List.eq_nil_or_concat T with rfl | ⟨T', t, rfl⟩
    · exact ⟨true, by simp⟩
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ fun h => hiso ⟨t, by simp, h⟩
      exact ⟨i, fun t' ht' => ⟨fun j hj => hA.eq_of_isPreconnected hc hmono (hne _ ht' j hj)
        (hne t (by simp) i hi), fun h => absurd ⟨t', ht', h⟩ hiso⟩⟩

/-- The ends at the vertices of a picture: their directions and their points in the next row. -/
def drawnEnds {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → List (Bool × ℂ)
  | _, .nil => []
  | _, .cons d ⟨(p, .inl v, _), _⟩ => drawnEnds d ++
      v.1.mapIdx fun j x => (x.2, (⟨p.length + j, d.length + 1⟩ : ℂ))
  | _, .cons d ⟨(_, .inr _, _), _⟩ => drawnEnds d

/-- The names at the vertices are those of the points. -/
theorem flatMap_drawnVertices (name : ℂ → E) {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    ((drawnVertices K name d).flatMap fun v => v.1.map fun a => (a.1.2, a.2)) =
      (drawnEnds d).map fun a => (a.1, name a.2)
  | _, .nil => rfl
  | _, .cons d ⟨(p, .inl v, _), _⟩ => by
    simp only [drawnVertices, drawnEnds, List.flatMap_append, List.map_append,
      flatMap_drawnVertices name d]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  | _, .cons d ⟨(_, .inr _, _), _⟩ => flatMap_drawnVertices name d

/-- The points of a figure, no vertices, stay when the drawing goes on. -/
theorem mem_cons_of_mem {a b c : Drawings K} {d : a ⟶ b}
    {l : (show Rows (pieceDom K) (pieceCod K) from b) ⟶ c} {x : ℂ}
    (hx : x ∈ picture K d \ vertexPoints K d ∧ x.im ≤ d.length) :
    x ∈ picture K (show a ⟶ c from Quiver.Path.cons d l) \
        vertexPoints K (show a ⟶ c from Quiver.Path.cons d l) ∧
      x.im ≤ (Quiver.Path.cons d l).length := by
  refine ⟨⟨.inl hx.1.1, ?_⟩, hx.2.trans (Nat.cast_le.2 (Nat.le_succ _))⟩
  rintro (h | ⟨-, rfl⟩)
  · exact hx.1.2 h
  · have := hx.2
    simp only at this
    linarith

/-- The ends at the vertices lie on the picture and are no vertices. -/
theorem mem_of_mem_drawnEnds {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {x : Bool × ℂ},
    x ∈ drawnEnds d → x.2 ∈ picture K d \ vertexPoints K d ∧ x.2.im ≤ d.length
  | _, .nil, _, hx => absurd hx List.not_mem_nil
  | c, .cons d ⟨(p, .inl v, q), ha, hb⟩, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact mem_cons_of_mem (mem_of_mem_drawnEnds d hx)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_mapIdx]
      have hc : p.length + j < List.length c := by
        have h1 : p.length + (v.1.length + q.length) = List.length c := by
          rw [← hb]
          simp [pieceCod]
        rw [List.length_mapIdx] at hj
        omega
      have h1 := mk_natCast_notMem_vertexPoints (K := K)
        (Quiver.Path.cons d ⟨(p, .inl v, q), ha, hb⟩) (p.length + j : ℕ) (d.length + 1)
      push_cast at h1
      refine ⟨⟨.inr (.inr (mem_biUnion hc ?_)), h1⟩, (Nat.cast_succ d.length).symm.le⟩
      have := right_mem_segment ℝ
        (⟨midPlace p.length (pieceCod K (.inl v)).length (p.length + j), d.length + 1 / 2⟩ : ℂ)
        ⟨(p.length + j : ℕ), d.length + 1⟩
      push_cast at this ⊢
      exact this
  | _, .cons d ⟨(_, .inr _, _), _⟩, x, hx => mem_cons_of_mem (mem_of_mem_drawnEnds d hx)

/-- The components of a picture less its vertices are constant names. -/
theorem isConstantName_edgeAt (D : drawingRow K [] ⟶ drawingRow K []) :
    IsConstantName (edgeAt K D) D := by
  intro S hS hc x hx y hy
  have := hc.subset_connectedComponentIn hx hS hy
  rw [edgeAt, edgeAt, connectedComponentIn_eq this]

/-- The names of a drawing are constant on the components of its picture less the vertices. -/
theorem IsParts.isConstantName {u : ℕ → E} {a b : Drawings K} {d : a ⟶ b}
    {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)} {A : E → Set ℂ}
    (hA : IsParts u d s T A) {name : ℂ → E}
    (hname : ∀ e, ∀ x ∈ A e, x ∉ vertexPoints K d → name x = e) : IsConstantName name d := by
  intro S hS hc x hx y hy
  by_contra hne
  have hmem : ∀ z ∈ S, z ∈ A (name z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hS hz
    rw [hA.picture_eq] at h1
    obtain ⟨e, he⟩ := mem_iUnion.1 h1
    rwa [hname e z he h2]
  have hfin : {e | e ≠ name x ∧ (A e).Nonempty}.Finite := hA.finite.subset fun e he => he.2
  have hcov : S ⊆ A (name x) ∪ ⋃ e ∈ {e | e ≠ name x ∧ (A e).Nonempty}, A e := by
    intro z hz
    rcases eq_or_ne (name z) (name x) with h | h
    · exact .inl (h ▸ hmem z hz)
    · exact .inr (mem_biUnion (x := name z) ⟨h, z, hmem z hz⟩ (hmem z hz))
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hc _ _ (hA.isClosed (name x))
    (hfin.isClosed_biUnion fun e _ => hA.isClosed e) hcov ⟨x, hx, hmem x hx⟩
    ⟨y, hy, mem_biUnion (x := name y) ⟨Ne.symm hne, y, hmem y hy⟩ (hmem y hy)⟩
  obtain ⟨e, he, hz2⟩ := mem_iUnion₂.1 hz2
  exact (hS hz).2 (hA.meet _ e z he.1.symm hz1 hz2).1

/-- Names for the points of a picture with names. -/
theorem IsParts.exists_name [Nonempty E] {u : ℕ → E} {a b : Drawings K} {d : a ⟶ b}
    {s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)} {A : E → Set ℂ}
    (hA : IsParts u d s T A) :
    ∃ name : ℂ → E, ∀ e, ∀ x ∈ A e, x ∉ vertexPoints K d → name x = e := by
  classical
  refine ⟨fun x => if h : ∃ e, x ∈ A e then h.choose else Classical.arbitrary E, ?_⟩
  intro e x hx hx'
  have h : ∃ e, x ∈ A e := ⟨e, hx⟩
  refine (dif_pos h).trans ?_
  by_contra hne
  exact hx' (hA.meet _ e x hne h.choose_spec hx).1

/-- An edge has at most one end of either kind at the vertices. -/
theorem nodup_drawnVertices_edgeAt [IsEmpty X] (D : drawingRow K [] ⟶ drawingRow K []) :
    ((drawnVertices K (edgeAt K D) D).flatMap fun v => v.1.map fun a => (a.1.2, a.2)).Nodup := by
  obtain ⟨T, hT, hn⟩ := exists_hasNames_nodup D
  obtain ⟨A, hA⟩ := hT.exists_parts (fun _ => 0) rfl
  obtain ⟨name, hname⟩ := hA.exists_name
  rw [vertexEnds, ← hA.vertices name hname, flatMap_drawnVertices] at hn
  rw [flatMap_drawnVertices]
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hn.of_map _)
  refine List.inj_on_of_nodup_map hn hx hy (Prod.ext (congrArg _root_.Prod.fst hxy :) ?_)
  have h1 := (mem_of_mem_drawnEnds D hx).1
  have h2 := (mem_of_mem_drawnEnds D hy).1
  have h3 : connectedComponentIn (picture K D \ vertexPoints K D) x.2 =
      connectedComponentIn (picture K D \ vertexPoints K D) y.2 :=
    OnePoint.coe_injective.image_injective (congrArg _root_.Prod.snd hxy)
  exact hA.isConstantName hname _ (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn _ (mem_connectedComponentIn h1) _
      (h3 ▸ mem_connectedComponentIn h2)

/-- A drawing with a vertex in the plane has a vertex. -/
theorem HasNames.verticesOf_ne_nil {a b : Drawings K} {d : a ⟶ b} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T)
    (hv : (vertexPoints K d).Nonempty) : verticesOf T ≠ [] := by
  have key : ∀ (T : List (NamedVertex obj E ⊕ E)) (e : E),
      verticesOf (T ++ [.inr e]) = verticesOf T :=
    fun T e => List.filterMap_append.trans (List.append_nil _)
  induction h with
  | id r => exact absurd hv Set.not_nonempty_empty
  | vertex p q v ha hb h ih =>
    rw [verticesOf, List.filterMap_append]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | cup p q x i e ha hb h ih =>
    rw [key]
    exact ih (hv.imp fun _ hx => hx.resolve_right fun hx => Bool.false_ne_true hx.1)
  | cap p q x i e ha hb h ih =>
    rw [key]
    exact ih (hv.imp fun _ hx => hx.resolve_right fun hx => Bool.false_ne_true hx.1)

variable [PivotalCategoryB C]

/-- **An isotopy is a sequence of moves**: two drawings of a connected graph that a homeomorphism
of the sphere carries into each other are joined by moves. -/
theorem eqvGen_sphereMove_of_carriesGraph [IsEmpty X] {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {D D' : drawingRow K [] ⟶ drawingRow K []} (h : CarriesGraph K φ D D')
    (hc : _root_.IsPreconnected (picture K D)) (hv : (vertexPoints K D).Nonempty) :
    Relation.EqvGen (SphereMove K) D D' := by
  obtain ⟨T, hT, hv₁⟩ := exists_hasNames_of_picture D (name := fun x => φ '' edgeAt K D x)
    fun S hS hc x hx y hy => congrArg _ (isConstantName_edgeAt D S hS hc x hx y hy)
  obtain ⟨T', hT', hv₂⟩ := exists_hasNames_of_picture D' (isConstantName_edgeAt D')
  have hc' : _root_.IsPreconnected (picture K D') := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, ← h.image_picture]
    exact (hc.image _ OnePoint.continuous_coe.continuousOn).image _ φ.continuous.continuousOn
  refine eqvGen_sphereMove_of_sameVertices hT hT' (isConnectedDrawing_of_isPreconnected hc)
    (isConnectedDrawing_of_isPreconnected hc') ?_ ?_ ?_
  · have := nodup_drawnVertices_edgeAt D
    rw [vertexEnds, hv₁, flatMap_drawnVertices]
    rw [flatMap_drawnVertices] at this
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (this.of_map _)
    exact List.inj_on_of_nodup_map this hx hy (Prod.ext (congrArg _root_.Prod.fst hxy :)
      (φ.injective.image_injective (congrArg _root_.Prod.snd hxy)))
  · exact hT.verticesOf_ne_nil hv
  · rw [hv₁, hv₂]
    exact h.sameVertices

end CategoryTheory.PivotalCategoryB
